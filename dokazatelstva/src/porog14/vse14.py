#!/usr/bin/env python3
"""Весь счёт первой программы порога 14 001 (razbor14.cpp), k = 3500, случаи (2,4) и (3,3): P=6 python3 vse14.py [PROV2]. Собирает программу сама. Журналы в zh14/ (с PROV2 = 1 в zh14p/), итог itog14.txt.
Проверяет настройки каждого запуска, что взяты все задачи основного разбора и что каждое скопление закрыто от своей высоты до бесконечности. PROV2 = 1: каждое закрытие пересчитывается отдельным кодом."""
import os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
K = 3500; PROV = sys.argv[1] if len(sys.argv) > 1 else '0'; P = int(os.environ.get('P', 2)); CH = 48; J = 'zh14' + ('p' if PROV == '1' else ''); os.makedirs(J, exist_ok=True)
SK = [tuple(map(int, x.split(':'))) for x in '1:30 2:60 3:100 4:170 5:250 6:320 7:400 8:470 9:540 10:620 11:700 12:800'.split()]; HO = 800
subprocess.run('g++ -O3 -march=native -std=c++17 -w -DNMAX=44 -o razbor14 razbor14.cpp', shell=True, check=True)
def pusk(imya, args, nastr):
    e = {k: v for k, v in os.environ.items() if k in ('PATH', 'HOME', 'LANG')}; e.update(K=str(K), DIJ='0', KRAJ='7', NP2='0', PROV2=PROV, SROK='20000', BMAX='6000', **nastr); t = time.time()  # NP2 = 0: правило П2 не доказано и выключено
    r = subprocess.run(['nice', '-n', '19', './razbor14'] + [str(a) for a in args], capture_output=True, env=e); o = r.stdout.replace(b'\0', b'').decode('utf8', 'replace'); open(f'{J}/{imya}.txt', 'w').write(o); return r.returncode, o, time.time() - t
ex = ThreadPoolExecutor(P); t0 = time.time(); tab = [y for m, h in SK for y in (m, h, -1)]; plokho = []; s = ''; bad = r'НЕ ДОК|НЕ ЗАКР|ОБОРВ|ОШИБКА'; F = {}
for l, sg in ((2, 4), (3, 3)):
    for m, h in SK: F[l, sg, 's', m] = ex.submit(pusk, f'sk_{l}{sg}_{m}', ['skop', l, sg, .6, m, h, -1, 80], dict(MARG='95', XM='75', VV='160', ZAP1='65536'))
    for i in range(CH): F[l, sg, 'o', i] = ex.submit(pusk, f'os_{l}{sg}_{i}', ['osn', l, sg, .6, 3, i, CH, 0] + tab, dict(MARG='120', XM='100', VV='250', HO=str(HO), ZAP1='4096'))
for l, sg in ((2, 4), (3, 3)):
    zad = vz = ver = 0; n0 = len(plokho)
    for i in range(CH):
        kod, o, dt = F[l, sg, 'o', i].result(); a = re.search(r'задач (\d+), взято (\d+)', o)
        if kod or re.search(bad, o) or not a or f'k={K}, l={l}, sigma={sg}' not in o or f'часть {i} из {CH}, порча 0' not in o: plokho.append(f'({l},{sg}) разбор {i}'); continue
        zad = max(zad, int(a[1])); vz += int(a[2]); ver += int(re.search(r'; вершин (\d+)', o)[1])
    if vz != zad or not zad: plokho.append(f'({l},{sg}) взято {vz} из {zad}')
    s += f'{time.strftime("%H:%M")} k={K} ({l},{sg}) PROV2={PROV} основной разбор, потолок {HO}: {"ЗАКРЫТ" if len(plokho) == n0 else "НЕТ"}, задач {zad}, взято {vz}, вершин {ver}\n'
    for m, h in SK:
        kod, o, dt = F[l, sg, 's', m].result(); ok = not kod and not re.search(bad, o) and f'm={m} [{h},{K - 1100}]: ЗАКРЫТО' in o and f'm={m} [{K - 1100},inf), sigma=8: ЗАКРЫТО' in o and o.count(f'k={K}, l={l}, sigma=') == 2
        if not ok: plokho.append(f'({l},{sg}) скопление {m}')
        s += f'  скопление m = {m} с высоты {h}: {"ЗАКРЫТО" if ok else "НЕТ"}, вершин {sum(int(x) for x in re.findall(r"; вершин (\d+)", o))}\n'
s += f'{"ВСЁ ЗАКРЫТО" if not plokho else "НЕ ЗАКРЫТО: " + str(plokho)}, {time.time() - t0:.0f} с на {P} процессах\n'; print(s); open('itog14.txt', 'a').write(s)

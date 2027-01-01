#!/usr/bin/env python3
"""Весь счёт второй программы (razbor80b.cpp) при k = 20 000. P потоков (переменная P). Журналы в zhurnal2/, итог в itog2.txt.
Проверяет сам: каждый запуск ответил кодом 0, настройки в журнале те, что заданы, ни одна часть не пропущена, подстановка c0 уже доказана."""
import os, re, subprocess, time
from concurrent.futures import ThreadPoolExecutor
P = int(os.environ.get('P', 4)); CH = 24; J = 'zhurnal2'; os.makedirs(J, exist_ok=True)
STUP = [  # l, sigma, c, c0, H основного, скопления m:h1
 (4,4,.78,0,1700,'1:60 2:150 3:300 4:500 5:700 6:900 7:1100 8:1300'), (4,4,.60,.78,1700,'1:80 2:200 3:400 4:600 5:850 6:1050 7:1400 8:1600'),
 (0,4,.397,.60,1700,'1:300 2:1100'), (0,6,.462,.60,1700,'1:300 2:900 3:1500'), (2,2,.465,.60,1700,'1:100 2:250 3:450 4:750 5:1350'),
 (3,4,.535,.60,1750,'1:50 2:150 3:320 4:550 5:1000 6:1450 7:1701'), (1,4,.462,.60,1700,'1:150 2:280 3:850 4:1400'),
 (2,4,.4985,.60,1800,'1:80 2:220 3:450 4:900 5:1300 6:1800'), (1,5,.482,.60,1850,'1:180 2:290 3:900 4:1400 5:1850'),
 (2,5,.515,.60,1850,'1:80 2:250 3:500 4:950 5:1400 6:1850')]
subprocess.run('g++ -O3 -march=native -std=c++17 -w -o razbor2 razbor80b.cpp', shell=True, check=True)
def pusk(imya, args, c0, sek, HO=0):
    e = dict(os.environ, K='20000', C0=str(c0), DIJ='0', SROK=str(sek), ZAP1='16384', HO=str(HO) if HO else '1700')
    r = subprocess.run(['nice', '-n', '19', './razbor2'] + [str(a) for a in args], capture_output=True, text=True, env=e); open(f'{J}/{imya}.txt', 'w').write(r.stdout)
    return r.returncode, r.stdout
itog = open('itog2.txt', 'a', buffering=1); dok = {}
for l, s, c, c0, H, tab in STUP:
    assert not c0 or dok.get((4, 4), 9) <= c0 + 1e-9, 'подстановка не доказана'
    t0 = time.time(); sk = [x.split(':') for x in tab.split()]; im = f'{l}_{s}_{c}'; plokho = []; ver = zad = vz = 0
    with ThreadPoolExecutor(P) as ex:
        a = {f'{im}_skop_{m}_{h}': ex.submit(pusk, f'{im}_skop_{m}_{h}', ['skop', l, s, c, m, h, -1, 900], c0, 1500) for m, h in sk}
        t = [y for m, h in sk for y in (m, h, -1)]
        b = {f'{im}_osn_{i}': ex.submit(pusk, f'{im}_osn_{i}', ['osn', l, s, c, 3, i, CH, 0] + t, c0, 3000, H) for i in range(CH)}
        for n, f in {**a, **b}.items():
            kod, o = f.result(); nas = re.findall(r'НАСТРОЙКИ: k=(\d+), l=(\d+), sigma=(\d+), c=([\d.]+), c0=([\d.]+), H=(\d+).*порча (\d)', o); osn = '_osn_' in n
            zdal = [('20000', str(l), str(s), f'{c:.4f}', f'{c0:.4f}', str(H), '0')] if osn else [('20000', str(l), x, f'{c:.4f}', f'{c0:.4f}', '900', '0') for x in (str(s), '8')]
            if kod or nas != zdal or 'НЕ ДОК' in o or 'НЕ ЗАКР' in o: plokho.append(n)
            ver += sum(int(x) for x in re.findall(r'; вершин (\d+)', o))
            if osn: z = re.search(r'задач (\d+), взято (\d+)', o); zad = max(zad, int(z[1])); vz += int(z[2])
    ok = not plokho and vz == zad > 0
    if ok: dok[l, s] = c
    itog.write(f'{time.strftime("%H:%M")} ({l},{s}) c={c} c0={c0} H={H}: {"ЗАКРЫТО" if ok else "НЕТ"}, скопления {tab}, задач {zad}, взято {vz}, вершин {ver}, {time.time() - t0:.0f} с {plokho}\n')
itog.write('конец\n')

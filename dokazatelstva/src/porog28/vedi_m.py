#!/usr/bin/env python3
"""Распорядитель razbor_m.cpp: один случай (l, sigma) при данном k, без ступеней c. Запуск: P=потоков python3 vedi_m.py K [наибольшее m]
1) Скопления m = 1, 2, ...: строка номер m на высоте от h1 до бесконечности. До hB берём sigma = 4, выше 8. h1 ищем спуском по списку, пока закрывается за секунды; выше hB считаем до конца, не успевшее делим.
   Если скопление m не закрылось с наибольшей высоты H, дальше не идём: в разбор попадут только закрытые целиком.
2) Основной разбор до высоты H частями, не успевшее делим глубже.
Папка zh_K_ВЕРСИЯ (версия это хеш исходников и настроек): otvety.txt каждый запуск, itog.txt итог. Повторный запуск берёт готовое. У частей одного корня сверяются отпечатки списков ветвей.
Переменные: SLUCH (4,4; по ITOG6.md вместо него хватает 2,4 и 3,3), P, H (1500), HS (потолок скоплений), HSV (потолок второго прохода, не меньше 400), VYS=0 (без леммы о высокой строке), CH (частей), SROK (первый срок, с), TSP (спуск, пока дешевле стольких секунд), TVERH (предел процессорных секунд на одно скопление выше hB), SK (множитель сроков), TAB (готовые высоты скоплений), DOP (настройки программы для опытов, например "XPER=2": идут в имя папки)."""
import subprocess, sys, time, os, re, hashlib
from concurrent.futures import ThreadPoolExecutor
os.chdir(os.path.dirname(os.path.abspath(__file__))); E = os.environ.get
K = int(sys.argv[1]); MM = int(sys.argv[2]) if len(sys.argv) > 2 else 14; P = int(E('P', 1)); H = int(E('H', min(1500, K * 7 // 10))); HS = int(E('HS', max(400, min(1000, K // 9)))); CH = int(E('CH', 100)); SROK = float(E('SROK', 30)); TSP = float(E('TSP', 2)); TVERH = float(E('TVERH', 1800)); SK = float(E('SK', 1)); HSV = int(E('HSV', max(HS, 400))); hB = int(E('HB', min(K * 2 // 3, K - 1 - HS))); LL, SS = map(int, E('SLUCH', '4,4').split(','))
AA = [a for a in [20, 25, 30, 40, 50, 60, 80, 100, 125, 150, 200, 250, 300, 350, 400, 450, 500, 600, 700, 800, 900, 1000, 1100, 1200, 1300, 1400, 1500] if a <= H]
FAJLY = ['razbor_m.cpp', 'nachala.h', 'pary.h', 'ryady.h', 'ryady_prov.h', 'cena_m.h', 'bity_m.h', 'kraj_n.h', 'pravilo_p.h', 'proverka_m.h']
VERS = hashlib.md5(b''.join(open(f, 'rb').read() for f in FAJLY)).hexdigest()[:8]; DOP = dict(x.split('=') for x in E('DOP', '').split()); Z = f'zh_{K}_{VERS}' + (f'_{LL}{SS}' if (LL, SS) != (4, 4) else '') + ''.join('_' + a + b for a, b in DOP.items()); os.makedirs(Z, exist_ok=True); PROG = f'{Z}/razbor'
if not os.path.exists(PROG): subprocess.run(f'g++ -O3 -march=native -std=c++17 -w -o {PROG} razbor_m.cpp', shell=True, check=True)
GOT = {}
if os.path.exists(f'{Z}/otvety.txt'):
    for x in open(f'{Z}/otvety.txt'):
        m = re.match(r'D=(\S+) ARG=(.*?) => (ok .*)$', x)
        if m: GOT[m[1], m[2]] = m[3]
otv = open(f'{Z}/otvety.txt', 'a', buffering=1); itog = open(f'{Z}/itog.txt', 'a', buffering=1); sch = {'cpu': 0.0, 'ver': 0, 'zad': 0}
NASTR = ('RYADY', 'RG', 'RPOR', 'PERV', 'SNIZ', 'ODNO', 'NACH', 'UTOCH', 'STAR', 'PTOCH', 'KRAYA', 'SIM', 'CH4', 'PROM', 'PRAV', 'KRAJ', 'GP', 'NV', 'KAP', 'KLASS', 'POP', 'TROP', 'PAM', 'SVID', 'PROV', 'PORCHA', 'KPOR', 'GAMMA', 'XPER', 'KMIN', 'QM', 'OBMAN', 'DELENIE', 'BUD')
def pisat(x): x = time.strftime('%H:%M ') + x; itog.write(x + '\n'); print(x, flush=True)
def pusk(rez, sg, h, sek, hv, dele=''):
    kl = (dele or '-', ' '.join(map(str, [rez, K, LL, sg, h] + hv)) + (' SNIZ' if rez == 'скоп' and sg == 8 and int(E('VYS', 1)) else '')); r = GOT.get(kl)
    if r is None:
        e = {**{a: b for a, b in os.environ.items() if a not in NASTR}, **DOP}
        if rez == 'скоп' and sg == 8 and int(E('VYS', 1)): e['SNIZ'] = str(SS)  # лемма 15 во втором проходе
        if dele: e['DELENIE'] = dele
        r = subprocess.run(['nice', '-n', '19', PROG, rez] + [str(a) for a in [K, LL, sg, h, sek * SK] + hv], capture_output=True, text=True, env=e).stdout.strip().replace('\n', ' '); otv.write(f'D={kl[0]} ARG={kl[1]} => {r}\n'); sch['zad'] += 1
        if r.startswith('ok '): GOT[kl] = r
    m = re.search(r'вершин (\d+).*? t=([\d.]+)', r)
    if m: sch['ver'] += int(m[1]); sch['cpu'] += float(m[2])
    d = re.search(r'деление (\S+)', r); return r.split(' ', 1)[0] if r else 'ПУСТО', d[1] if d else '', float(m[2]) if m else 1e9
def do_konca(ex, rez, sg, h, chasti, glub, predel=1e18):
    """Закрыть все части; не успевшие делить на 12 на уровнях glub. Возвращает '' или причину неудачи."""
    ocher = [(hv, '') for hv in chasti]; korni = {}; t0 = sch['cpu']
    for krug, (sek, g) in enumerate(zip([SROK, 2 * SROK, 4 * SROK, 10 * SROK, 30 * SROK, 120 * SROK], glub + [0])):
        f = [(x, ex.submit(pusk, rez, sg, h, sek, x[0], x[1])) for x in ocher]; plokho = []
        for x, r in f:
            r, d, _ = r.result()
            if r == 'ОБРЫВ': plokho.append(x); continue
            if r != 'ok': return f'{r} {x}'
            d = d.split(','); kor = ' '.join(map(str, x[0][2:] if rez == 'осн' else x[0])); ok = korni.setdefault(kor, d[0]) == d[0]; ur = x[1].split(',') if x[1] else []
            for j, u in enumerate(ur): kk = (str(x[0]), ','.join(ur[:j]), u.split(':')[0]); ok &= korni.setdefault(kk, d[j + 1]) == d[j + 1]
            if not ok: return f'РАЗНОЕ ДЕЛЕНИЕ {x}'
        if not plokho: return ''
        if sch['cpu'] - t0 > predel: return f'дольше {predel:.0f} с'
        itog.write(f'   {rez} {sg} {plokho[0][0]}: круг {krug + 1}, не успело {len(plokho)}\n')
        if not g: break
        ocher = [(hv, (dl + ',' if dl else '') + f'{g}:{j}:12') for hv, dl in plokho for j in range(12)]
    return f'не хватило кругов, осталось {len(plokho)}'
T0 = time.time(); tab = []; a0 = AA[0]; TAB = [tuple(map(int, x.split(':'))) for x in E('TAB', '').split()]; p = ''  # TAB="1:20 2:50 ...": высоты скоплений заданы, не искать
with ThreadPoolExecutor(P) as ex:
    for m, a in TAB:
        sch.update(cpu=0.0, ver=0, zad=0); p = do_konca(ex, 'скоп', SS, HS, [[m, a, hB]], [1, 2, 3, 4], TVERH) or do_konca(ex, 'скоп', 8, HSV, [[m, hB, -1]], [1, 2, 3, 4], TVERH)
        if p: pisat(f'скопление {m} с {a}: {p}'); break
        tab += [m, a, -1]; pisat(f'скопление {m}: с {a} до бесконечности, {sch["cpu"]:.0f} с, вершин {sch["ver"]}')
    for m in range(1, 0 if TAB else MM + 1):
        sch.update(cpu=0.0, ver=0, zad=0); i = next((j for j, a in enumerate(AA) if a >= max(a0, m)), len(AA) - 1)
        r = pusk('скоп', SS, HS, SROK, [m, AA[i], hB])
        while r[0] != 'ok' and i < len(AA) - 1: i = min(i + 2, len(AA) - 1); r = pusk('скоп', SS, HS, SROK, [m, AA[i], hB])
        while r[0] == 'ok' and r[2] > TSP and i < len(AA) - 1: i += 1; r = pusk('скоп', SS, HS, SROK, [m, AA[i], hB])
        if r[0] != 'ok':
            p = do_konca(ex, 'скоп', SS, HS, [[m, AA[i], hB]], [1, 2, 3, 4], TVERH)
            if p: pisat(f'скопление {m} с {AA[i]}: {p}'); break
        t1 = sch['cpu']; p = do_konca(ex, 'скоп', 8, HSV, [[m, hB, -1]], [1, 2, 3, 4], TVERH)
        if p: pisat(f'скопление {m} выше {hB}: {p}'); break
        a0 = AA[i]; tab += [m, AA[i], -1]; pisat(f'скопление {m}: с {AA[i]}, до {hB} {t1:.0f} с, выше {sch["cpu"] - t1:.0f} с, вершин {sch["ver"]}, запусков {sch["zad"]}')
    sch.update(cpu=0.0, ver=0, zad=0); p = do_konca(ex, 'осн', SS, H, [[i, CH] + tab for i in range(CH)], [3, 4, 5, 6])
    pisat(f'разбор до {H}: ' + (p or 'закрыт') + f', процессорных {sch["cpu"]:.0f} с, вершин {sch["ver"]}, запусков {sch["zad"]}')
pisat(f'k = {K}, версия {VERS}: ' + ('НЕ ЗАКРЫТО' if p else f'({LL},{SS}) ЗАКРЫТ') + f', прошло {time.time() - T0:.0f} с, скопления ' + ' '.join(f'{tab[i]}:{tab[i + 1]}' for i in range(0, len(tab), 3)))

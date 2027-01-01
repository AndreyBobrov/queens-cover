#!/usr/bin/env python3
"""Распорядитель первой программы при k = 20 000. Каждая ступень: случай (l, sigma), порог c, подстановка C0 (оценка m_A, доказанная раньше).
1) скопления: для каждого m берём наименьшее начало A из списка, которое закрылось; выше B = 10 000 отдельно с sigma = 8;
2) основной разбор при этих скоплениях; не успевшие части делятся глубже. Все ответы в otvety.txt, итоги в stupeni.txt."""
import subprocess, sys, time, os
from concurrent.futures import ThreadPoolExecutor
K, B, H, HS, P = 20000, 10000, 1700, 1000, int(os.environ.get('P', 20))
AA = [30, 40, 60, 80, 100, 150, 200, 300, 400, 500, 650, 800, 1000, 1200, 1400, 1550, 1690]
STUP = [  # l, sigma, c, C0, откуда C0
 (4,4,.78,0,'-'), (4,4,.70,.78,'(4,4)'), (4,4,.65,.70,'(4,4)'), (4,4,.62,.65,'(4,4)'), (4,4,.60,.62,'(4,4)'),
 (2,5,.56,.60,'(4,4)'), (2,5,.53,.56,'(2,5)'), (2,5,.515,.53,'(2,5)'), (2,4,.4985,.515,'(2,5)'), (1,5,.482,.515,'(2,5)'),
 (3,4,.56,.60,'(4,4)'), (3,4,.535,.56,'(3,4)'), (0,6,.50,.60,'(4,4)'), (0,6,.462,.50,'(0,6)'),
 (2,2,.465,.4985,'(2,4)'), (1,4,.462,.482,'(1,5)'), (0,4,.43,.462,'(1,4)'), (0,4,.397,.43,'(0,4)')]
otv = open('otvety.txt', 'a', buffering=1); itog = open('stupeni.txt', 'a', buffering=1)
def pusk(C0, args, dele=''):
    e = dict(os.environ, C0=str(C0));  e.pop('DELENIE', None)
    if dele: e['DELENIE'] = dele
    r = subprocess.run(['nice', '-n', '19', './razbor'] + [str(a) for a in args], capture_output=True, text=True, env=e).stdout.strip()
    otv.write(f'C0={C0} D={dele or "-"} {r}\n'); return r.split(' ', 1)[0] if r else 'ПУСТО'
def stupen(l, s, c, C0):
    t0 = time.time(); ex = ThreadPoolExecutor(P)
    verh = {m: ex.submit(pusk, C0, ['скоп', K, l, 8, c, HS, 200, m, B, -1]) for m in range(1, 10)}
    niz = {(m, a): ex.submit(pusk, C0, ['скоп', K, l, s, c, HS, 25, m, a, B]) for m in range(1, 10) for a in AA if a >= 60 * (m - 2)}
    tab = []
    for m in range(1, 10):
        ok = [a for a in AA if (m, a) in niz and niz[m, a].result() == 'ok']
        if ok and verh[m].result() == 'ok': tab += [m, min(ok), -1]
    n = 200; ocher = [(i, '') for i in range(n)]; zad = 0
    for krug, (sek, delit) in enumerate(((30, 0), (240, 3), (400, 4), (1000, 5), (1800, 0))):  # срок и глубина деления неуспевших; деление отключает прыжки до этой глубины, поэтому сначала даём больше времени
        f = [(x, ex.submit(pusk, C0, ['осн', K, l, s, c, H, sek, x[0], n] + tab, x[1])) for x in ocher]; plokho = []
        for x, r in f:
            r = r.result(); zad += 1
            if r == 'ОБРЫВ': plokho.append(x)
            elif r != 'ok': return False, tab, f'{r} часть {x}', time.time() - t0
        if not plokho: return True, tab, f'задач {zad}, кругов {krug + 1}', time.time() - t0
        ocher = [(i, (dl + ',' if dl else '') + f'{delit}:{j}:12') for i, dl in plokho for j in range(12)] if delit else plokho
        itog.write(f'   ({l},{s}) c={c}: круг {krug + 1}, не успело {len(plokho)}\n')
    return False, tab, f'не хватило кругов, осталось {len(plokho)}', time.time() - t0
import re, hashlib
VERS = hashlib.md5(b''.join(open(f, 'rb').read() for f in ('razbor80.cpp', 'cena80.h', 'vyvod.h')) + repr((K, B, H, HS)).encode()).hexdigest()[:8]  # ответы другой версии программы не берём
subprocess.run('g++ -O3 -march=native -std=c++17 -w -o razbor razbor80.cpp', shell=True, check=True)  # собираем сами, чтобы версия относилась к запущенной программе
dok = {}
for x in open('stupeni.txt'):  # продолжение: закрытые ступени не повторять
    m = re.match(r'\d\d:\d\d \((\d),(\d)\) c=([\d.]+) C0=([\d.]+) версия ' + VERS + ': ЗАКРЫТО', x)
    if m: a = (int(m[1]), int(m[2])); dok[a] = min(float(m[3]), dok.get(a, 1)); STUP = [q for q in STUP if (q[0], q[1], q[2], q[3]) != a + (float(m[3]), float(m[4]))]
for l, s, c, C0, otk in STUP:
    if C0:  # подстановка законна, только если такая оценка уже доказана для случая не легче этого
        # или случай (4,4): у каждого нарушителя один из двух противоположных краёв не хуже (4,4), а m_A от выбора края не зависит
        assert any((L >= l and S >= s or L >= 4 and S >= 4) and v <= C0 + 1e-9 for (L, S), v in dok.items()), (l, s, c, C0)
    ok, tab, prim, t = stupen(l, s, c, C0)
    itog.write(f'{time.strftime("%H:%M")} ({l},{s}) c={c} C0={C0} версия {VERS}: {"ЗАКРЫТО" if ok else "НЕТ"}, {t:.0f} с, скопления {tab}, {prim}\n')
    if ok: dok[l, s] = min(c, dok.get((l, s), 1))
itog.write('конец\n')

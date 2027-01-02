#!/usr/bin/env python3
"""svodka700.py ПАПКА_РАЗБОРА ПАПКА_СКОПЛЕНИЙ: таблица первой программы из журналов; ПАПКА24 ПАПКА33 (с otvety.txt): таблица второй."""
import re, sys, os, glob, collections
A, B = sys.argv[1:3]; v = collections.defaultdict(int); p = lambda n: f'{n:,}'.replace(',', ' ')
if os.path.exists(A + '/otvety.txt'):
    for D, c in ((A, '(2,4)'), (B, '(3,3)')):
        for l in open(D + '/otvety.txt', errors='replace'):
            m = re.match(r'D=\S+ ARG=.*?=> (\S+) (скоп|осн) 700 \d \d+ \d+ \S+ (\d+)', l)
            if not m: print('??', l[:90]); continue
            x = re.search(r'вершин (\d+)', l)
            if m[1] == 'ok' and x: v[c, m[2], m[3] if m[2] == 'скоп' else ''] += int(x[1]); v[c, 'n', m[2]] += 1
            else: v[c, 'НЕ', m[1]] += 1
else:
    for f in glob.glob(B + '/*.txt'):
        t = open(f, errors='replace').read(); c = '(2,4)' if os.path.basename(f)[:2] == '24' else '(3,3)'; assert 'ОШИБКА' not in t and 'НЕ ЗАКРЫТО' not in t and 'все верны' in t, f
        for m, w in re.findall(r'скопление m=(\d+) [^;]*: ЗАКРЫТО; вершин (\d+)', t): v[c, 'скоп', m] += int(w)
    pr = collections.Counter(); vr = 0
    for f in glob.glob(A + '/*.txt'):
        t = open(f, errors='replace').read(); c = '(2,4)' if os.path.basename(f)[:2] == '24' else '(3,3)'; ok = re.search(r'основной: ЗАКРЫТ[АО]', t) and 'ОШИБКА' not in t and 'НЕТ,' not in t and 'все верны' in t
        v[c, 'n', 'осн' if ok else 'НЕ ЗАКРЫТО'] += 1; v[c, 'осн', ''] += int(re.search(r'основной: [^;]*; вершин (\d+)', t)[1]); vr += float(re.search(r'^время ([\d.]+)', t, re.M)[1])
        for n, r in ((r'правило Р закрыло (\d+)', 'Р'), (r'запретом плотных начал (\d+)', 'запреты'), (r'правило П закрыло (\d+)', 'П'), (r'леммой 6 с уточнениями (\d+)', 'лемма 16'), (r'закрытий парой (\d+)', 'пересчитано парой'), (r'мест ценой троек и пар (\d+)', 'пересчитано мест'), (r'закрыто сразу (\d+)', 'лемма 33 сразу')):
            x = re.search(n, t); pr[c, r] += int(x[1]) if x else 0
    print('процессорных секунд в разборе', round(vr)); [print(k, p(n)) for k, n in sorted(pr.items())]
for k in sorted(v, key=str): print(k, p(v[k]))

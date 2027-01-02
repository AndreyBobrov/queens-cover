#!/usr/bin/env python3
"""zadachi_iz_otvetov.py ПАПКА24 ПАПКА33 > zadachi700.txt: список заданий для vse_zakrytiya.sh из ответов vedi_m.py (файлы otvety.txt). Каждая строка: деление|SNIZ|аргументы."""
import re, sys
n = 0
for D, s in ((sys.argv[1], '4'), (sys.argv[2], '3')):
    for l in open(D + '/otvety.txt', errors='replace'):
        if '=> вне условий' in l or 'ОСТАТОК' in l: print('пропущено', l[:110], file=sys.stderr); continue
        m = re.match(r'D=(\S+) ARG=(.*?) => (ok|ОБРЫВ) (\S+) (\S+) (\S+) (\S+) (\S+) (\S+) (.*?) \|', l); assert m, l[:120]
        if m[3] != 'ok': print('не ok', l[:110], file=sys.stderr); continue
        print(m[1] + '|' + (s if m[2].endswith(' SNIZ') else '-') + '|' + ' '.join(m.groups()[3:8]) + ' 3000 ' + m[10]); n += 1
print('заданий', n, file=sys.stderr)

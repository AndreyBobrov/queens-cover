#!/usr/bin/env python3
"""Долгий счёт razbor по одному началу на запуск. Можно запускать несколько раз сразу (каждое начало берёт один), прерывать и продолжать.
python3 lestnica.py K HO "m A m A ..." ПАПКА ПРОЦЕССОВ СРОК_С [PROV2] ; программа razbor_u рядом. Начало закрыто, если в файле «ЗАКРЫТА ТОЛЬКО ВЗЯТАЯ ЧАСТЬ ЗАДАЧ» или «ЗАКРЫТО» и нет «ОШИБКА»."""
import sys, os, re, subprocess, time
from concurrent.futures import ThreadPoolExecutor
K, HO, T, D, P, S = sys.argv[1], sys.argv[2], sys.argv[3].split(), sys.argv[4], int(sys.argv[5]), sys.argv[6]; PROV = len(sys.argv) > 7
H = os.path.dirname(os.path.abspath(__file__)); BIN = H + '/' + os.environ.get('BIN', 'razbor_u'); os.makedirs(D, exist_ok=True)
E = dict(os.environ, K=K, HO=HO, UL='80', GR='40', POPYT=os.environ.get('POPYT', '6'), LAM='0', LIMO='1000', PROBO='300', LIMF='1000', DIJ='0', KRAJ='7', NP2='0', MARG='220', XM='200', VV='400', ZAP1='65536', BMAX='3000000', SROK=S, ZAD='1000000000')
if PROV: E['PROV2'] = '1'
tab = [x for i in range(0, len(T), 2) for x in (T[i], T[i + 1], '-1')]
def chislo(l, s):  # сколько начал: спрашиваем саму программу
    r = subprocess.run([BIN, 'osn', l, s, '0.6', '3', '0', '100000', '0'] + tab, env=dict(E, SROK='2'), capture_output=True).stdout.decode('utf8', 'replace').replace('\0', ''); return int(re.search(r'задач (\d+), взято', r)[1])
N = {c: chislo(*c) for c in (('2', '4'), ('3', '3'))}; print('начал:', N, flush=True)
Z = sorted([(c, l, s) for (l, s), n in N.items() for c in range(n)]); PRED = os.environ.get('PERVYE'); Z = [z for z in Z if z[0] < int(PRED)] if PRED else Z
def zakr(t): return bool(re.search(r'основной: ЗАКРЫТ[АО]', t)) and 'ОШИБКА' not in t and 'НЕТ' not in t
def odin(z):
    c, l, s = z; f = f'{D}/{l}{s}_{c}'
    if os.path.exists(f + '.txt'): return
    try: os.close(os.open(f + '.lock', os.O_CREAT | os.O_EXCL))
    except FileExistsError: return
    t0 = time.time(); r = subprocess.run(['nice', '-n', '19', BIN, 'osn', l, s, '0.6', '3', str(c), str(N[l, s]), '0'] + tab, env=E, capture_output=True).stdout.decode('utf8', 'replace').replace('\0', '')
    open(f + '.txt', 'w').write(r + f'\nвремя {time.time() - t0:.1f}\n'); os.remove(f + '.lock')
    if not zakr(r): print('НЕ ЗАКРЫТО', l + s, c, re.findall(r'задача \d+ (\{[^}]*\})', r)[:2], f'{time.time() - t0:.0f} с', flush=True)
with ThreadPoolExecutor(P) as X: list(X.map(odin, Z))
g = [f for f in os.listdir(D) if f.endswith('.txt')]; ok = sum(zakr(open(f'{D}/{f}').read()) for f in g); print(f'готово {len(g)} из {sum(N.values())}, закрыто {ok}', flush=True)

# Густой ли край. Строка f хорошая с окном W: f свободна и среди f+1..f+W (вглубь доски) свободны хотя бы две,
# то есть три свободные линии помещаются в окно ширины W.
# Печатает номер первой хорошей строки, считая свободные от края (0 крайняя).
# Линия '?' может быть и свободной, и занятой (накрытие от неё не зависит), но занятых столбцов и занятых строк не больше 2k+1.
# Поэтому берётся худший случай: наибольший номер f при всех допустимых выборах '?'; 'нет', если хорошей строки можно избежать совсем.
# запуск: python3 instr/kraj.py W dannye/polnyj_25.txt ...     набор: столбцы, строки, разности x-y, суммы x+y; # занято, . свободно, ? любая
import sys
from collections import Counter
from functools import lru_cache

@lru_cache(None)
def nomer(z, W):
    r = (len(z) + 1) // 2 - z.count('#')          # столько '?' ещё могут быть заняты
    S = {(0,) * W: {0: 0}}; hud = -1              # последние W линий (1 свободна) -> {занято '?': больше всего свободных}
    for c in z:
        T = {}
        for s, M in S.items():
            for e in ((0,) if c == '#' else (1,) if c == '.' else (0, 1)):
                for u, m in M.items():
                    u2 = u + (c == '?' and e == 0)
                    if u2 > r: continue
                    t = s + (e,)
                    if e and sum(t) >= 3:          # третья свободная в окне: первая из них хорошая
                        hud = max(hud, m - sum(s)); continue
                    q = T.setdefault(t[1:], {}); q[u2] = max(q.get(u2, -1), m + e)
        S = T
    return None if S else hud

if __name__ == '__main__':
    W = int(sys.argv[1])
    for f in sys.argv[2:]:
        C = Counter(); N = 0; hudsh = {}
        for l in open(f):
            if l[0] != 'L': continue
            p = tuple(l.split()[1:5])
            for z in p[:2]:
                for c in (z, z[::-1]):
                    N += 1; j = nomer(c, W); C['нет' if j is None else j] += 1
                    v = 999 if j is None else j
                    if v > 2: hudsh[p] = max(v, hudsh.get(p, 0))
        print(f'W={W} {f}: краёв {N}; номер f: {sorted(C.items(), key=lambda t: (isinstance(t[0], str), t[0]))}', flush=True)
        for p in sorted(hudsh, key=lambda p: -hudsh[p])[:int(__import__("os").environ.get("PRIM", 0))]: print('   ', hudsh[p], *p)

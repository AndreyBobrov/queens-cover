# Проверка леммы 4 из stroenie.md: строки f, f+p, f+p+q из F, ниже f ровно j строк F, h=p+q, d=НОД(p,q), m=НОК(p,q,h),
# X=12(g+j)+4(p+h). Тогда для a(x)=1[x+f из U]:  (T^p-1)(T^q-1)(T^h-1)a не ноль не больше X раз на [e1,e2-h],
# а a(x+m)!=a(x) не больше 3mX+2m раз на [e1,e2-m+h]. То же для V.   запуск: python3 instr/lemma4.py доля файл...
import sys
from math import gcd
from random import Random
def lcm(*a):
    r = 1
    for t in a: r = r * t // gcd(r, t)
    return r
def mnozh(p):
    x, y, d, s = p; h = (len(x) - 1) // 2
    return ({i - h for i, c in enumerate(x) if c == '.'}, {i - h for i, c in enumerate(y) if c == '.'},
            {i - 2 * h for i, c in enumerate(s) if c == '#'}, {-(i - 2 * h) for i, c in enumerate(d) if c == '#'})
def storona(E, F, U, V, k):
    if k >= 2: E, F, V = F, E, {-v for v in V}
    if k % 2: F, U, V = {-y for y in F}, {-v for v in V}, {-u for u in U}
    return E, F, U, V
dolya = float(sys.argv[1]); R = Random(3)
for fn in sys.argv[2:]:
    N = pr = 0; mz = mw = 0; oz = ow = 0.0
    for l in open(fn):
        if l[0] != 'L' or R.random() > dolya: continue
        # '?' на осях считаем занятыми: E и F только точно свободные линии, накрытие E x F от этого не портится
        q = mnozh(l.split()[1:5]); N += 1
        for k in range(4):
            E, F, U, V = storona(*q, k)
            if len(E) < 2: continue
            g = len(U) + len(V) + 2 - len(E) - len(F); e1, e2 = min(E), max(E); L = sorted(F)
            assert g >= 0 and all((x + y in U) or (y - x in V) for x in E for y in F)
            for j in range(min(4, len(L) - 3)):
                f = L[j]
                for i1 in range(j + 1, min(j + 4, len(L))):
                    for i2 in range(i1 + 1, min(i1 + 4, len(L) - 1)):
                        p = L[i1] - f; h = L[i2] - f; qq = h - p
                        if h > 9: continue
                        m = lcm(p, qq, h); X = 12 * (g + j) + 4 * (p + h)
                        for W, lo, hi in ((U, e1, e2), (V, -e2, -e1)):
                            a = lambda x: int((x + f) in W)
                            P = {}
                            for s1, t1 in ((p, 1), (0, -1)):
                                for s2, t2 in ((qq, 1), (0, -1)):
                                    for s3, t3 in ((h, 1), (0, -1)): P[s1 + s2 + s3] = P.get(s1 + s2 + s3, 0) + t1 * t2 * t3
                            z = sum(sum(c * a(x + s) for s, c in P.items()) != 0 for x in range(lo, hi - h + 1))
                            w = sum(a(x + m) != a(x) for x in range(lo, hi - m + h + 1))
                            assert z <= X and w <= 3 * m * X + 2 * m, (l, p, qq, z, X, w)
                            pr += 1; mz = max(mz, z); mw = max(mw, w); oz = max(oz, z / X)
    print(f'{fn}: наборов {N}, проверок {pr}, нарушений нет; наибольшее число ненулевых {mz} (доля оценки {oz:.2f}), сломов {mw}', flush=True)

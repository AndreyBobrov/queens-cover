# Строение наборов линий без условия чётности: проверка лемм 1-3 из stroenie.md и сводка по видам.
# Наборы даёт src/bez_chetnosti_b.cpp без закона параллелограмма:  NP=1 ./bez_chetnosti_b 25 1 9 > n25.txt
# только симметричные (быстро, доски до 61):  SIMM=3 NP=1 ./bez_chetnosti_b 61 1 1 > s61.txt   (1 все симметрии, 2 два отражения, 3 поворот на 180)
# запуск: python3 src/stroenie.py n25.txt [s61.txt ...]
# В строке набора: # занято, . свободно, ? безразлично; столбцы, строки, разности x-y, суммы x+y.
import sys
from collections import Counter

def nabory(f):
    for l in open(f):
        if l[0] == 'L': yield l.split()[1:5]

# ---- закон параллелограмма: границы величины 2(сумма x^2 + сумма y^2) - (сумма d^2 + сумма s^2)
def zakon(p):
    n = len(p[0]); m = (n + 1) // 2
    def kv(z, big):
        h = len(z) // 2; o = [abs(i - h) for i, c in enumerate(z) if c == '#']; nf = [abs(i - h) for i, c in enumerate(z) if c != '.']
        return sum(t * t for t in o) + (m - len(o)) * (max(nf) if big else min(nf)) ** 2
    x, y, d, s = p
    return 2 * kv(x, 0) + 2 * kv(y, 0) - kv(d, 1) - kv(s, 1), 2 * kv(x, 1) + 2 * kv(y, 1) - kv(d, 0) - kv(s, 0)

# ---- вид: у каждого класса чётности каждой линии шаг h с наименьшей суммой "сломы + 2h"
def slom(z, h): return sum(1 for i in range(len(z) - h) if z[i] != z[i + h] and '?' not in (z[i], z[i + h]))
def shag(c):
    s = [slom(c, h) + 2 * h for h in range(1, 7)]; b = min(range(6), key=lambda i: s[i]); return b + 1, s[b] - 2 * (b + 1)
def vid(p):
    q = [shag(z[e::2]) for z in p for e in (0, 1)]; h = {a for a, _ in q}
    return ('сплошной' if h == {1} else 'шаг 3' if h == {3} else 'смесь 1 и 3' if h <= {1, 3} else 'другой'), max(b for _, b in q)

# ---- множества в координатах от центра: E столбцы, F строки, U суммы, V разности y-x
def mnozh(p):
    x, y, d, s = p; h = (len(x) - 1) // 2
    return ({i - h for i, c in enumerate(x) if c == '.'}, {i - h for i, c in enumerate(y) if c == '.'},
            {i - 2 * h for i, c in enumerate(s) if c == '#'}, {-(i - 2 * h) for i, c in enumerate(d) if c == '#'})
def storona(E, F, U, V, k):  # 0 низ, 1 верх, 2 и 3 бока
    if k >= 2: E, F, V = F, E, {-v for v in V}
    if k % 2: F, U, V = {-y for y in F}, {-v for v in V}, {-u for u in U}
    return E, F, U, V

def kray(F):
    L = sorted(F); S = set(F)
    for f in L[:8]:
        if f + 1 in S and f + 2 in S: return 'три подряд'
        if (f + 1 in S and f + 3 in S) or (f + 2 in S and f + 3 in S): return 'решётка по 3'
    return 'прочее'

def lemmy(E, F, U, V, st):
    assert all((x + y in U) or (y - x in V) for x in E for y in F)
    g = len(U) + len(V) + 2 - len(E) - len(F); e1, e2 = min(E), max(E); L = sorted(F); S = set(F)
    if len(E) < 2: return
    for j, f in enumerate(L[:-3][:8]):
        for i in range(3):  # лемма 1
            y = L[j + i]; r = sum((x + y in U) + (y - x in V) - (x in E) for x in range(e1, e2 + 1)); assert 0 <= r <= 2 * (g + j + i)
        if f + 1 in S and f + 2 in S:  # лемма 2
            for W, o in ((U, 1), (V, -1)):
                b = sum(((o * x + f + 1 + o) in W) != ((o * x + f + 1 - o) in W) for x in range(e1, e2 + 1))
                assert b <= 16 * (g + j) + 18; st['лемма 2'] += 1; st['лемма 2, больше всего сломов'] = max(st['лемма 2, больше всего сломов'], b)
        for base, sg, C in ((f, 1, 10), (f + 3, -1, 14)):  # лемма 3
            if not (f + 3 in S and (base + sg in S) and (base + 2 * sg not in S)): continue
            X = 12 * (g + j) + C
            for W, Z in ((U, E), (V, {-x for x in E})):
                a = lambda x: (sg * x + base) in W
                lo, hi = (min(Z), max(Z)) if sg == 1 else (-max(Z), -min(Z))
                z = sum(a(x + 3) - a(x + 1) - a(x) + a(x - 2) != 0 for x in range(lo + 2, hi + 1)); w = sum(a(x + 6) != a(x) for x in range(lo, hi - 2))
                assert z <= X and w <= 8 * X + 6; st['лемма 3'] += 1; st['лемма 3, больше всего сломов'] = max(st['лемма 3, больше всего сломов'], w)

for f in sys.argv[1:]:
    N = 0; V = Counter(); K = Counter(); st = Counter(); lo = []; zap = 0; sl = 0
    for p in nabory(f):
        N += 1; v, s = vid(p); V[v] += 1; sl = max(sl, s); a, b = zakon(p); lo.append(a); zap += a > 0 or b < 0
        if '?' in p[0] + p[1]: continue
        q = mnozh(p)
        for k in range(4): t = storona(*q, k); K[kray(t[1])] += 1; lemmy(*t, st)
    if not N: print(f, 'пусто'); continue
    n = len(p[0]); k = (n - 1) // 4
    print(f'{f}: доска {n}, наборов {N}; виды ' + ', '.join(f'{a} {b / N:.3f}' for a, b in V.most_common()) + f'; сломов в классе не больше {sl}; закон запрещает {zap / N:.3f}, наименьшая разность/k^2 {min(lo) / k ** 2:.1f}')
    print('   края:', {a: round(b / sum(K.values()), 4) for a, b in K.items()}, ' нарушений лемм нет:', dict(st), flush=True)

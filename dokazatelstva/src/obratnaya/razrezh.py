# Проверка к razrezh.md на случайных накрытиях: python3 razrezh.py зерно секунды. E, F свободные столбцы и строки, U суммы, V разности.
# phi_{y1,y2}(x) = 1[y1-x in V] - 1[y2+x in U]; плохие классы по t = y2-y1: есть z в [x0-t, b] с phi != 0.
import random, sys, time
G = random.Random(int(sys.argv[1])); T = float(sys.argv[2]); st = {}
def z(im, l, r):
    a = st.setdefault(im, [0, 0, 0]); a[0] += 1; a[1] += l > r; a[2] += l == r
def nakr():
    w = G.randint(6, 40); h = G.randint(6, 40); v = G.randint(0, 3)
    if v == 0: E = [x for x in range(w) if G.random() < .6]; F = [y for y in range(h) if G.random() < .5]
    elif v == 1: d = G.randint(1, 5); E = [x for x in range(w) if x % d == 0 or G.random() < .1]; F = [y for y in range(h) if y % d == 0 or G.random() < .1]
    elif v == 2: E = list(range(w)); F = sorted(G.sample(range(h), min(h, G.randint(3, 6))))
    else: d = G.randint(2, 7); q = G.randint(1, d - 1); E = [x for x in range(w) if x % d in (0, q)]; F = [y for y in range(h) if y % d in (0, q)]
    if len(E) < 2 or len(F) < 3: return None
    kl = [(x, y) for x in E for y in F]; U = set(); V = set(); m = G.random(); s = G.randint(2, 5); c = G.randrange(s)
    if G.random() < .5: G.shuffle(kl)
    for x, y in kl:
        if x + y in U or y - x in V: continue
        if G.random() < .15: su = G.random() < m
        else: su = (x + y) % s == c
        (U.add(x + y) if su else V.add(y - x))
    for q in range(G.randint(0, 3)): (U if G.random() < .5 else V).add(G.randint(-w, w + h))
    return E, F, U, V
def plokhie(U, V, a, b, y1, y2):
    t = y2 - y1; P = set()
    for x0 in range(a, min(a + t, b + 1)):
        for q in range(x0 - t, b + 1, t):
            if (y1 - q in V) != (y2 + q in U): P.add(x0 % t); break
    return P
c = lambda n, t: -(-n // t); t0 = time.time(); n = 0
while time.time() - t0 < T:
    N = nakr()
    if not N: continue
    n += 1; E, F, U, V = N; Es = set(E); Fs = set(F); a, b = E[0], E[-1]; W = b - a
    pot = lambda x, y, s: (x + y in U) + (y - x in V) - s
    R = {y: sum(pot(x, y, x in Es) for x in range(a, b + 1)) for y in F}
    L = lambda x, y1, y2: sum(pot(x, y, y in Fs) for y in range(y1 + 1, y2))
    for _ in range(4):
        i, j, l = sorted(G.sample(range(len(F)), 3)); y0, y1, y2 = F[i], F[j], F[l]; B = {}
        for p, q, dj in ((y0, y1, j - i), (y0, y2, l - i), (y1, y2, l - j)):
            B[p, q] = plokhie(U, V, a, b, p, q); z('лемма о плохих классах', 2 * len(B[p, q]), 2 * dj + L(a, p, q) + L(b, p, q) + R[p] + R[q])
            z('  порча: без R нижней', 2 * len(B[p, q]), 2 * dj + L(a, p, q) + L(b, p, q) + R[q])
        t1, t2, s = y1 - y0, y2 - y0, y2 - y1; B1, B2, B3 = B[y0, y1], B[y0, y2], B[y1, y2]
        for x in range(a, b + 1):
            if x % t1 not in B1 and x % t2 not in B2:
                if x % s not in B3: z('S-3 в точке', int(x in Es), pot(x, y0, x in Es))
                z('  порча: без третьего множества', int(x in Es), pot(x, y0, x in Es))
        z('S-3 счёт', len(E), R[y0] + len(B1) * c(W + 1, t1) + len(B2) * c(W + 1, t2) + len(B3) * c(W + 1, s))
        if y0 + 2 * t1 in Fs and 2 * t1 <= W + 1:
            B2 = plokhie(U, V, a, b, y0, y0 + 2 * t1); z('S-AP счёт', len(E), R[y0] + len(B1) * c(W + 1, t1) + len(B2) * c(W + 1, 2 * t1))
            for x in range(a, b + 1):
                if x % t1 not in B1:
                    if (x - t1) % (2 * t1) not in B2: z('S-AP в точке', int(x in Es), pot(x, y0, x in Es))
                    z('  порча: без второго множества', int(x in Es), pot(x, y0, x in Es))
print('накрытий', n)
for k, v in st.items(): print(f'{k:36s} случаев {v[0]:9d} нарушений {v[1]:7d} равенств {v[2]}')

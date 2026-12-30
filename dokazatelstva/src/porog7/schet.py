"""Счёт раздела 4 porog7.md: верхняя оценка m_A + m_B через три строки 0 < b < c.  запуск: python3 src/porog7/schet.py 6e7
Для каждого L (потери крайней строки) закреплены D1 и K. Все слагаемые, делённые на k, не растут с k при d0, растущем как sqrt(k)."""
import math, sys
TAB = {0: (1, 50), 1: (30, 25), 2: (30, 25), 3: (64, 20), 4: (64, 20)}
def I2(k, R, d, p): return R * (2 * k / d + 1) + 2 * (23 * d + 3 * p + 30) + d      # 4.31 d (d+1) < n
def I1(k, R, d, p): return R * (2 * k / d + 1) + 2 * (51 * d + 3 * p + 60) + d      # d <= 0.002 n
def II(k, q, d): return 2 * (4 + q) * (2 * k / d + 1)
def verh(k, R, p, q, D):
    """наибольшее min(I, II) по всем d >= D: на [D, ds] берём I2, на [ds, d0] I1 (обе выпуклы), дальше II (убывает)"""
    n = 4 * k + 1; ds = math.sqrt(n / 4.31) - 1; assert 1 <= D <= ds < .002 * n
    lo, hi = ds, .002 * n
    for _ in range(100):
        m = (lo + hi) / 2
        if I1(k, R, m, p) < II(k, q, m): lo = m
        else: hi = m
    return max(I2(k, R, D, p), I2(k, R, ds, p), I1(k, R, ds, p), I1(k, R, lo, p), II(k, q, lo))
def T(k, L, D1, K):
    best = (0,)
    for b in range(1, D1 + 1):
        D3 = K * (4 + b); c = b + D3
        t = (L, verh(k, L, 0, b, D1), verh(k, L, 0, c, D1 + D3), verh(k, 8 + 2 * b, b, c, D3))
        if sum(t) > best[0]: best = (sum(t), b, t)
    return best
if __name__ == '__main__':
    for n in map(float, sys.argv[1:] or ['6e7']):
        k = n / 4; r = {L: T(k, L, *TAB[L]) for L in TAB}
        for L in TAB: print(f'L={L} D1,K={TAB[L]}: m/k <= {r[L][0] / k:.4f}, худшее b={r[L][1]}, слагаемые/k', [round(z / k, 4) for z in r[L][2]])
        s = max(r[i][0] + r[j][0] for i in TAB for j in TAB if i + j <= 4)
        print(f'n = {n:.3g}: наибольшая сумма {s / k:.4f} k; нужно <= k-94:', s <= k - 94)
    # лемма 11 при E <= 0.07k и k >= 5e6
    for k in (5e6, 1.5e7, 1e9):
        for E in (0, 56, 268500, .07 * k):
            ro = k - E - 7; A = 4 / 3 * (ro + .5) ** 3
            q = max(A + (2 * E + 28) * (k + 2) ** 2 + 2 * E * (3 * k + E + 9) ** 2 + 8 * (5 * k) ** 2, A + (4 * E + 32) * (2 * k + E + 11) ** 2 + 8 * (6 * k + 1) ** 2)
            assert q < (2 * k - 2) * (2 * k - 3) * (2 * k - 4) / 3, (k, E)
    print('лемма 11 при E = 0, 56, 268500, 0.07k и k = 5e6, 1.5e7, 1e9: выполнена')

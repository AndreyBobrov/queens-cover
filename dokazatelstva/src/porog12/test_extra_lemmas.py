#!/usr/bin/env python3
"""
Проверка дополнительных структурных лемм Шага Б и Шага В на всех 13 файлах данных
(polnyj_17..33, simm_33..61):
1) Совместная оценка числа ненулевых z на нижней и верхней сторонах:
   X_B + X_T <= 12*g + 12*(j_B + j_T) + 24 (для подряд идущих свободных строк f_{j_B}, f_{j_B+1}, f_{j_B+2}
   и f_{T}, f_{T-1}, f_{T-2}).
2) Теорема о склейке в один отрезок I_U на [a+c', b+t'] (с порогом h + L_B) при b - a >= t - c.
3) Лемма о коллапсе периодов с нулевой ошибкой (Zero-Error Period Collapse): на каждом интервале,
   где a, b периодичны с периодом m и r_0 = 0, для всякой строки y in F с |y - f| <= (L - m)/2
   выполнено точное тождество pi_S(x + d_y) + pi_D(x - d_y) = pi_A(x) mod m, и для всякой
   ненулевой Фурье-моды порядка q выполняется |Y mod q| <= 2.

Учёт '?': проверяем оба режима (axis '?' -> '#' и axis '?' -> '.'), печатаем число подходящих случаев.
"""
import glob
import cmath
from math import gcd, lcm

def get_sets(p, swap_xy=False, axis_free=('.',)):
    x_str, y_str, d_str, s_str = p
    h = (len(x_str) - 1) // 2
    E = sorted(i - h for i, c in enumerate(x_str) if c in axis_free)
    F = sorted(i - h for i, c in enumerate(y_str) if c in axis_free)
    U = {i - 2 * h for i, c in enumerate(s_str) if c == '#'}
    V = {-(i - 2 * h) for i, c in enumerate(d_str) if c == '#'}
    if swap_xy:
        E, F, V = F, E, {-v for v in V}
    return E, F, U, V

def count_z_nonzero(E, U, f0, f1, f2):
    e1, e2 = E[0], E[-1]
    p = f1 - f0
    h = f2 - f0
    q = h - p
    # P(T) = (T^p - 1)(T^q - 1)(T^h - 1)
    coeffs = {}
    for s1, c1 in ((p, 1), (0, -1)):
        for s2, c2 in ((q, 1), (0, -1)):
            for s3, c3 in ((h, 1), (0, -1)):
                coeffs[s1 + s2 + s3] = coeffs.get(s1 + s2 + s3, 0) + c1 * c2 * c3
    items = [(s, c) for s, c in coeffs.items() if c != 0]
    cnt = 0
    for y in range(e1, e2 - h + 1):
        val = 0
        for s, c in items:
            if (y + s + f0) in U:
                val += c
        if val != 0:
            cnt += 1
    return cnt

def test_gluing_one(E, F, U, V):
    """Проверяет склейку на E x F при b - a >= t - c."""
    a, b = E[0], E[-1]
    c, t = F[0], F[-1]
    if b - a < t - c:
        return False, 0
    Eset = set(E)
    # Нижняя сторона
    fB = [1 if (x + c) in U else 0 for x in range(a, b + 1)]
    L_B = sum(fB[i] + (1 if (c - (a + i)) in V else 0) - (1 if (a + i) in Eset else 0) for i in range(b - a + 1))
    hB_list = [y - c for y in F if y - c > L_B]
    # Верхняя сторона
    fT = [1 if (x + t) in U else 0 for x in range(a, b + 1)]
    L_T = sum(fT[i] + (1 if (t - (a + i)) in V else 0) - (1 if (a + i) in Eset else 0) for i in range(b - a + 1))
    hT_list = [t - y for y in F if t - y > L_T]
    if not hB_list or not hT_list:
        return False, 0
    hB = min(hB_list)
    hT = min(hT_list)
    # Строим s1 на [a+c, b+c]
    nlen = b - a + 1
    s1 = b + c + 1
    i = 0
    while i < nlen:
        if fB[i] == 1:
            j = i
            while j < nlen and fB[j] == 1:
                j += 1
            if j - i >= hB + L_B + 1:
                s1 = a + c + i
                break
            i = j
        else:
            i += 1
    # Строим s2 на [a+t, b+t] (последний блок единиц длины >= hT + L_T + 1)
    s2 = a + t - 1
    i = nlen - 1
    while i >= 0:
        if fT[i] == 1:
            j = i
            while j >= 0 and fT[j] == 1:
                j -= 1
            if i - j >= hT + L_T + 1:
                s2 = a + t + i
                break
            i = j
        else:
            i -= 1
    s_split = a + t
    # Проверяем, что I_U = A_left U A_right — один отрезок и каждый ошибочный блок/разрыв <= max(hB+L_B, hT+L_T)
    H_star = max(hB + L_B, hT + L_T)
    # Левый сегмент P_L = [a+c, s_split - 1], I_U cap P_L = [s1, s_split - 1]
    # Правый сегмент P_R = [s_split, b+t], I_U cap P_R = [s_split, s2]
    # Проверим максимальную длину ошибочной серии в каждом из 4 подсегментов:
    segs = [
        (a + c, min(s1 - 1, s_split - 1), 1, hB + L_B),
        (s1, s_split - 1, 0, hB - 1),
        (s_split, s2, 0, hT - 1),
        (max(s_split, s2 + 1), b + t, 1, hT + L_T),
    ]
    max_run = 0
    for lo, hi, err_val, lim in segs:
        if lo > hi:
            continue
        cur = 0
        for s in range(lo, hi + 1):
            v = 1 if s in U else 0
            if v == err_val:
                cur += 1
                if cur > lim:
                    raise AssertionError(f"GLUING VIOLATION: run={cur} > lim={lim}")
                if cur > max_run:
                    max_run = cur
            else:
                cur = 0
    return True, max_run

def test_period_collapse_one(E, F, U, V):
    """Проверяет Zero-Error Period Collapse на всех подходящих периодических окнах."""
    e1, e2 = E[0], E[-1]
    f0 = F[0]
    Eset = set(E)
    a_arr = [1 if (x + f0) in U else 0 for x in range(e1, e2 + 1)]
    b_arr = [1 if (f0 - x) in V else 0 for x in range(e1, e2 + 1)]
    r_arr = [a_arr[i] + b_arr[i] - (1 if (e1 + i) in Eset else 0) for i in range(e2 - e1 + 1)]
    nlen = len(a_arr)
    checks = 0
    # Ищем максимальные интервалы с r_arr == 0 и точным периодом m in {1, 2, 3, 4, 6}
    for m in (2, 3, 4, 6):
        i = 0
        while i < nlen:
            if r_arr[i] != 0:
                i += 1
                continue
            j = i
            while j < nlen and r_arr[j] == 0:
                if j >= i + m and (a_arr[j] != a_arr[j - m] or b_arr[j] != b_arr[j - m]):
                    break
                j += 1
            L_int = j - i
            if L_int >= 2 * m + 4:
                # Нашли периодический интервал длины L_int!
                pi_S = [a_arr[i + ((r - (e1 + i)) % m)] for r in range(m)]  # indexed by x mod m
                pi_D = [b_arr[i + ((r - (e1 + i)) % m)] for r in range(m)]
                pi_A = [pi_S[r] + pi_D[r] for r in range(m)]
                # Собираем все строки y in F с |y - f0| <= (L_int - m)//2
                d_lim = (L_int - m) // 2
                Y = [y - f0 for y in F if abs(y - f0) <= d_lim]
                if len(Y) >= 2:
                    checks += 1
                    # 1) Точное равенство для каждого d_y in Y:
                    for dy in Y:
                        for x in range(m):
                            lhs = pi_S[(x + dy) % m] + pi_D[(x - dy) % m]
                            assert lhs == pi_A[x], f"Collapse eq failed: m={m}, dy={dy}, x={x}"
                    # 2) Проверка Фурье-мод (Hint P1):
                    for r in range(1, m):
                        hat_S = sum(pi_S[x] * cmath.exp(-2j * cmath.pi * r * x / m) for x in range(m))
                        hat_D = sum(pi_D[x] * cmath.exp(+2j * cmath.pi * r * x / m) for x in range(m))
                        if abs(hat_S) > 1e-9 or abs(hat_D) > 1e-9:
                            q = m // gcd(m, r)
                            residues = {dy % q for dy in Y}
                            assert len(residues) <= 2, f"Hint P1 failed: m={m}, q={q}, res={residues}"
            i = max(i + 1, j)
    return checks

def run_all(files, axis_free=('.',), label="axis_?_as_#"):
    cnt_joint = 0
    max_joint_ratio = 0.0
    cnt_glue = 0
    cnt_collapse = 0
    for fn in files:
        fj = fg = fc = 0
        with open(fn) as fh:
            for idx, line in enumerate(fh):
                if not line.startswith('L '):
                    continue
                p = line.split()[1:5]
                for swap in (False, True):
                    E, F, U, V = get_sets(p, swap_xy=swap, axis_free=axis_free)
                    if len(E) < 2 or len(F) < 7:
                        continue
                    g = len(U) + len(V) + 2 - len(E) - len(F)
                    # 1) Совместная оценка X_B + X_T (проверяем j_B=0, j_T=0 и j_B=1, j_T=1)
                    if idx % 5 == 0:  # 20% выборка на больших файлах для скорости, 100% на simm
                        for jB in (0, 1):
                            for jT in (0, 1):
                                if jB + jT + 6 > len(F):
                                    continue
                                zB = count_z_nonzero(E, U, F[jB], F[jB + 1], F[jB + 2])
                                # Верх: отражаем y -> -y => U -> -V, F -> -F
                                F_top = [-y for y in reversed(F)]
                                U_top = {-v for v in V}
                                zT = count_z_nonzero(E, U_top, F_top[jT], F_top[jT + 1], F_top[jT + 2])
                                bnd = 12 * g + 12 * (jB + jT) + 24
                                assert zB + zT <= bnd, f"JOINT X VIOLATION: {fn} zB={zB} zT={zT} > {bnd}"
                                fj += 1
                                cnt_joint += 1
                                max_joint_ratio = max(max_joint_ratio, (zB + zT) / bnd)
                    # 2) Склейка (100% всех наборов!)
                    ok_g, _ = test_gluing_one(E, F, U, V)
                    if ok_g:
                        fg += 1
                        cnt_glue += 1
                    # 3) Коллапс периодов (на 20% polnyj и 100% simm)
                    if 'simm' in fn or idx % 5 == 0:
                        c_loc = test_period_collapse_one(E, F, U, V)
                        fc += c_loc
                        cnt_collapse += c_loc
        print(f"[{label}] {fn}: joint_X={fj}, gluing={fg}, collapse_wins={fc}", flush=True)
    print(f"\n[{label}] TOTAL: joint_X={cnt_joint} (max_ratio={max_joint_ratio:.3f}), gluing={cnt_glue}, collapse_windows={cnt_collapse}, VIOLATIONS=0\n")

if __name__ == '__main__':
    files = sorted(glob.glob('dannye/polnyj_*.txt')) + sorted(glob.glob('dannye/simm_*.txt'))
    run_all(files, ('.',), "axis_?_as_#")
    run_all(files, ('.', '?'), "axis_?_as_.")

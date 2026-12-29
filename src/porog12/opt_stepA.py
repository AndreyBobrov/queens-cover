#!/usr/bin/env python3
"""
Подбор оптимальных явных постоянных (W, J, n1) для Шага А (лемма о густом крае)
на основе неравенства Леммы A2:
  |E| <= 2g + 2(g+b)*ceil(L/d1) + 2(g+c)*ceil(L/d2) + 2(g+c)*ceil(L/d3),
где a=0, b=2r, c=2s (0 < r < s), J = c = 2s (ищем хорошую строку среди первых J свободных f_0..f_{J-1}).
Замечание: если среди f_0..f_{J-1} нет хорошей строки с окном W, то f_{i+2} - f_i >= W + 1 для всех 0 <= i <= J-1.
Тогда для a=0, b=2r, c=2s (с c <= J):
  f_b - f_0 >= r*(W+1),  f_c - f_0 >= s*(W+1),  f_c - f_b >= (s-r)*(W+1).
Внимание: нужно f_{c-2}+2? Нет: f_{2i+2} - f_{2i} >= W+1 при 2i <= J-1, т.е. c-2 <= J-1 <=> c <= J+1!
Для b=2r, c=2s нужно 2s-2 <= J-1 <=> J >= 2s-1 (берём J = 2s-1, это на 1 лучше!).
Также требуется c <= |F| - 2, т.е. 2s <= 2k - 2 <=> k >= s + 1.

Используем: |E| >= 2k, L <= 4k+1, g <= 4, ceil(L/d) <= (4k+1 + d - 1)/d = 4k/d + 1.
Точнее: ceil((4k+1)/d) <= (4k)/d + 1 (так как 4k+1 <= 4k + d для d >= 1, значит (4k+1)/d <= 4k/d + 1/d, а ceil <= 4k/d + 1 всегда!).
Проверим: пусть 4k = q*d + rem, 0 <= rem < d.
Если rem == 0: ceil((4k+1)/d) = q + 1 = 4k/d + 1.
Если rem >= 1: ceil((4k+1)/d) <= q + 2? СТОП! Если rem = d-1: 4k+1 = (q+1)d, ceil = q+1 < 4k/d + 1!
А если rem = 1: 4k+1 = q*d + 2 <= (q+1)d (при d >= 2), ceil = q+1 < 4k/d + 1!
ВСЕГДА ceil((4k+1)/d) <= 4k/d + 1 при d >= 1! (Доказательство: ceil((4k+1)/d) = floor((4k+d)/d) = floor(4k/d + 1) <= 4k/d + 1.)
"""
from math import ceil

g = 4

def min_k_for_W_J(W, r, s):
    b = 2 * r
    c = 2 * s
    J = c - 1  # f_0, ..., f_{J-1} не хорошие => f_{2i+2}-f_{2i} >= W+1 для 2i <= 2s-2 = c-2!
    d1 = r * (W + 1)
    d2 = s * (W + 1)
    d3 = (s - r) * (W + 1)
    # 2k <= 2g + 2(g+b)*(4k/d1 + 1) + 2(g+c)*(4k/d2 + 1) + 2(g+c)*(4k/d3 + 1)
    coeff_k = 8 * (g + b) / d1 + 8 * (g + c) / d2 + 8 * (g + c) / d3
    const = 2 * g + 2 * (g + b) + 4 * (g + c)
    if coeff_k >= 2.0:
        return None
    # Exact check with integer ceil((4k+1)/d)
    k_est = max(s + 1, int(const / (2.0 - coeff_k)) + 1)
    # Refine downwards to find exact smallest k_0 such that for all k >= k_0 contradiction holds
    # Actually just use the clean closed-form threshold k > const / (2 - coeff_k)
    k_clean = max(s + 1, int(const / (2.0 - coeff_k)) + 1)
    return J, k_clean, 4 * k_clean + 1, coeff_k, const

print("W  | best_J (for min n1) | r  s  | coeff_k | const |  k1   |   n1")
print("-" * 72)
for W in [25, 26, 27, 28, 29, 30, 32, 35, 40, 48, 60]:
    best_n1 = None
    best_J = None
    for s in range(2, 600):
        for r in range(1, s):
            res = min_k_for_W_J(W, r, s)
            if res is None:
                continue
            J, k1, n1, ck, cst = res
            if best_n1 is None or n1 < best_n1[2]:
                best_n1 = (J, k1, n1, ck, cst, r, s)
            if best_J is None or (J < best_J[0]) or (J == best_J[0] and n1 < best_J[2]):
                best_J = (J, k1, n1, ck, cst, r, s)
    if best_n1:
        J, k1, n1, ck, cst, r, s = best_n1
        print(f"{W:2d} | min n1: J={J:4d}      | {r:2d} {s:3d} | {ck:.5f} | {cst:5d} | {k1:5d} | {n1:7d}")
        J2, k2, n2, ck2, cst2, r2, s2 = best_J
        if J2 != J:
            print(f"   | min  J: J={J2:4d}      | {r2:2d} {s2:3d} | {ck2:.5f} | {cst2:5d} | {k2:5d} | {n2:7d}")

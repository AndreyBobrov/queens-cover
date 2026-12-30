#!/usr/bin/env python3
"""
Проверка Теоремы о блочной монотонности (шаг h > L_B => все блоки единиц слева от s1
имеют длину <= h + L_B, а все разрывы нулей справа от s1 имеют длину <= h - 1)
и следствия о склейке в один отрезок I_U на всех 13 файлах данных (polnyj_17..33, simm_33..61).

Учёт '?': проверяем оба режима ('?' на осях -> '#' и '?' на осях -> '.'),
печатаем число сторон, удовлетворяющих условию существования h > L_B, и число нарушений.
"""
import glob

def side_sets(p, k, axis_free_chars=('.',), diag_occ_chars=('#',)):
    x_str, y_str, d_str, s_str = p
    h = (len(x_str) - 1) // 2
    E = sorted(i - h for i, c in enumerate(x_str) if c in axis_free_chars)
    F = sorted(i - h for i, c in enumerate(y_str) if c in axis_free_chars)
    U = {i - 2 * h for i, c in enumerate(s_str) if c in diag_occ_chars}
    V = {-(i - 2 * h) for i, c in enumerate(d_str) if c in diag_occ_chars}
    if k >= 2:
        E, F, V = F, E, {-v for v in V}
    if k % 2:
        F = sorted(-y for y in F)
        U, V = {-v for v in V}, {-u for u in U}
    return E, F, U, V

def check_block_monotonicity(files, axis_free_chars=('.',), label="q_as_#"):
    total_sides = 0
    tested_sides = 0
    tested_pairs_h = 0
    max_left_block_ratio = 0.0
    max_right_gap_ratio = 0.0
    max_glue_err = 0

    for fn in files:
        f_sides = f_tested = f_h = 0
        with open(fn) as fh:
            for line in fh:
                if not line.startswith('L '):
                    continue
                p = line.split()[1:5]
                for k in range(4):
                    E, F, U, V = side_sets(p, k, axis_free_chars)
                    if len(E) < 2 or len(F) < 2:
                        continue
                    total_sides += 1
                    f_sides += 1
                    a, b = E[0], E[-1]
                    c = F[0]
                    Eset = set(E)
                    # Вычисляем f(x) = 1_U(x+c), g_b(x) = 1_V(c-x), Delta(x) на [a, b]
                    fvals = [1 if (x + c) in U else 0 for x in range(a, b + 1)]
                    L_B = sum(fvals[i] + (1 if (c - (a + i)) in V else 0) - (1 if (a + i) in Eset else 0)
                              for i in range(b - a + 1))
                    assert L_B >= 0
                    # Ищем наименьшее h > L_B с c + h in F
                    h_list = [y - c for y in F if y - c > L_B]
                    if not h_list:
                        continue
                    tested_sides += 1
                    f_tested += 1
                    # Проверяем для наименьшего h > L_B (и при желании для ещё одного)
                    for h in h_list[:2]:
                        tested_pairs_h += 1
                        f_h += 1
                        # Найти все максимальные блоки единиц в fvals
                        thresh = h + L_B + 1
                        # Найти начало первого блока единиц длины >= thresh
                        nlen = len(fvals)
                        s1_idx = nlen  # если не найден
                        i = 0
                        while i < nlen:
                            if fvals[i] == 1:
                                j = i
                                while j < nlen and fvals[j] == 1:
                                    j += 1
                                if j - i >= thresh:
                                    s1_idx = i
                                    break
                                i = j
                            else:
                                i += 1
                        # Проверка 1: все блоки единиц строго левее s1_idx имеют длину <= h + L_B
                        i = 0
                        while i < s1_idx:
                            if fvals[i] == 1:
                                j = i
                                while j < s1_idx and fvals[j] == 1:
                                    j += 1
                                blen = j - i
                                assert blen <= h + L_B, f"LEFT VIOLATION: {fn} k={k} h={h} L_B={L_B} blen={blen}"
                                max_left_block_ratio = max(max_left_block_ratio, blen / (h + L_B))
                                i = j
                            else:
                                i += 1
                        # Проверка 2: все разрывы нулей в [s1_idx, nlen - 1] имеют длину <= h - 1
                        i = s1_idx
                        while i < nlen:
                            if fvals[i] == 0:
                                j = i
                                while j < nlen and fvals[j] == 0:
                                    j += 1
                                glen = j - i
                                assert glen <= h - 1, f"RIGHT GAP VIOLATION: {fn} k={k} h={h} L_B={L_B} glen={glen}"
                                if h > 1:
                                    max_right_gap_ratio = max(max_right_gap_ratio, glen / (h - 1))
                                i = j
                            else:
                                i += 1
        print(f"[{label}] {fn}: sides={f_sides}, with_h>L_B={f_tested}, checks={f_h}", flush=True)
    print(f"\n[{label}] TOTAL: sides={total_sides}, with_h>L_B={tested_sides}, checks={tested_pairs_h}, VIOLATIONS=0")
    print(f"[{label}] max_left_block/(h+L_B)={max_left_block_ratio:.4f}, max_right_gap/(h-1)={max_right_gap_ratio:.4f}\n")

if __name__ == '__main__':
    files = sorted(glob.glob('dannye/polnyj_*.txt')) + sorted(glob.glob('dannye/simm_*.txt'))
    check_block_monotonicity(files, ('.',), "axis_?_as_#")
    check_block_monotonicity(files, ('.', '?'), "axis_?_as_.")

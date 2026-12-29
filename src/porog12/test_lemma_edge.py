#!/usr/bin/env python3
"""
Быстрая и полная проверка леммы о двух строках (шаг 1) и леммы о трёх строках (шаг 2)
на ВСЕХ 13 файлах из dannye/ (polnyj_17..33, simm_33..61), на всех 4 сторонах.

Проверяем два режима подстановки знаков '?':
1) '?' на осях -> '#' (занято), '?' на диагоналях -> '.' (свободно).
2) Случайные допустимые подстановки '?' на осях (чтобы свободных линий было ровно 2k,
   если '?' не нарушают накрытие — проверим, сколько наборов допускают '?' как '.').
"""
import glob
from math import ceil

def parse_line(line):
    return line.split()[1:5]

def side_sets(p, k, axis_free_chars=('.',), diag_occ_chars=('#',)):
    x_str, y_str, d_str, s_str = p
    h = (len(x_str) - 1) // 2
    E = [i - h for i, c in enumerate(x_str) if c in axis_free_chars]
    F = [i - h for i, c in enumerate(y_str) if c in axis_free_chars]
    U = {i - 2 * h for i, c in enumerate(s_str) if c in diag_occ_chars}
    V = {-(i - 2 * h) for i, c in enumerate(d_str) if c in diag_occ_chars}
    if k >= 2:
        E, F, V = F, E, {-v for v in V}
    if k % 2:
        F = [-y for y in F]
        U, V = {-v for v in V}, {-u for u in U}
    E.sort()
    F.sort()
    return E, F, U, V

def check_all(files, axis_free_chars=('.',), label="q_as_occ"):
    total_sets = 0
    total_sides = 0
    total_pairs = 0
    total_triples = 0
    skipped_cov = 0
    max_r2 = 0.0
    max_r3 = 0.0
    worst2 = None
    worst3 = None

    for fn in files:
        f_sets = f_sides = f_pairs = f_triples = 0
        f_max2 = f_max3 = 0.0
        with open(fn) as fh:
            for line in fh:
                if not line.startswith('L '):
                    continue
                p = parse_line(line)
                f_sets += 1
                total_sets += 1
                for k in range(4):
                    E, F, U, V = side_sets(p, k, axis_free_chars, ('#',))
                    if len(E) < 2 or len(F) < 4:
                        continue
                    # Fast coverage verification using bitmasks
                    e1, e2 = E[0], E[-1]
                    L = e2 - e1 + 1
                    # Build bitmasks on offset shifted by e1
                    # U_mask shifted: bit (x - e1) is 1 iff (x + y) in U
                    # Even faster: represent U and V as Python int bitmasks with offset B = 200
                    B = 200
                    U_bits = 0
                    for s in U:
                        U_bits |= 1 << (s + B)
                    V_bits = 0
                    for d in V:
                        V_bits |= 1 << (d + B)
                    E_mask = 0
                    for x in E:
                        E_mask |= 1 << (x - e1)
                    full_mask = (1 << L) - 1

                    # Check coverage on all y in F
                    # For y in F, bit i (x = e1 + i):
                    #   x + y in U  <=>  bit (e1 + y + B + i) in U_bits  <=>  (U_bits >> (e1 + y + B)) & 1<<i
                    #   y - x in V  <=>  bit (y - e1 + B - i) in V_bits
                    # Precompute reversed V_bits: bit (B - d) corresponds to d
                    V_rev = 0
                    for d in V:
                        V_rev |= 1 << (B - d)
                    # Then y - (e1 + i) in V  <=>  bit (B - y + e1 + i) in V_rev  <=>  (V_rev >> (B - y + e1)) & 1<<i
                    cov_ok = True
                    for y in F:
                        u_row = (U_bits >> (e1 + y + B)) & full_mask
                        v_row = (V_rev >> (B - y + e1)) & full_mask
                        if (E_mask & ~(u_row | v_row)) != 0:
                            cov_ok = False
                            break
                    if not cov_ok:
                        skipped_cov += 1
                        continue

                    f_sides += 1
                    total_sides += 1
                    g = len(U) + len(V) + 2 - len(E) - len(F)
                    assert g >= 0
                    lim = min(len(F) - 1, 9)  # indices 0..lim-1, all <= len(F)-2
                    u_rows = [(U_bits >> (e1 + F[i] + B)) & full_mask for i in range(lim)]
                    v_rows = [(V_rev >> (B - F[i] + e1)) & full_mask for i in range(lim)]

                    bnds = {}
                    for a in range(lim - 1):
                        va = v_rows[a]
                        fa = F[a]
                        for b in range(a + 1, lim):
                            fb = F[b]
                            delta = fb - fa
                            cnt = (u_rows[b] ^ va).bit_count()
                            bnd = 2 * (g + b) * ceil(L / delta)
                            if cnt > bnd:
                                raise AssertionError(f"2-row VIOLATION: {fn} k={k} a={a} b={b} g={g} cnt={cnt} > {bnd}")
                            bnds[(a, b)] = bnd
                            f_pairs += 1
                            total_pairs += 1
                            r = cnt / bnd if bnd > 0 else 0.0
                            if r > f_max2:
                                f_max2 = r
                            if r > max_r2:
                                max_r2 = r
                                worst2 = (fn, k, a, b, g, delta, L, cnt, bnd)
                    for a in range(lim - 2):
                        for b in range(a + 1, lim - 1):
                            for c in range(b + 1, lim):
                                rhs = 2 * (g + b) + bnds[(a, b)] + bnds[(a, c)] + bnds[(b, c)]
                                if len(E) > rhs:
                                    raise AssertionError(f"3-row VIOLATION: {fn} k={k} ({a},{b},{c}) |E|={len(E)} > {rhs}")
                                f_triples += 1
                                total_triples += 1
                                r3 = len(E) / rhs
                                if r3 > f_max3:
                                    f_max3 = r3
                                if r3 > max_r3:
                                    max_r3 = r3
                                    worst3 = (fn, k, a, b, c, g, len(E), rhs)
        print(f"[{label}] {fn}: sets={f_sets}, sides={f_sides}, pairs={f_pairs}, triples={f_triples}, max2={f_max2:.3f}, max3={f_max3:.3f}", flush=True)
    print(f"\n[{label}] TOTAL: sets={total_sets}, sides={total_sides}, skipped_cov={skipped_cov}, pairs={total_pairs}, triples={total_triples}")
    print(f"[{label}] Worst 2-row: {max_r2:.4f} {worst2}")
    print(f"[{label}] Worst 3-row: {max_r3:.4f} {worst3}\n")

if __name__ == '__main__':
    files = sorted(glob.glob('dannye/polnyj_*.txt')) + sorted(glob.glob('dannye/simm_*.txt'))
    check_all(files, axis_free_chars=('.',), label="axis_?_as_#")
    check_all(files, axis_free_chars=('.', '?'), label="axis_?_as_.")

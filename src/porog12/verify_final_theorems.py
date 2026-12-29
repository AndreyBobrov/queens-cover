#!/usr/bin/env python3
"""
Мастер-скрипт точной верификации всех констант и неравенств для Отчёта 11:
- Лемма 4.3 (точные 2x2 собственные значения с учётом всех поправок 1/N0 и tau_s),
- Теорема B (Шаг Б: явная общая формула N1(J, W) и точный порог для J=5, W=9),
- Теорема C (Шаг В: безусловный порог N1 через Теорему A' + Лемму 4 + Коллапс по КТО +
  Блочную монотонность + Лемму о постоянном разрыве + Лемму 4.3 + уточнённую Лемму 3.2).

Улучшения в этой версии:
1) На дополнении к E_size используется точная оценка Phi(i,j) <= 5 (а не 10):
   Var(hat S_K) + (s_K - u)^2 = E[(hat S_K - u)^2] <= (1 + |u|)^2,
   |u| + |v| = 2*max(|e_I|, |f_J|) <= 1 => max((1+|u|)^2 + (1+|v|)^2) = 2^2 + 1^2 = 5!
2) Верхние хвосты tilde_a_i > 1 + tau_s и tilde_b_j > 1 + tau_s невозможны при (4M+3)/n <= tau_s,
   поэтому P(not E_size) <= (56*M + 70) / (tau_s * n) (а не (64*M + 76)/(tau_s * n))!
"""
from math import ceil, floor, lcm, sqrt

def max_eig_2x2(a, b, c):
    tr = a + c
    diff = a - c
    return 0.5 * (tr + sqrt(diff * diff + 4.0 * b * b))

def verify_lemma43_strict(tau_s=1.0e-3, eta_max=0.135, N0_min=1e6):
    a_min = 0.5 * (1.0 - tau_s)
    a_max = 0.5 * (1.0 + tau_s)
    D = 1.0 + 1.0 / N0_min
    hat_R_sc = 0.5 * a_max + 0.5 / N0_min
    gamma_sc = tau_s + 1.0 / N0_min

    # Часть 1: совместная оценка на E_size
    L = 1.0 + 0.25 / N0_min
    l0 = a_min
    def F_func(t):
        if t <= 0.5 * l0:
            return (2.0 * L**3 - 2.0 * (L - 0.5 * l0)**3) / (3.0 * l0) + (2.0 * L / l0) * t * t
        return (l0 * l0) / 12.0 + (L - 0.5 * l0 + t) ** 2
    U_max = 0.5 * (1.0 + tau_s) + 0.5 / N0_min
    phi_max = F_func(U_max) + F_func(0.0)
    tail_coeff = (phi_max - (a_min * a_min) / 6.0) / eta_max

    # Внутриклассовая дисперсия
    s0_max = 0.75 + 0.25 * tau_s + 0.25 / N0_min
    C_var = ((1.0 + s0_max) ** 2) / (1.0 - tau_s)
    C_uv = (1.0 + s0_max + 0.25 * (1.0 + tau_s)) / (1.0 - tau_s)

    # Часть 2: раздельные квантили
    R_max = sqrt((1.0 + tau_s) * eta_max / 3.5)
    assert 3.5 * sqrt(2.0) * R_max + 2.0 * gamma_sc < 2.0 * a_min, "Quantile condition failed"

    # Часть 3, Случай А
    c_r2 = 0.5 * (D - a_min) + hat_R_sc
    eps_lin = (D - 1.0) + 0.25 * tau_s
    k_Delta = 2.0 * c_r2 + sqrt(1.25) * R_max
    k_S = 0.75 * k_Delta
    A_2 = k_Delta * gamma_sc / a_min

    a11, a12 = 0.5 + k_S, 0.25 + k_S
    b11, b12 = -0.25, 1.0
    lam_A1 = max_eig_2x2(a11*a11 + b11*b11, a11*a12 + b11*b12, a12*a12 + b12*b12)
    a21, a22 = 1.0 + k_S, -0.25 + k_S
    b21, b22 = 0.25, 0.5
    lam_A2 = max_eig_2x2(a21*a21 + b21*b21, a21*a22 + b21*b22, a22*a22 + b22*b22)
    lam_A = max(lam_A1, lam_A2)

    M_A = (sqrt(lam_A) + sqrt(2.0) * (0.25 * R_max + eps_lin * sqrt(2.0))) / a_min
    rho_R = sqrt((1.0 + tau_s) / 3.5)
    uv_coeff = C_uv * sqrt(eta_max)
    C_mean_A0 = 2.0 * (M_A * rho_R)**2 + 2.0 * sqrt(2.0) * M_A * rho_R * uv_coeff + uv_coeff**2
    alpha_sq = 0.01
    C_mean_A = (1.0 + alpha_sq) * C_mean_A0
    err_A2 = (1.0 + 1.0 / alpha_sq) * 2.0 * (A_2 ** 2)
    C_tot_A = C_mean_A + C_var

    # Часть 3, Случай Б
    c0_bad = c_r2 - 0.5 * a_min
    c1_bad = 0.25 + D / a_min
    c2_bad = 0.25 / a_min
    s_lo_all = (0.5 * a_min - gamma_sc) / 1.25
    s_hi_all = sqrt(2.0) * R_max
    assert s_lo_all < 0.24 < s_hi_all
    C_tot_B = 0.0
    lam_Bs = []
    for s_lo, s_hi in [(s_lo_all, 0.24), (0.24, s_hi_all)]:
        for sign_t in (+1, -1):
            px = c0_bad / s_lo + 0.5 * (c1_bad + c2_bad * R_max)
            qx = sign_t * 0.5 * (c1_bad - c2_bad * R_max)
            c_t = 0.125 if sign_t > 0 else 0.625
            kD = D + 0.5 * s_hi
            const_Y = kD * (gamma_sc - 0.5 * a_min)
            assert const_Y < 0
            py = (0.375 + 0.25 * s_hi + eps_lin + 1.25 * kD + const_Y / s_hi) / a_min
            qy = (-sign_t * c_t) / a_min
            lam_B = max_eig_2x2(px*px + py*py, px*qx + py*qy, qx*qx + qy*qy)
            lam_Bs.append((s_lo, s_hi, sign_t, lam_B))
            M_B = sqrt(2.0 * lam_B)
            C_B_branch = 2.0 * (M_B * rho_R)**2 + 2.0 * sqrt(2.0) * M_B * rho_R * uv_coeff + uv_coeff**2 + C_var
            C_tot_B = max(C_tot_B, C_B_branch)

    C_final = max(tail_coeff, C_tot_A, C_tot_B)
    return {
        "C_43": C_final, "err_A2": err_A2, "phi_max": phi_max,
        "tail": tail_coeff, "A": C_tot_A, "B": C_tot_B,
        "lam_A1": lam_A1, "lam_A2": lam_A2, "lam_Bs": lam_Bs, "A_2": A_2,
    }

def prime_powers(n):
    res = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            pe = 1
            while x % d == 0:
                x //= d
                pe *= d
            res.append((d, pe))
        d += 1
    if x > 1:
        res.append((x, x))
    return res

def max_m_W(W):
    mx = 0
    for h in range(2, W + 1):
        for p in range(1, h):
            m = lcm(p, h - p, h)
            if m > mx:
                mx = m
    return mx

def check_threshold(n, M, X_sum, short_total_1fam, Delta_F=0, tau_s=1.0e-3, eta_max=0.135, H_mult=68, H_add=29):
    N0 = n / (2.0 * M)
    assert n >= 2e5, f"n={n} < 2e5"
    assert M <= 0.002 * n, f"M > 0.002 n"
    assert n > 4.31 * M * (M + 1), f"n <= 4.31 M(M+1)"
    assert (4.0 * M + 3.0) / n <= tau_s, f"upper tail of a,b not zero"
    assert N0 >= 1e6, f"N0={N0} < 1e6"

    L43 = verify_lemma43_strict(tau_s=tau_s, eta_max=eta_max, N0_min=N0)
    C_43, err_A2, phi_max = L43["C_43"], L43["err_A2"], L43["phi_max"]

    ratio_gap = max(66.0 / H_mult, 28.0 / (H_add + 1.0))
    delta_gap = (1.0 - tau_s) - ratio_gap
    assert delta_gap > 0.01
    G0 = (delta_gap * N0 - 20.0 - Delta_F) / 44.0
    assert G0 >= 100 and 8 * G0 + 6 <= (1.0 - tau_s) * N0 - Delta_F

    b_err = (X_sum + 9) // 2
    Eg = 2.0 + (2.0 + Delta_F) / M
    h_coeff_g = H_mult + 6.0
    h_const = H_add + 2.0
    E_tot = (12.0 * Eg + 8.0) + 2.0 * b_err * (h_coeff_g * Eg + h_const) + 2.0 * (short_total_1fam / M)

    # P(not E_size): tilde_a_i <= 1 + (4M+3)/n <= 1 + tau_s => P(tilde_a_I < 1-tau_s) <= (4M+4)/(tau_s*n).
    # Same for b_J: (4M+4)/(tau_s*n). For s_K, d_L: each <= (24M+31)/(tau_s*n).
    # Total P(not E_size) <= (56*M + 70) / (tau_s * n). On complement Phi <= 5!
    err_not_size = 5.0 * (56.0 * M + 70.0) / (tau_s * n)
    err_big_g = phi_max * Eg / G0
    err_eta = C_43 * (E_tot / N0) + err_A2
    err_32 = (246.0 * M + 392.0) / n
    err_axes = 2.0 / n
    total_err = err_not_size + err_big_g + err_eta + err_32 + err_axes
    margin = (1.0 / 24.0) - total_err
    return {
        "ok": margin > 0, "margin": margin, "total_err": total_err,
        "N0": N0, "G0": G0, "b_err": b_err, "E_tot": E_tot,
        "err_not_size": err_not_size, "err_big_g": err_big_g,
        "err_eta": err_eta, "err_32": err_32, "err_axes": err_axes,
        "L43": L43,
    }

# ==============================================================================
# 1. ШАГ Б: J=5, W=9 (M <= 2520)
# ==============================================================================
print("=== 1. ШАГ Б: J=5, W=9 (M <= 2520, Delta_F <= 8, X_B+X_T <= 168, short_total <= 91800) ===")
M_B = 2520
X_sum_B = 168
Delta_F_B = 8
short_B = 170 * 540
for tau_s in [8e-4, 1.0e-3, 1.2e-3]:
    lo, hi = 50_000_000_000, 200_000_000_000
    while hi - lo > 100_000_000:
        mid = (lo + hi) // 2
        if check_threshold(mid, M_B, X_sum_B, short_B, Delta_F=Delta_F_B, tau_s=tau_s)["ok"]:
            hi = mid
        else:
            lo = mid
    r = check_threshold(hi, M_B, X_sum_B, short_B, Delta_F=Delta_F_B, tau_s=tau_s)
    print(f"  tau_s={tau_s:.1e}: min N1 ~ {hi:,} ({hi:.3e}) | err={r['total_err']:.6f} (not_size={r['err_not_size']:.5f}, eta+A2={r['err_eta']:.5f}, C43={r['L43']['C_43']:.3f})")

n_B_final = 94_000_000_000  # 9.4e10!
rB = check_threshold(n_B_final, M_B, X_sum_B, short_B, Delta_F=Delta_F_B, tau_s=1.0e-3)
rB2 = check_threshold(n_B_final, 2, X_sum_B, short_B, Delta_F=Delta_F_B, tau_s=1.0e-3)
print(f"\n  ФИНАЛ ШАГ Б (J=5, W=9): n = {n_B_final:,} (9.4e10) при tau_s=1e-3:")
print(f"    M=2520: ok={rB['ok']}, err={rB['total_err']:.6f} < 0.041667 (запас {rB['margin']:.6f})")
print(f"      N0={rB['N0']:.3e}, G0={rB['G0']:.1f}, b_err={rB['b_err']}, E_tot={rB['E_tot']:.1f}")
print(f"      not_size={rB['err_not_size']:.6f}, big_g={rB['err_big_g']:.6f}, eta+A2={rB['err_eta']:.6f} (A2={rB['L43']['err_A2']:.6f}), L32={rB['err_32']:.6f}")
print(f"    M=2:    ok={rB2['ok']}, err={rB2['total_err']:.6f}")

# ==============================================================================
# 2. ОБЩАЯ ФОРМУЛА N1(J, W) ДЛЯ ПРОИЗВОЛЬНЫХ (J, W)
# ==============================================================================
print("\n=== 2. ПРОВЕРКА ЗАМКНУТОЙ ФОРМУЛЫ N1(J, W) ===")
def N1_closed_formula(J, W):
    all_m = set()
    for h in range(2, W + 1):
        for p in range(1, h):
            all_m.add(lcm(p, h - p, h))
    m_max = max(all_m)
    M_max = max(lcm(2, m1, m2) for m1 in all_m for m2 in all_m)
    b_err = 12 * J + 28
    short_tot = (72 * J + 150) * m_max
    # Delta_F = 2J - 2 => 2*M*Eg <= 4*M + 4*J
    twoM_Etot = (64 * M_max + 48 * J) + 4 * b_err * (179 * M_max + 148 * J) + 4 * short_tot
    num = 19.02 * twoM_Etot + 296000 * M_max + 15000 * J + 351000
    n_val = max(10_000_000_000, 2_000_000 * M_max, int(ceil(4.32 * M_max * (M_max + 1))), int(ceil(24.8 * num)))
    return n_val, M_max, m_max

for (J, W) in [(1, 2), (2, 3), (5, 6), (5, 9), (10, 12), (50, 15)]:
    nf, Mm, mm = N1_closed_formula(J, W)
    X_s = 24 * J + 48
    st = (72 * J + 150) * mm
    chk = check_threshold(nf, Mm, X_s, st, Delta_F=2 * J - 2, tau_s=1.0e-3)
    chk2 = check_threshold(nf, 2, X_s, st, Delta_F=2 * J - 2, tau_s=1.0e-3)
    assert chk["ok"] and chk2["ok"]
    print(f"  (J={J:2d}, W={W:2d}): m_max={mm:4d}, M_max={Mm:7d} => N1_closed = {nf:16,} ({nf:.3e}), err(M_max)={chk['total_err']:.6f}, err(2)={chk2['total_err']:.6f}")

# ==============================================================================
# 3. ШАГ В: БЕЗУСЛОВНЫЙ ПОРОГ N1 (с точным Delta_F = 2*j_max)
# ==============================================================================
print("\n=== 3. ШАГ В (БЕЗУСЛОВНЫЙ ПОРОГ) ===")
best_C = None
for t in [3, 4, 5, 6, 7]:
    for K in range(18, 90, 2):
        num = (4 + K) + (4 + t * K) / t + (4 + t * K) / (t - 1)
        H = int(4.02 * num) + 1
        ck = (8.0 / H) * num
        if ck >= 1.998:
            continue
        const_p = 8 + 2 * (4 + K) + 4 * (4 + t * K)
        k1_packed = max(t * K + 2, int(const_p / (2.0 - ck)) + 1)
        n1_packed = 4 * k1_packed + 1
        if n1_packed > 1e8:
            continue
        Qs = [Q for Q in range(1, 5000) if K + 1 <= (2 ** len(prime_powers(Q))) * ceil((H + 1) / Q)]
        mxQ = max(Qs)
        if mxQ > 250:
            continue
        mxM = max(lcm(2, q1, q2) for q1 in Qs for q2 in Qs)
        W_loc = (2 * H) // (K - 1)
        m_loc = max_m_W(W_loc)
        j_max = t * K - 2
        Delta_F_C = 2 * j_max
        X_sum = 48 + 24 * j_max + 24
        L_crit = max(3 * m_loc, 2 * H + m_loc)
        R_sum = 2 * X_sum + 2 * (4 + 2 * j_max) + 2
        short_tot = R_sum * L_crit + 2 * W_loc
        for tau_s in [4e-4, 6e-4, 8e-4, 1.0e-3]:
            lo, hi = 100_000_000_000, 10_000_000_000_000
            if not check_threshold(hi, mxM, X_sum, short_tot, Delta_F=Delta_F_C, tau_s=tau_s)["ok"]:
                continue
            while hi - lo > 1_000_000_000:
                mid = (lo + hi) // 2
                if check_threshold(mid, mxM, X_sum, short_tot, Delta_F=Delta_F_C, tau_s=tau_s)["ok"]:
                    hi = mid
                else:
                    lo = mid
            if best_C is None or hi < best_C[0]:
                best_C = (hi, t, K, H, n1_packed, W_loc, m_loc, mxQ, mxM, j_max, X_sum, R_sum, L_crit, short_tot, tau_s, Qs)

hi, t, K, H, n1p, W_loc, m_loc, mxQ, mxM, j_max, X_sum, R_sum, L_crit, short_tot, tau_s, Qs = best_C
n_C_final = int(ceil(hi / 1e11) * 1e11)
rC = check_threshold(n_C_final, mxM, X_sum, short_tot, Delta_F=2 * j_max, tau_s=tau_s)
rC2 = check_threshold(n_C_final, 2, X_sum, short_tot, Delta_F=2 * j_max, tau_s=tau_s)
print(f"  ЛУЧШИЙ безусловный вариант:")
print(f"    t={t}, K={K}, H={H} (порог Packed Edge n1_p={n1p:,})")
print(f"    W_loc={W_loc}, m_loc={m_loc}, maxQ={mxQ} (всего {len(Qs)} допустимых Q), M_max={mxM}, tau_s={tau_s}")
print(f"    j_max={j_max}, Delta_F={2*j_max}, X_B+X_T<={X_sum}, b_err={rC['b_err']}, R_sum={R_sum}, L_crit={L_crit}, short_tot={short_tot:,}")
print(f"    Минимальное n ~ {hi:,} ({hi:.3e})")
print(f"  ФИНАЛ ШАГ В (безусловно): n = {n_C_final:,} ({n_C_final:.2e}):")
print(f"    M={mxM}: ok={rC['ok']}, err={rC['total_err']:.6f} < 0.041667 (запас {rC['margin']:.6f})")
print(f"      N0={rC['N0']:.3e}, G0={rC['G0']:.1f}, E_tot={rC['E_tot']:.1f}")
print(f"      not_size={rC['err_not_size']:.6f}, big_g={rC['err_big_g']:.6f}, eta+A2={rC['err_eta']:.6f} (A2={rC['L43']['err_A2']:.6f}), L32={rC['err_32']:.6f}")
print(f"    M=2:    ok={rC2['ok']}, err={rC2['total_err']:.6f}")

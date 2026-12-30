"""Проверка разбора случаев из porog960.md. Читает дерево, построенное derevo.cpp, и заново: (1) проверяет, что отрезки и ступени покрывают все
возможности без пропусков; (2) считает оценку каждого случая прямым перебором целых расстояний, со своим кодом для всех постоянных.
Разбор структуры дерева взят из программы Gemini (src/porog2m/verify_porog_2m_indep.py), оценки написаны заново. Нужен numpy."""
import math
import numpy as np
import sys

def exact_dp_no_3ap(M, D_ap, H_ap):
    if M < 0:
        return 0
    if D_ap <= 0 or D_ap > M:
        return M + 1
    lim2 = min(M, 2 * H_ap)
    total = 1  # counts 0
    for u in range(1, M + 1, 2):
        dp0, dp1 = 0, -10**9
        prev_x = -1
        x = u
        while x <= M:
            forb = (prev_x >= 0 and prev_x >= D_ap and x <= lim2)
            ndp0 = max(dp0, dp1)
            ndp1 = (dp0 if forb else max(dp0, dp1)) + 1
            dp0, dp1 = ndp0, ndp1
            prev_x = x
            x *= 2
        total += max(dp0, dp1)
    return total

_rc_cache = {}
def max_R_count(M, D_ap, H_ap, D_add, H_add):
    if M < 0:
        return 0
    key = (M, D_ap, H_ap, D_add, H_add)
    if key in _rc_cache:
        return _rc_cache[key]
    b1 = exact_dp_no_3ap(M, D_ap, H_ap)
    if D_add > 0 and M >= D_add:
        M2 = min(M, H_add)
        sf = exact_dp_no_3ap(D_add - 1, D_ap, H_ap) + (M2 + 1) // 2 + max(0, M - M2)
        if sf < b1:
            b1 = sf
    _rc_cache[key] = b1
    return b1

_mrj_cache = {}
def min_rj(j, D_ap, H_ap, D_add, H_add):
    if D_ap <= 0 and D_add <= 0:
        return j
    key = (j, D_ap, H_ap, D_add, H_add)
    if key in _mrj_cache:
        return _mrj_cache[key]
    m = j
    while max_R_count(m, D_ap, H_ap, D_add, H_add) < j + 1:
        m += 1
    _mrj_cache[key] = m
    return m

RM = 260
CU = {1: [float(n) for n in range(RM)]}
for _j in (2, 3, 4): CU[_j] = [min([CU[_j - 1][n]] + [CU[_j - 1][m] + (n - m) / m for m in range(1, n)]) for n in range(RM)]

def main(fn, k_new=None):
    with open(fn, "r") as f:
        tokens = f.read().split()
    pos = 0
    def nxt():
        nonlocal pos
        t = tokens[pos]
        pos += 1
        return t

    assert nxt() == "CERT_V1"
    k0 = float(nxt())
    if k_new: k0 = float(k_new)
    n0 = 4.0 * k0 + 1.0
    C2_d, C2_p, C2_0 = float(nxt()), float(nxt()), float(nxt())
    C1_d, C1_p, C1_0 = float(nxt()), float(nxt()), float(nxt())

    # Verify constants against our 50-digit proven values (for k >= 250,000)
    ds = math.isqrt(int(k0) - 2)
    assert ds * ds < int(k0) - 1 and (ds + 1) * (ds + 1) >= int(k0) - 1
    lim = 0.002 * n0

    def II(q, d): return 2.0 * (4 + q) * (2.0 * k0 / d + 1.0)
    # ---- оценки, всё для каждого целого расстояния отдельно. Свой код, не из генератора ----
    M_ = int(lim); dd = np.arange(1, M_ + 1, dtype=float); N0 = 2 * k0 / dd; inv = N0 + 1.0
    LAM = np.arange(6.0, 13.01, 0.25)[:, None]; BET = np.arange(0.12, 0.4801, 0.01)[None, :]
    def pary(d):
        """все допустимые пары числа пустых классов (e_A, e_B) по лемме 16'"""
        N = 2 * k0 / d; e1 = math.floor((d * d + d) / (k0 - 1 + d)); r = []
        a1 = lambda e: 2 + (e * N / d + 2 / d) / (1 - e / d)
        for a in range(e1 + 1):
            for b in range(e1 + 1):
                a2 = 2 + 4 / d + (a + b) * (N + max(a1(a), a1(b))) / d
                if (a + b) * (2 * k0 - 2 + 2 * d) - 2 * min(a, b) * (max(a, b) * (N + 1) + d * a2 + 1) <= 2 * d * d + 2 * d: r.append((a1(b), a1(a), a2))
        return r
    PR = [pary(d) for d in range(1, M_ + 1)]
    mA = np.array([max(max(x[0], x[1]) for x in r) for r in PR]); m2 = np.array([max(x[2] for x in r) for r in PR]); nA = dd * mA; iD = dd * m2
    PT = {}
    def perel(p, C):
        """перелив (C=False) или перелив вместе с D-частью леммы H (C=True): три ветви леммы 17', лучшие lambda, beta"""
        if (p, C) not in PT:
            t = np.zeros(M_)
            for z in range(M_):
                d = dd[z]; N = N0[z]; w = 0.0; done = []
                for (aA, aB, a2) in sorted(PR[z], key=lambda x: -(x[0] + x[1] + x[2])):
                    if any(aA <= u[0] and aB <= u[1] and a2 <= u[2] for u in done): continue
                    done.append((aA, aB, a2)); A = d * aA; B = d * aB + p; D = d * a2 + 1; ka = LAM / (LAM - 1); q = BET * d
                    v1 = LAM * B * (0.5 + (aA + 1.5) / (N - 1)) + (1.5 * D if C else 0)
                    v2 = 4.5 * q + (1.5 + ka) * D + ka * (A + 1.5 * B)
                    v3 = lambda q: (2.5 + 0.5 * aA) * q + 2 * ka * (d * d + d) / q + (1.5 if C else 0.5) * D + 0.5 * ka * B + ka * p
                    w = max(w, float(np.maximum(np.maximum(v1, v2), np.maximum(v3(q), v3(d))).min()))
                t[z] = w
            PT[p, C] = t
        return PT[p, C]
    DP = {}
    def dpsi(d, p):
        """наибольшее d' * Psi(d', p) по всем d' <= d: в лемме G расстояние известно только с точностью до отрезка"""
        if p not in DP: DP[p] = np.maximum.accumulate(dd * perel(p, False))
        return float(DP[p][int(math.ceil(d)) - 1])
    def dopH(R, p):
        Cx = nA; W = iD + 1 + 1.5 * (nA + p)
        def f(n): return 0 * dd if n == 0 else np.minimum.reduce([CU[j][n] * Cx + j * W for j in (1, 2, 3, 4)])
        if (R, p) not in DH: DH[R, p] = np.maximum.reduce([f(a) + f(R - a) for a in range(R // 2 + 1)]) + 3.5 * R
        return DH[R, p]
    DH = {}
    I_ = {}; Z_ = {}
    def massiv(R, p):
        if (R, p) not in I_: I_[R, p] = np.minimum(R * inv + 2 * perel(p, False) + dd, R * k0 / dd + 2 * perel(p, True) + dd + dopH(R, p))
        return I_[R, p]
    def max_Z(R, p, q, d_lo, d_hi):
        lo = math.floor(d_lo); hi = 10**9 if d_hi < 0 else math.ceil(d_hi); assert lo >= 1 and 0 <= p < q < 2 * int(k0) - 1 and hi >= lo
        key = (R, p, q, lo, hi)
        if key not in Z_:
            v = 0.0
            if hi > M_: v = 2.0 * (4 + q) * (2.0 * k0 / max(lo, M_ + 1) + 1.0)
            if lo <= M_: sl = slice(lo - 1, min(hi, M_)); v = max(v, float(np.minimum(massiv(R, p)[sl], 2.0 * (4 + q) * inv[sl]).max()))
            Z_[key] = v
        return Z_[key]

    _c3 = {}; _ca = {}
    def exact_cost_3ap(Rp, p, D_ap, H_ap):
        key = (Rp, p, D_ap, H_ap)
        if key not in _c3:
            assert 1 <= D_ap <= H_ap and 2 * H_ap <= lim and p + 2 * H_ap + 1 < 2 * int(k0) - 1
            d = np.arange(D_ap, H_ap + 1); i = d - 1; j = 2 * d - 1; X = dopH(Rp, p); psm = perel(p, False); psc = perel(p, True); c = 0.0
            st = Rp * inv[i] + 2 * (psm[i] + c) + 2 * (psm[j] + c) + 2 * d; nv = 1.5 * Rp * k0 / d + 2 * (psc[i] + c) + 2 * (psc[j] + c) + 2 * d + X[i] + X[j] + 5 * Rp
            _c3[key] = float(np.minimum(st, nv).max())
        return _c3[key]
    def exact_cost_add(Rp, p, D_add, H_add):
        key = (Rp, p, D_add, H_add)
        if key not in _ca:
            assert 1 <= D_add and 2 * D_add <= H_add <= lim and p + H_add + 1 < 2 * int(k0) - 1
            r = 0.0; X = dopH(Rp, p); psm = perel(p, False); psc = perel(p, True); c = 0.0
            for a in range(D_add, H_add // 2 + 1):
                b = np.arange(a, H_add - a + 1); t = a + b
                st = Rp * (2 * k0 / a + 4 * k0 / b + 2 * k0 / t + 4) + 2 * (psm[a - 1] + psm[b - 1] + psm[t - 1] + 3 * c) + 2 * t
                nv = Rp * (k0 / a + k0 / b + k0 / t) + 2 * (psc[a - 1] + psc[b - 1] + psc[t - 1] + 3 * c) + 2 * t + X[a - 1] + X[b - 1] + X[t - 1] + 9 * Rp
                r = max(r, float(np.minimum(st, nv).max()))
            _ca[key] = r
        return _ca[key]

    hud = []; last = [None]
    leaf_count = 0
    shell_count = 0
    max_c_used = 0

    def verify_shells(L, b, exp_lo, exp_hi, D_prev, dap0, hap0, dadd0, hadd0):
        nonlocal leaf_count, shell_count, max_c_used
        assert nxt() == "SHELLS"
        ns = int(nxt())
        assert ns >= 1
        Rb = 8 + 2 * b
        cur_cov = exp_lo - 1
        worst = 0.0
        for idx in range(ns):
            assert nxt() == "SH"
            rb_lo = int(nxt())
            rb_hi = int(nxt())
            kind = nxt()
            shell_count += 1
            # Exhaustiveness: zero gaps!
            assert rb_lo <= cur_cov + 1, f"Gap in rb shells: prev covered up to {cur_cov}, next starts at {rb_lo}"
            if rb_hi >= 0:
                assert rb_hi >= rb_lo
                cur_cov = max(cur_cov, rb_hi)
            else:
                assert idx == ns - 1, "Open shell must be last!"
                cur_cov = 10**18
            z0b = max_Z(L, 0, b, float(rb_lo), float(rb_hi))
            if kind == "TRIPLE_0jb":
                j_use = int(nxt())
                assert 1 <= j_use < b
                assert rb_lo > D_prev - 1
                rj_lo = min(D_prev - 1, min_rj(j_use, dap0, hap0, dadd0, hadd0))
                Rj = 8 + 2 * j_use
                v = L + max_Z(L, 0, j_use, float(rj_lo), float(D_prev - 1)) + z0b \
                      + max_Z(Rj, j_use, b, float(rb_lo - (D_prev - 1)), -1.0 if rb_hi < 0 else float(rb_hi - rj_lo))
                if v>=worst: last[0]=("0jb",rb_lo,rb_hi,j_use)
                worst = max(worst, v)
                leaf_count += 1
            elif kind == "PLAIN":
                dap_b, hap_b, dadd_b, hadd_b, D3 = int(nxt()), int(nxt()), int(nxt()), int(nxt()), int(nxt())
                c_add_b = 0.0
                if dap_b > 0: c_add_b = max(c_add_b, exact_cost_3ap(Rb, b, dap_b, hap_b))
                if dadd_b > 0: c_add_b = max(c_add_b, exact_cost_add(Rb, b, dadd_b, hadd_b))
                cb = b + max_R_count(D3 - 1, dap_b, hap_b, dadd_b, hadd_b)
                if rb_hi >= 0 and (dap0 > 0 or dadd0 > 0):
                    cb = min(cb, max_R_count(rb_hi + D3 - 1, dap0, hap0, dadd0, hadd0))
                max_c_used = max(max_c_used, cb)
                v = max(c_add_b, L + z0b + max_Z(L, 0, cb, float(rb_lo + D3), -1.0) + max_Z(Rb, b, cb, float(D3), -1.0))
                if v>=worst: last[0]=("PLAIN",rb_lo,rb_hi,D3,"фильтр",dap_b,dadd_b,round(c_add_b/k0,3),"z0b",round(z0b/k0,3))
                worst = max(worst, v)
                leaf_count += 1
            elif kind == "BASEB_GAP":
                dap_b, hap_b, dadd_b, hadd_b = int(nxt()), int(nxt()), int(nxt()), int(nxt())
                tail_ex = int(nxt())
                nbc = int(nxt())
                b_casc = []
                for _ in range(nbc):
                    b_casc.append((int(nxt()), int(nxt())))
                ndb = int(nxt())
                c_add_b = 0.0
                if dap_b > 0: c_add_b = max(c_add_b, exact_cost_3ap(Rb, b, dap_b, hap_b))
                if dadd_b > 0: c_add_b = max(c_add_b, exact_cost_add(Rb, b, dadd_b, hadd_b))
                # Check b_casc monotonicity & bounds
                ex_to_H = {}
                for ci_b, (ex, Hx) in enumerate(b_casc):
                    assert ex >= 1 and Hx <= lim
                    ex_to_H[ex] = Hx
                    if ci_b > 0:
                        assert ex > b_casc[ci_b - 1][0] and Hx > b_casc[ci_b - 1][1]
                assert tail_ex in ex_to_H
                # Tail of base-b cascade
                tb_t = 17 + 4 * b + tail_ex
                H_t = ex_to_H[tail_ex]
                max_c_used = max(max_c_used, b + tb_t)
                v_tail = L + z0b + max_Z(L, 0, b + tb_t, float(rb_lo + H_t), -1.0) + max_Z(Rb, b, b + tb_t, float(H_t), -1.0)
                if max(v_tail, c_add_b) >= worst: last[0] = ("хвост базы b", rb_lo, rb_hi, tail_ex, H_t, "фильтр", round(c_add_b/k0,3), "хвост", round(v_tail/k0,3))
                worst = max(worst, L + z0b + max_Z(L, 0, b + tb_t, float(rb_lo + H_t), -1.0)
                                           + max_Z(Rb, b, b + tb_t, float(H_t), -1.0))
                worst = max(worst, c_add_b)
                leaf_count += 1
                # Check db_shells exhaustiveness on each cascade stage!
                # Build exact stage map: extra -> valid range [max(tb_i, H_{i-1}+1), H_i]
                stage_cov = {}
                prev_H = 0
                for ex, Hx in b_casc:
                    tbx = 17 + 4 * b + ex
                    lo_req = max(tbx, prev_H + 1)
                    stage_cov[ex] = [lo_req, Hx, lo_req - 1]  # [req_lo, req_hi, cur_cov]
                    prev_H = Hx
                for _ in range(ndb):
                    assert nxt() == "DB"
                    ex = int(nxt())
                    db_lo, db_hi, D3 = int(nxt()), int(nxt()), int(nxt())
                    alpha = float(nxt())
                    assert ex in stage_cov
                    req_lo, req_hi, cc = stage_cov[ex]
                    assert db_lo <= cc + 1 and db_lo <= db_hi <= req_hi
                    stage_cov[ex][2] = max(cc, db_hi)
                    tb = 17 + 4 * b + ex
                    c_t = b + tb
                    max_c_used = max(max_c_used, c_t)
                    if D3 == 0:
                        v = L + z0b + max_Z(L, 0, c_t, float(rb_lo + db_lo), -1.0 if rb_hi < 0 else float(rb_hi + db_hi)) \
                                    + max_Z(Rb, b, c_t, float(db_lo), float(db_hi))
                    else:
                        qb = dpsi(db_hi, b) / float(ex)
                        aD3 = alpha * D3
                        h_eff = max(aD3, 2.0 * db_hi)
                        # Check Universal Lemma G hypothesis: h_eff + db_hi + qb + 2 <= k0!
                        assert h_eff + db_hi + qb + 2.0 <= k0, "Base-b Lemma G hypothesis failed!"
                        gmin = k0 - h_eff - db_hi - qb - 1.0
                        assert gmin > 0
                        c_i = b + max_R_count(D3 - 1, dap_b, hap_b, dadd_b, hadd_b) - 1
                        c_ii = b + max_R_count(int(aD3), dap_b, hap_b, dadd_b, hadd_b)
                        if rb_hi >= 0 and (dap0 > 0 or dadd0 > 0):
                            c_i = min(c_i, max_R_count(rb_hi + D3 - 1, dap0, hap0, dadd0, hadd0) - 1)
                            c_ii = min(c_ii, max_R_count(rb_hi + int(aD3), dap0, hap0, dadd0, hadd0))
                        max_c_used = max(max_c_used, c_i, c_ii)
                        vi = 0.0
                        if alpha < 0.999:
                            vi = L + z0b + max_Z(L, 0, c_i, float(rb_lo + aD3), -1.0 if rb_hi < 0 else float(rb_hi + D3)) \
                                         + max_Z(Rb, b, c_i, float(aD3), float(D3))
                        dbc_hi = 2.0 * h_eff + db_hi
                        vii_sm = L + z0b + max_Z(L, 0, c_ii, float(rb_lo + D3), -1.0 if rb_hi < 0 else float(rb_hi + dbc_hi)) \
                                         + max_Z(Rb, b, c_ii, float(D3), float(dbc_hi))
                        vii_gi = L + z0b + II(c_ii, rb_lo + gmin) + II(c_ii, gmin)
                        v = max(vi, vii_sm, vii_gi)
                    if v>=worst: last[0]=("GAP",rb_lo,rb_hi,"ex",ex,"db",db_lo,db_hi,D3,alpha,"фильтр",dap_b,dadd_b,round(c_add_b/k0,3),"z0b",round(z0b/k0,3))
                    worst = max(worst, v)
                    leaf_count += 1
                # Verify EVERY base-b cascade stage was 100% covered!
                for ex, (req_lo, req_hi, cc) in stage_cov.items():
                    if req_lo <= req_hi:
                        assert cc >= req_hi, f"Uncovered db range in stage extra={ex}: covered {cc} < {req_hi}"
            else:
                raise ValueError(f"Unknown shell kind {kind}")
        if exp_hi < 0:
            assert cur_cov == 10**18, f"Expected open shell coverage to +inf, stopped at {cur_cov}"
        else:
            assert cur_cov >= exp_hi, f"Shell coverage stopped at {cur_cov} < {exp_hi}"
        return worst

    def eval_b0_gap(L, t0, d0_lo, d0_hi, b_use, rb_lo, rb_hi, D3, alpha, dap0, hap0, dadd0, hadd0):
        nonlocal leaf_count, max_c_used
        assert t0 > 16 and d0_hi <= lim
        q0 = dpsi(d0_hi, 0) / float(t0 - 16)
        Rbu = 8 + 2 * b_use
        z0bu = max_Z(L, 0, b_use, float(rb_lo), float(rb_hi))
        aD3 = alpha * D3
        h_eff = max(rb_hi + aD3, 2.0 * d0_hi)
        assert h_eff + d0_hi + q0 + 2.0 <= k0, "Base-0 Lemma G hypothesis failed!"
        gmin = k0 - h_eff - d0_hi - q0 - 1.0
        assert gmin > rb_hi
        c_all = min(b_use + D3, max_R_count(rb_hi + D3 - 1, dap0, hap0, dadd0, hadd0))
        c_ii = min(b_use + int(aD3) + 1, max_R_count(rb_hi + int(aD3), dap0, hap0, dadd0, hadd0))
        max_c_used = max(max_c_used, c_all, c_ii)
        vi = 0.0
        if alpha < 0.999:
            vi = L + z0bu + max_Z(L, 0, c_all, float(rb_lo + aD3), float(rb_hi + D3)) \
                          + max_Z(Rbu, b_use, c_all, float(aD3), float(D3))
        rc_hi = 2.0 * h_eff + d0_hi
        vii_sm = L + z0bu + max_Z(L, 0, c_ii, float(rb_lo + D3), float(rc_hi)) \
                          + max_Z(Rbu, b_use, c_ii, float(D3), float(rc_hi - rb_lo))
        vii_gi = L + z0bu + II(c_ii, gmin) + II(c_ii, gmin - rb_hi)
        leaf_count += 1
        return max(vi, vii_sm, vii_gi)

    def verify_bcase(L, exp_b, is_tail, D_prev, t0, d0_lo, d0_hi, known_tails, dap0, hap0, dadd0, hadd0):
        nonlocal leaf_count
        assert nxt() == "B"
        b = int(nxt())
        assert b == exp_b, f"Expected b={exp_b}, got {b}"
        kind = nxt()
        # Map of known lower/upper bounds on r_t:
        # In stage: r_{t0} in [d0_lo, d0_hi], and for (tp, Hp) in known_tails: r_{tp} in [Hp+1, d0_hi] (or [Hp, d0_hi])
        # In tail: for (tm, Hm) in known_tails: r_{tm} in [Hm+1, +inf) (so >= Hm)
        def check_t_bounds(t_use, t_lo, t_hi):
            if not is_tail and t_use == t0:
                assert t_lo <= d0_lo and (t_hi < 0 or t_hi >= d0_hi)
                return
            for tp, Hp in known_tails:
                if t_use == tp:
                    assert t_lo <= Hp
                    if is_tail:
                        assert t_hi < 0
                    else:
                        assert t_hi < 0 or t_hi >= d0_hi
                    return
            raise AssertionError(f"Unknown t_use={t_use}!")

        if kind == "TRIPLE_0jt":
            j_use, t_use, t_lo, t_hi = int(nxt()), int(nxt()), int(nxt()), int(nxt())
            assert 1 <= j_use < b and j_use < t_use
            check_t_bounds(t_use, t_lo, t_hi)
            assert t_lo > D_prev - 1
            Rj = 8 + 2 * j_use
            rj_lo = min(D_prev - 1, min_rj(j_use, dap0, hap0, dadd0, hadd0))
            leaf_count += 1
            return L + max_Z(L, 0, j_use, float(rj_lo), float(D_prev - 1)) \
                     + max_Z(L, 0, t_use, float(t_lo), float(t_hi)) \
                     + max_Z(Rj, j_use, t_use, float(t_lo - (D_prev - 1)), -1.0 if t_hi < 0 else float(t_hi - rj_lo))
        elif kind == "BASE0_GAP":
            assert not is_tail
            b_use, D3, alpha = int(nxt()), int(nxt()), float(nxt())
            assert b_use == t0 or (b_use == b and d0_lo >= D_prev)
            rblo = d0_lo if b_use == t0 else D_prev
            rbhi = d0_hi
            return eval_b0_gap(L, t0, d0_lo, d0_hi, b_use, rblo, rbhi, D3, alpha, dap0, hap0, dadd0, hadd0)
        elif kind == "SHELLS":
            if is_tail:
                # Only valid when b == known_tails[0][0] (so r_b > known_tails[0][1]!)
                assert b == known_tails[0][0]
                return verify_shells(L, b, known_tails[0][1] + 1, -1, D_prev, dap0, hap0, dadd0, hadd0)
            else:
                assert b == t0 and d0_lo >= D_prev
                return verify_shells(L, b, d0_lo, d0_hi, D_prev, dap0, hap0, dadd0, hadd0)
        elif kind == "SPLIT_MB":
            Mb = int(nxt())
            le_kind = nxt()
            le_t, le_t_lo, le_t_hi, le_D3 = int(nxt()), int(nxt()), int(nxt()), int(nxt())
            le_alpha = float(nxt())
            gt_kind = nxt()
            gt_D3, gt_alpha = int(nxt()), float(nxt())
            assert Mb >= D_prev
            Rb = 8 + 2 * b
            if le_kind == "TRIPLE_0bt":
                assert b < le_t
                check_t_bounds(le_t, le_t_lo, le_t_hi)
                assert le_t_lo > Mb
                v_le = L + max_Z(L, 0, b, float(D_prev), float(Mb)) \
                         + max_Z(L, 0, le_t, float(le_t_lo), float(le_t_hi)) \
                         + max_Z(Rb, b, le_t, float(le_t_lo - Mb), -1.0 if le_t_hi < 0 else float(le_t_hi - D_prev))
                leaf_count += 1
            elif le_kind == "BASE0_GAP":
                assert not is_tail
                v_le = eval_b0_gap(L, t0, d0_lo, d0_hi, b, D_prev, Mb, le_D3, le_alpha, dap0, hap0, dadd0, hadd0)
            else:
                raise ValueError(le_kind)
            if gt_kind == "BASE0_GAP_T0":
                assert not is_tail
                v_gt = eval_b0_gap(L, t0, d0_lo, d0_hi, t0, d0_lo, d0_hi, gt_D3, gt_alpha, dap0, hap0, dadd0, hadd0)
            elif gt_kind == "SHELLS":
                exp_hi = -1 if (is_tail or d0_hi < D_prev) else d0_hi
                v_gt = verify_shells(L, b, Mb + 1, exp_hi, D_prev, dap0, hap0, dadd0, hadd0)
            else:
                raise ValueError(gt_kind)
            return max(v_le, v_gt)
        else:
            raise ValueError(f"Unknown B kind {kind}")

    B_L = [0.0] * 5
    for L_exp in range(1):
        assert nxt() == "L"
        L = int(nxt())
        dap0, hap0, dadd0, hadd0 = int(nxt()), int(nxt()), int(nxt()), int(nxt())
        nc = int(nxt())
        casc = []
        for _ in range(nc):
            casc.append((int(nxt()), int(nxt())))
        for i in range(nc):
            assert casc[i][0] > 16 and casc[i][1] <= lim
            if i > 0:
                assert casc[i][0] > casc[i - 1][0] and casc[i][1] > casc[i - 1][1]

        worst_L = 0.0
        if dap0 > 0:
            worst_L = max(worst_L, exact_cost_3ap(L, 0, dap0, hap0))
        if dadd0 > 0:
            worst_L = max(worst_L, exact_cost_add(L, 0, dadd0, hadd0))

        prev_tails = []
        H_prev = 0
        for ci, (ti, Hi) in enumerate(casc):
            assert nxt() == "STAGE"
            st_t0, st_H0, D1, n_iv = int(nxt()), int(nxt()), int(nxt()), int(nxt())
            assert st_t0 == ti and st_H0 == Hi
            if L == 0:
                assert D1 == 1
            req_d0_lo = max(min_rj(ti, dap0, hap0, dadd0, hadd0), H_prev + 1)
            cur_d0_cov = req_d0_lo - 1
            b_cap = 10**9 if (ci == 0 or D1 > casc[0][1]) else casc[0][0]
            b_max_D1 = 1 if L == 0 else min(b_cap, max_R_count(D1 - 1, dap0, hap0, dadd0, hadd0))

            for _ in range(n_iv):
                assert nxt() == "D0"
                d0_lo, d0_hi = int(nxt()), int(nxt())
                stratA_D3, stratA_al = int(nxt()), float(nxt())
                nb = int(nxt())
                assert d0_lo <= cur_d0_cov + 1 and d0_lo <= d0_hi <= Hi
                assert d0_hi < D1 or d0_lo >= D1, f"d0 interval [{d0_lo},{d0_hi}] straddles D1={D1}!"
                cur_d0_cov = max(cur_d0_cov, d0_hi)
                b_lo = (ti + 1) if d0_hi < D1 else 1
                b_hi = b_max_D1 if d0_hi < D1 else min(ti, b_max_D1)
                exp_nb = max(0, b_hi - b_lo + 1)
                assert nb == exp_nb, f"Expected {exp_nb} b-cases, got {nb}"
                for exp_b in range(b_lo, b_hi + 1):
                    v = verify_bcase(L, exp_b, False, D1, ti, d0_lo, d0_hi, prev_tails, dap0, hap0, dadd0, hadd0)
                    worst_L = max(worst_L, v); hud.append((v/k0, "ступень", ti, "d0", d0_lo, d0_hi, "b", exp_b, last[0]))
            assert cur_d0_cov >= Hi, f"Stage t0={ti} missed d0 values: covered {cur_d0_cov} < {Hi}"
            prev_tails.append((ti, Hi))
            H_prev = Hi

        # Verify TAIL
        assert nxt() == "TAIL"
        Dt, nb_tail = int(nxt()), int(nxt())
        assert Dt < casc[0][1]
        if L == 0:
            assert Dt == 1
        b_hi_tail = 1 if L == 0 else min(casc[0][0], max_R_count(Dt - 1, dap0, hap0, dadd0, hadd0))
        assert nb_tail == b_hi_tail, f"Tail expected {b_hi_tail} b-cases, got {nb_tail}"
        for exp_b in range(1, b_hi_tail + 1):
            v = verify_bcase(L, exp_b, True, Dt, 0, 0, 0, casc, dap0, hap0, dadd0, hadd0)
            worst_L = max(worst_L, v); hud.append((v/k0, "хвост", "b", exp_b, last[0]))

        B_L[L] = worst_L
        print(f"L={L} k={int(k0)}: B_L = {worst_L/k0:.6f}k ({worst_L:.1f}), случаев {leaf_count}, оболочек {shell_count}, наибольший номер строки {max_c_used}")
    assert nxt() == "END" and pos == len(tokens)
    hud.sort(key=lambda z: -z[0])
    return L, worst_L, hud[:14]

if __name__ == '__main__':
    # python3 proverka_dereva.py [k]  : читает части derevo_0.txt ... derevo_4.txt; k можно взять больше исходного (то же дерево)
    import os
    k_new = float(sys.argv[1]) if len(sys.argv) > 1 else None; put = sys.argv[2] if len(sys.argv) > 2 else 'derevo_%d.txt'
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(5) as ex: rs = list(ex.map(main, [put % L for L in range(5)], [k_new] * 5))
    B = {L: w for L, w, h in rs}; assert sorted(B) == [0, 1, 2, 3, 4] and all(B[i] <= B[i + 1] for i in range(4))
    k = k_new or float(open(put % 0).read(60).split()[1]); s = max(B[i] + B[4 - i] for i in range(5))
    print(f"наибольшая сумма двух осей {s / k:.6f} k = {s:.1f}; нужно <= k-47 = {k - 47:.0f}: {'ДА' if s <= k - 47 else 'НЕТ'};  n = {4 * k + 1:.0f}")
    assert s <= k - 47

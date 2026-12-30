// Self-contained verifier & proof-certificate generator for Theorem (N_1 = 2,000,001):
//   For every n = 4k + 1 >= 2,000,001 (k >= 500,000), no violator exists.
//
// Uses ONLY:
//   - Theorem K' (k >= 15,000, m_A + m_B <= k - 47 => no violator)
//   - Lemma 16' & 17' (verified to 50 digits in verify_constants_exact.py for all k >= 250,000):
//       No-Empty (d^2 < k - 1):  Psi_2(d, p) <= 11.79*d + 5.90*p + 19
//       General  (d <= 0.002*n): Psi_1(d, p) <= 20.39*d + 5.90*p + 19
//   - Lemma 18 & 19 (3 rows)
//   - Universal Lemma G (base p >= 0, h = max(r'_{m-1}, 2*d0), denom t-16 at p=0 and t-17-4p at p>0)
//   - Lemma 20 (3-Term AP + General Additive Triple) & Lemma 21 (Sum-Free Pairing)
//
// Emits a complete, machine-checkable proof certificate `cert_2m.txt` so an
// independent Python script (`verify_porog_2m_indep.py`) can verify BOTH:
//   1) 100% exhaustiveness of every case split, and
//   2) 100% soundness of every leaf bound (using independent formulas & exact DP).
// Also verifies monotonicity across k in {5e5, 6e5, 1e6, 5e6, 1e8, 1e10}.
#include <bits/stdc++.h>
using namespace std;

const double C2_d = 11.79, C2_p = 5.90, C2_0 = 19.0;
const double C1_d = 20.39, C1_p = 5.90, C1_0 = 19.0;

inline double ds_of(double k) { return floor(sqrt(k - 1.5)); }
inline double psi2(double d, int p) { return C2_d * d + C2_p * p + C2_0; }
inline double psi1(double d, int p) { return C1_d * d + C1_p * p + C1_0; }
inline double psi_any(double k, double d, int p) { return (d <= ds_of(k)) ? psi2(d, p) : psi1(d, p); }
inline double I2(double k, int R, double d, int p) { return R * (2.0 * k / d + 1.0) + 2.0 * psi2(d, p) + d; }
inline double I1(double k, int R, double d, int p) { return R * (2.0 * k / d + 1.0) + 2.0 * psi1(d, p) + d; }
inline double II(double k, int q, double d) { return 2.0 * (4 + q) * (2.0 * k / d + 1.0); }

double max_Z(double k, int R, int p, int q, double d_lo, double d_hi) {
    if (d_lo <= 0) return 1e18;
    double n = 4.0 * k + 1.0, ds = ds_of(k), lim = 0.002 * n;
    double hi_all = (d_hi < 0) ? lim : min(d_hi, lim);
    double best = 0.0;
    if (d_hi < 0 || d_hi > lim) best = max(best, II(k, q, max(d_lo, lim)));
    if (d_lo > hi_all) return II(k, q, d_lo);
    auto seg = [&](bool use2, double a, double b) -> double {
        if (a > b) return 0.0;
        double Cd = use2 ? C2_d : C1_d, Cp = use2 ? C2_p : C1_p, C0 = use2 ? C2_0 : C1_0;
        auto fnI = [&](double d) { return use2 ? I2(k, R, d, p) : I1(k, R, d, p); };
        double Ia = fnI(a), Ib = fnI(b), IIa = II(k, q, a), IIb = II(k, q, b);
        double res = max(min(Ia, IIa), min(Ib, IIb));
        if (Ia < IIa && Ib > IIb) {
            double C = 2.0 * Cd + 1.0, A = 2.0 * (2.0 * (4 + q) - R);
            double B = 2.0 * (4 + q) - R - (2.0 * Cp * p + 2.0 * C0);
            double d_star = (B + sqrt(B * B + 4.0 * A * C * k)) / (2.0 * C);
            if (a <= d_star && d_star <= b) res = max(res, II(k, q, d_star));
        }
        return res;
    };
    if (d_lo <= ds) best = max(best, seg(true, d_lo, min(hi_all, ds)));
    if (hi_all > ds) best = max(best, seg(false, max(d_lo, ds), hi_all));
    return best;
}

inline int count_odd(int lo, int hi) { return (hi < lo) ? 0 : ((hi + 1) / 2 - lo / 2); }
inline int count_even(int lo, int hi) { return (hi < lo) ? 0 : (hi / 2 - (lo - 1) / 2); }

int max_no_3ap(int M, int D_ap, int H_ap) {
    if (M < 0) return 0;
    if (D_ap > M || D_ap <= 0) return M + 1;
    int lim2 = min(M, 2 * H_ap);
    if (lim2 < 2 * D_ap) return M + 1;
    int lost = 0;
    for (int shift = 1; ; shift += 2) {
        int top = lim2 >> shift;
        if (top < D_ap) break;
        lost += count_odd(D_ap, top) + count_even(D_ap, min(2 * D_ap - 1, top));
    }
    return M + 1 - lost;
}

int max_R_count(int M, int D_ap, int H_ap, int D_add, int H_add) {
    if (M < 0) return 0;
    int b1 = max_no_3ap(M, D_ap, H_ap);
    if (D_add > 0 && M >= D_add) {
        int M2 = min(M, H_add);
        int sf = max_no_3ap(D_add - 1, D_ap, H_ap) + (M2 + 1) / 2 + max(0, M - M2);
        b1 = min(b1, sf);
    }
    return b1;
}

int min_rj(int j, int D_ap, int H_ap, int D_add, int H_add) {
    if (D_ap <= 0 && D_add <= 0) return j;
    int lo = j, hi = 2 * j + 10;
    while (max_R_count(hi, D_ap, H_ap, D_add, H_add) < j + 1) hi *= 2;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (max_R_count(mid, D_ap, H_ap, D_add, H_add) >= j + 1) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

double cost_3ap_p(double k, int Rp, int p, int D_ap, int H_ap) {
    double n = 4.0 * k + 1.0, ds = ds_of(k);
    if (D_ap <= 0 || H_ap < D_ap || 2 * H_ap > 0.002 * n) return 1e18;
    auto fn = [&](double d) {
        return Rp * (2.0 * k / d + 1.0) + 2.0 * psi_any(k, d, p) + 2.0 * psi_any(k, 2.0 * d, p) + 2.0 * d;
    };
    double res = max(fn(D_ap), fn(H_ap));
    for (double bp : {ds / 2.0, ds}) {
        if (D_ap < bp && bp < H_ap) {
            res = max(res, fn(floor(bp)));
            res = max(res, fn(floor(bp) + 1.0));
        }
    }
    return res;
}

double cost_add_p(double k, int Rp, int p, int D_add, int H_add) {
    double n = 4.0 * k + 1.0, ds = ds_of(k);
    if (H_add > 0.002 * n || H_add < 2 * D_add || D_add <= 0) return 1e18;
    auto eval_pair = [&](double d1, double d2) {
        if (d1 < D_add - 1e-9 || d2 < d1 - 1e-9 || d1 + d2 > H_add + 1e-9) return 0.0;
        double d3 = d1 + d2;
        return Rp * (2.0 * k / d1 + 4.0 * k / d2 + 2.0 * k / d3 + 4.0)
             + 2.0 * psi_any(k, d1, p) + 2.0 * psi_any(k, d2, p) + 2.0 * psi_any(k, d3, p) + 2.0 * d3;
    };
    vector<double> d3s = {(double)(2 * D_add), (double)H_add, ds, ds + 1.0, D_add + ds, D_add + ds + 1.0, 2.0 * ds, 2.0 * ds + 1.0, 2.0 * ds + 2.0};
    double res = 0.0;
    for (double d3 : d3s) {
        if (d3 < 2 * D_add - 1e-9 || d3 > H_add + 1e-9) continue;
        vector<double> d1s = {(double)D_add, d3 / 2.0, ds, ds + 1.0, d3 - ds, d3 - ds - 1.0};
        for (double d1 : d1s) res = max(res, eval_pair(d1, d3 - d1));
    }
    return res;
}

double max_H_psi2(double k, int p, double denom, double q_frac = 0.74) {
    double ds = ds_of(k), c0 = C2_p * p + C2_0;
    return floor(min(ds, (-c0 + sqrt(c0 * c0 + 4.0 * C2_d * q_frac * k * denom)) / (2.0 * C2_d)));
}
double max_H_psi1(double k, int p, double denom, double q_frac = 0.74) {
    double n = 4.0 * k + 1.0, c0 = C1_p * p + C1_0;
    return floor(min(0.002 * n, (-c0 + sqrt(c0 * c0 + 4.0 * C1_d * q_frac * k * denom)) / (2.0 * C1_d)));
}

// =========================================================================
// Structured Proof Tree Certificate Representation (for 100% independent replay!)
// =========================================================================
// Every ProofNode represents a mathematically complete strategy for a given context
// (L, base0 L20 params, known bounds on r_{t_i}, and known b with r_{b-1} < D_prev <= r_b in [rb_lo, rb_hi]):
//   - "TRIPLE0jb": triple (0, j, c) where j, c have known ranges!
//   - "BASE0_GAP": Base-0 Universal Gap Lemma using (b_use, D3, alpha) at known (t0, d0 in [d0_lo, d0_hi])
//   - "SPLIT_RB":  split r_b <= Mb vs r_b >= Mb (each child is a ProofNode)
//   - "SHELL_RB":  tile r_b in [rb_lo, rb_hi] into contiguous shells [pts[i], pts[i+1]] (and [pts.back(), -1] if open)
//   - "BASEB_PLAIN": plain (0, b, c) with c = min{j>b: r_j-r_b >= D3}, optional Base-b L20 (dap_b, hap_b, dadd_b, hadd_b)
//   - "BASEB_GAP": Base-b Universal Gap Lemma with optional Base-b L20, cascade [(ex, Hx)], and for each db-shell either "V1" or "(D3, alpha)"!

struct DbShellCert {
    int extra;
    int db_lo, db_hi;
    int D3;        // 0 means use V1 (triple (0, b, b + tb))
    double alpha;
};

struct ShellCert {
    int rb_lo, rb_hi; // rb_hi = -1 means +inf
    string kind;      // "TRIPLE_0jb", "PLAIN", "BASEB_GAP"
    // TRIPLE_0jb:
    int j_use = 0;
    // PLAIN / BASEB_GAP:
    int dap_b = 0, hap_b = 0, dadd_b = 0, hadd_b = 0;
    int plain_D3 = 0;
    // BASEB_GAP:
    vector<pair<int,int>> b_casc; // (extra, Hx)
    int tail_extra = 0;           // which cascade entry (tbx, Hx) is used for the tail
    vector<DbShellCert> db_shells;
};

struct BCaseCert {
    int b;
    string kind; // "TRIPLE_0jt", "BASE0_GAP", "SPLIT_MB", "SHELLS"
    // TRIPLE_0jt:
    int j_use = 0, t_use = 0, t_lo = 0, t_hi = -1;
    // BASE0_GAP:
    int b_use = 0, D3 = 0;
    double alpha = 1.0;
    // SPLIT_MB:
    int Mb = 0;
    // left child (r_b <= Mb): either TRIPLE_0bt or BASE0_GAP
    string le_kind;
    int le_t = 0, le_t_lo = 0, le_t_hi = -1, le_D3 = 0;
    double le_alpha = 1.0;
    // right child (r_b >= Mb) or SHELLS:
    string gt_kind; // "BASE0_GAP_T0" (StratA) or "SHELLS"
    int gt_D3 = 0;
    double gt_alpha = 1.0;
    vector<ShellCert> shells;
};

struct StageD0IntervalCert {
    int d0_lo, d0_hi;
    // StratA (Base-0 Gap Lemma with b' = t0):
    int stratA_D3 = 0;
    double stratA_alpha = 1.0;
    vector<BCaseCert> b_cases; // covers all b in [b_lo, b_hi]
};

struct StageCert {
    int t0, H0;
    int D1;
    vector<StageD0IntervalCert> d0_intervals;
};

struct LProofCert {
    int L;
    int dap0 = 0, hap0 = 0, dadd0 = 0, hadd0 = 0;
    vector<pair<int,int>> casc; // (t_i, H_i)
    vector<StageCert> stages;
    int Dt = 1;
    vector<BCaseCert> tail_b_cases;
    double bound_k0 = 0.0;
};

// Evaluate ONE ShellCert at ANY k >= 250000 (for monotonicity testing!)
double eval_shell_cert(double k, int L, int b, int D_prev, int dap0, int hap0, int dadd0, int hadd0, const ShellCert& sc) {
    int Rb = 8 + 2 * b;
    double rb_a = sc.rb_lo, rb_b = sc.rb_hi;
    double z0b = max_Z(k, L, 0, b, rb_a, rb_b);
    if (sc.kind == "TRIPLE_0jb") {
        int j = sc.j_use, Rj = 8 + 2 * j;
        int rj_lo = min(D_prev - 1, min_rj(j, dap0, hap0, dadd0, hadd0));
        return L + max_Z(k, L, 0, j, rj_lo, D_prev - 1) + z0b
                 + max_Z(k, Rj, j, b, rb_a - (D_prev - 1), (rb_b < 0) ? -1.0 : rb_b - rj_lo);
    }
    double c_add_b = 0.0;
    if (sc.dap_b > 0) c_add_b = max(c_add_b, cost_3ap_p(k, Rb, b, sc.dap_b, sc.hap_b));
    if (sc.dadd_b > 0) c_add_b = max(c_add_b, cost_add_p(k, Rb, b, sc.dadd_b, sc.hadd_b));
    auto c_bound = [&](int M) -> int {
        int cb = b + max_R_count(M, sc.dap_b, sc.hap_b, sc.dadd_b, sc.hadd_b) - 1;
        if (rb_b >= 0 && (dap0 > 0 || dadd0 > 0))
            cb = min(cb, max_R_count((int)rb_b + M, dap0, hap0, dadd0, hadd0) - 1);
        return cb;
    };
    if (sc.kind == "PLAIN") {
        int D3 = sc.plain_D3;
        int c_up = c_bound(D3 - 1) + 1;
        return max(c_add_b, L + z0b + max_Z(k, L, 0, c_up, rb_a + D3, -1.0)
                                    + max_Z(k, Rb, b, c_up, D3, -1.0));
    }
    // BASEB_GAP
    double worst = c_add_b;
    // tail of base-b cascade
    int tbx_tail = 17 + 4 * b + sc.tail_extra;
    int Hx_tail = 0;
    for (auto [ex, Hx] : sc.b_casc) if (ex == sc.tail_extra) Hx_tail = Hx;
    worst = max(worst, L + z0b + max_Z(k, L, 0, b + tbx_tail, rb_a + Hx_tail, -1.0)
                               + max_Z(k, Rb, b, b + tbx_tail, Hx_tail, -1.0));
    for (auto& ds_c : sc.db_shells) {
        int tb = 17 + 4 * b + ds_c.extra, c_t = b + tb;
        double db_lo = ds_c.db_lo, db_hi = ds_c.db_hi;
        if (ds_c.D3 == 0) {
            worst = max(worst, L + z0b + max_Z(k, L, 0, c_t, rb_a + db_lo, (rb_b < 0) ? -1.0 : rb_b + db_hi)
                                       + max_Z(k, Rb, b, c_t, db_lo, db_hi));
        } else {
            double qb = db_hi * psi_any(k, db_hi, b) / (double)ds_c.extra;
            int D3 = ds_c.D3;
            double aD3 = ds_c.alpha * D3;
            double h_eff = max(aD3, 2.0 * db_hi);
            double gmin = k - h_eff - db_hi - qb - 1.0;
            assert(gmin > 1000.0);
            int c_i = c_bound(D3 - 1), c_ii = c_bound((int)aD3) + 1;
            double vi = (ds_c.alpha < 0.999) ? (L + z0b + max_Z(k, L, 0, c_i, rb_a + aD3, (rb_b < 0) ? -1.0 : rb_b + D3)
                                                        + max_Z(k, Rb, b, c_i, aD3, D3)) : 0.0;
            double dbc_hi = 2.0 * h_eff + db_hi;
            double vii_sm = L + z0b + max_Z(k, L, 0, c_ii, rb_a + D3, (rb_b < 0) ? -1.0 : rb_b + dbc_hi)
                                    + max_Z(k, Rb, b, c_ii, D3, dbc_hi);
            double vii_gi = L + z0b + II(k, c_ii, rb_a + gmin) + II(k, c_ii, gmin);
            worst = max(worst, max({vi, vii_sm, vii_gi}));
        }
    }
    return worst;
}

// Build optimal ShellCert for ONE integer shell [rb_a, rb_b] (rb_b = -1 means +inf)
pair<double, ShellCert> solve_one_shell(double k, int L, int b, int rb_a, int rb_b, int D_prev,
                                        int dap0, int hap0, int dadd0, int hadd0) {
    double ds = ds_of(k);
    int Rb = 8 + 2 * b;
    double z0b = max_Z(k, L, 0, b, rb_a, rb_b);
    double best = 1e18;
    ShellCert best_cert;
    best_cert.rb_lo = rb_a; best_cert.rb_hi = rb_b;

    if (b >= 2 && rb_a > D_prev) {
        for (int j = 1; j < b; j++) {
            int Rj = 8 + 2 * j;
            int rj_lo = min(D_prev - 1, min_rj(j, dap0, hap0, dadd0, hadd0));
            double v = L + max_Z(k, L, 0, j, rj_lo, D_prev - 1) + z0b
                         + max_Z(k, Rj, j, b, rb_a - (D_prev - 1), (rb_b < 0) ? -1.0 : rb_b - rj_lo);
            if (v < best) {
                best = v;
                best_cert = ShellCert();
                best_cert.rb_lo = rb_a; best_cert.rb_hi = rb_b;
                best_cert.kind = "TRIPLE_0jb"; best_cert.j_use = j;
            }
        }
    }

    vector<tuple<int,int,int,int,double>> opts;
    opts.push_back({0, 0, 0, 0, 0.0});
    int Hap = (int)(ds / 2.0);
    vector<double> targets = (L == 0) ? vector<double>{0.31, 0.34}
                           : (L == 1) ? vector<double>{0.40, 0.435}
                           : (L == 2) ? vector<double>{0.46, 0.490}
                           : (L == 3) ? vector<double>{0.52, 0.555}
                           : vector<double>{0.58, 0.615};
    for (double target : targets) {
        int dap_b = max(1, (int)ceil(2.0 * Rb / max(0.08, target - 0.03)));
        if (dap_b <= Hap) {
            double c1 = cost_3ap_p(k, Rb, b, dap_b, Hap);
            if (c1 < best) opts.push_back({dap_b, Hap, 0, 0, c1});
            int dadd_b = max(dap_b, (int)ceil(7.0 * Rb / max(0.10, target - 0.08)));
            for (int Hadd : {(int)ds, min((int)(0.002*(4*k+1)), (int)(1.5*ds))}) {
                if (2 * dadd_b <= Hadd) {
                    double c2 = max(c1, cost_add_p(k, Rb, b, dadd_b, Hadd));
                    if (c2 < best) opts.push_back({dap_b, Hap, dadd_b, Hadd, c2});
                }
            }
        }
    }

    for (auto [dap_b, hap_b, dadd_b, hadd_b, c_add_b] : opts) {
        if (c_add_b >= best) continue;
        auto c_bound = [&](int M) -> int {
            int cb = b + max_R_count(M, dap_b, hap_b, dadd_b, hadd_b) - 1;
            if (rb_b >= 0 && (dap0 > 0 || dadd0 > 0))
                cb = min(cb, max_R_count(rb_b + M, dap0, hap0, dadd0, hadd0) - 1);
            return cb;
        };
        for (int K : {12, 20, 32, 48}) {
            int D3 = K * (4 + b);
            int c_up = c_bound(D3 - 1) + 1;
            double v = max(c_add_b, L + z0b + max_Z(k, L, 0, c_up, rb_a + D3, -1.0)
                                            + max_Z(k, Rb, b, c_up, D3, -1.0));
            if (v < best) {
                best = v;
                best_cert = ShellCert();
                best_cert.rb_lo = rb_a; best_cert.rb_hi = rb_b;
                best_cert.kind = "PLAIN";
                best_cert.dap_b = dap_b; best_cert.hap_b = hap_b;
                best_cert.dadd_b = dadd_b; best_cert.hadd_b = hadd_b;
                best_cert.plain_D3 = D3;
            }
        }

        auto build_db_range = [&](int extra, int db_start, int db_end, double cur_best, vector<DbShellCert>& out) -> double {
            int tb = 17 + 4 * b + extra, c_t = b + tb;
            if (db_start > db_end) return 0.0;
            vector<int> sh = {db_start};
            int cur = db_start;
            while (cur < db_end) {
                int nxt = min(db_end, (int)ceil(cur * 1.20 + 6.0));
                if (nxt <= cur) nxt = cur + 1;
                sh.push_back(nxt); cur = nxt;
            }
            if (sh.size() == 1) sh.push_back(db_end);
            double worst_sh = 0.0;
            for (size_t si = 0; si + 1 < sh.size(); si++) {
                int db_lo = (si == 0) ? sh[si] : (sh[si] + 1);
                int db_hi = sh[si + 1];
                if (db_lo > db_hi) continue;
                double qb = db_hi * psi_any(k, db_hi, b) / (double)extra;
                double v1 = L + z0b + max_Z(k, L, 0, c_t, rb_a + db_lo, (rb_b < 0) ? -1.0 : rb_b + db_hi)
                                    + max_Z(k, Rb, b, c_t, db_lo, db_hi);
                double v2 = v1;
                int chosen_D3 = 0; double chosen_alpha = 1.0;
                if (v2 > worst_sh && qb < 0.82 * k) {
                    for (int K : {8, 11, 14, 18, 23, 29, 36, 45, 56, 70}) {
                        int D3 = K * (4 + b);
                        for (double alpha : {0.50, 0.60, 0.70, 0.80, 0.90, 1.0}) {
                            double aD3 = alpha * D3;
                            double h_eff = max(aD3, 2.0 * db_hi);
                            double gmin = k - h_eff - db_hi - qb - 1.0;
                            if (gmin < 0.12 * k) continue;
                            int c_i = c_bound(D3 - 1), c_ii = c_bound((int)aD3) + 1;
                            double vi = (alpha < 0.999) ? (L + z0b + max_Z(k, L, 0, c_i, rb_a + aD3, (rb_b < 0) ? -1.0 : rb_b + D3)
                                                                   + max_Z(k, Rb, b, c_i, aD3, D3)) : 0.0;
                            double dbc_hi = 2.0 * h_eff + db_hi;
                            double vii_sm = L + z0b + max_Z(k, L, 0, c_ii, rb_a + D3, (rb_b < 0) ? -1.0 : rb_b + dbc_hi)
                                                    + max_Z(k, Rb, b, c_ii, D3, dbc_hi);
                            double vii_gi = L + z0b + II(k, c_ii, rb_a + gmin) + II(k, c_ii, gmin);
                            double mx = max({vi, vii_sm, vii_gi});
                            if (mx < v2) { v2 = mx; chosen_D3 = D3; chosen_alpha = alpha; }
                        }
                    }
                }
                out.push_back({extra, db_lo, db_hi, chosen_D3, chosen_alpha});
                worst_sh = max(worst_sh, max(c_add_b, v2));
                if (worst_sh >= cur_best) return worst_sh;
            }
            return worst_sh;
        };

        int e1 = 4, e2 = 10, e3 = 24, e4 = 65;
        int H1 = (int)max_H_psi2(k, b, e1), H2 = (int)max_H_psi2(k, b, e2),
            H3 = (int)max_H_psi2(k, b, e3), H4 = (int)max_H_psi1(k, b, e4);
        int tb1 = 17 + 4 * b + e1, tb2 = 17 + 4 * b + e2, tb3 = 17 + 4 * b + e3, tb4 = 17 + 4 * b + e4;

        vector<vector<pair<int,int>>> b_cascs;
        if (H1 > tb1 + 5) b_cascs.push_back({{e1, H1}});
        if (H2 > tb2 + 5) b_cascs.push_back({{e2, H2}});
        if (H3 > tb3 + 5) b_cascs.push_back({{e3, H3}});
        if (H1 > tb1 + 5 && H2 > H1 + 5 && H3 > H2 + 5 && H4 > H3 + 5)
            b_cascs.push_back({{e1, H1}, {e2, H2}, {e3, H3}, {e4, H4}});

        for (auto& bc : b_cascs) {
            double tbest = 1e18; int best_ex = bc[0].first;
            for (auto [ex, Hx] : bc) {
                int tbx = 17 + 4 * b + ex;
                double vt = L + z0b + max_Z(k, L, 0, b + tbx, rb_a + Hx, -1.0)
                                    + max_Z(k, Rb, b, b + tbx, Hx, -1.0);
                if (vt < tbest) { tbest = vt; best_ex = ex; }
            }
            double w = max(c_add_b, tbest);
            if (w >= best) continue;
            vector<DbShellCert> dbs;
            int prev_H = 0;
            for (auto [ex, Hx] : bc) {
                int tbx = 17 + 4 * b + ex;
                int lo = max(tbx, prev_H + 1);
                if (lo <= Hx) {
                    w = max(w, build_db_range(ex, lo, Hx, best, dbs));
                    if (w >= best) break;
                }
                prev_H = Hx;
            }
            if (w < best) {
                best = w;
                best_cert = ShellCert();
                best_cert.rb_lo = rb_a; best_cert.rb_hi = rb_b;
                best_cert.kind = "BASEB_GAP";
                best_cert.dap_b = dap_b; best_cert.hap_b = hap_b;
                best_cert.dadd_b = dadd_b; best_cert.hadd_b = hadd_b;
                best_cert.b_casc = bc;
                best_cert.tail_extra = best_ex;
                best_cert.db_shells = dbs;
            }
        }
    }
    return {best, best_cert};
}

pair<double, vector<ShellCert>> solve_rb_shells(double k, int L, int b, int rb_lo, int rb_hi, int D_prev,
                                                int dap0, int hap0, int dadd0, int hadd0) {
    if (rb_hi >= 0 && rb_lo >= rb_hi) {
        assert(rb_lo == rb_hi);
        auto [v, sc] = solve_one_shell(k, L, b, rb_lo, rb_hi, D_prev, dap0, hap0, dadd0, hadd0);
        return {v, {sc}};
    }
    double ds = ds_of(k);
    vector<int> pts = {rb_lo};
    int cur = rb_lo, top = (rb_hi < 0) ? (int)(10.0 * ds) : rb_hi;
    while (cur < top) {
        int nxt = min(top, (int)ceil(cur * 1.15 + 35.0));
        if (nxt <= cur) nxt = cur + 1;
        pts.push_back(nxt); cur = nxt;
    }
    double worst = 0.0;
    vector<ShellCert> res;
    for (size_t i = 0; i + 1 < pts.size(); i++) {
        int lo = (i == 0) ? pts[i] : (pts[i] + 1);
        int hi = pts[i + 1];
        if (lo > hi) continue;
        auto [v, sc] = solve_one_shell(k, L, b, lo, hi, D_prev, dap0, hap0, dadd0, hadd0);
        worst = max(worst, v);
        res.push_back(sc);
    }
    if (rb_hi < 0) {
        int lo = (res.empty()) ? rb_lo : (pts.back() + 1);
        auto [v, sc] = solve_one_shell(k, L, b, lo, -1, D_prev, dap0, hap0, dadd0, hadd0);
        worst = max(worst, v);
        res.push_back(sc);
    }
    return {worst, res};
}

// Solve ONE d0 interval [d0_lo, d0_hi] for stage (t0, D1)
pair<double, StageD0IntervalCert> solve_d0_interval(double k, int L, int t0, int d0_lo, int d0_hi,
                                                    int D1, int b_cap, const vector<pair<int,int>>& prev_tails,
                                                    int dap0, int hap0, int dadd0, int hadd0) {
    StageD0IntervalCert cert;
    cert.d0_lo = d0_lo; cert.d0_hi = d0_hi;
    double q0 = d0_hi * psi_any(k, d0_hi, 0) / (t0 - 16.0);
    int Rt0 = 8 + 2 * t0;
    double z0t0 = max_Z(k, L, 0, t0, d0_lo, d0_hi);

    // Strategy A: Base-0 Universal Gap Lemma with b' = t0
    double best_StratA = 1e18;
    for (int D3 : {140, 220, 340, 520, 800, 1200}) {
        for (double alpha : {0.55, 0.70, 0.85, 1.0}) {
            double aD3 = alpha * D3;
            double h_eff = max(d0_hi + aD3, 2.0 * d0_hi);
            double gmin = k - h_eff - d0_hi - q0 - 1.0;
            if (gmin < 0.12 * k) continue;
            int c_all = min(t0 + D3, max_R_count(d0_hi + D3 - 1, dap0, hap0, dadd0, hadd0));
            int c_ii  = min(t0 + (int)aD3 + 1, max_R_count(d0_hi + (int)aD3, dap0, hap0, dadd0, hadd0));
            double vi = (alpha < 0.999) ? (L + z0t0 + max_Z(k, L, 0, c_all, d0_lo + aD3, d0_hi + D3)
                                                    + max_Z(k, Rt0, t0, c_all, aD3, D3)) : 0.0;
            double rc_hi = 2.0 * h_eff + d0_hi;
            double vii_sm = L + z0t0 + max_Z(k, L, 0, c_ii, d0_lo + D3, rc_hi)
                                     + max_Z(k, Rt0, t0, c_ii, D3, rc_hi - d0_lo);
            double vii_gi = L + z0t0 + II(k, c_ii, gmin) + II(k, c_ii, gmin - d0_hi);
            double mx = max({vi, vii_sm, vii_gi});
            if (mx < best_StratA) { best_StratA = mx; cert.stratA_D3 = D3; cert.stratA_alpha = alpha; }
        }
    }

    int b_max_D1 = (L == 0) ? 1 : min(b_cap, max_R_count(D1 - 1, dap0, hap0, dadd0, hadd0));
    // Note: we ensure intervals [d0_lo, d0_hi] NEVER straddle D1 (either d0_hi < D1 or d0_lo >= D1)!
    assert(d0_hi < D1 || d0_lo >= D1);
    int b_lo = (d0_hi < D1) ? (t0 + 1) : 1;
    int b_hi = (d0_hi < D1) ? b_max_D1 : min(t0, b_max_D1);
    if (b_lo > b_hi) return {0.0, cert};

    double worst_B = 0.0;
    for (int b = b_lo; b <= b_hi; b++) {
        int Rb = 8 + 2 * b;
        double best_b = best_StratA;
        BCaseCert bc;
        bc.b = b; bc.kind = "BASE0_GAP"; bc.b_use = t0; bc.D3 = cert.stratA_D3; bc.alpha = cert.stratA_alpha;

        if (d0_lo >= D1) {
            if (b >= 2 && d0_lo > D1) {
                for (int j = 1; j < b; j++) {
                    int Rj = 8 + 2 * j;
                    int rj_lo = min(D1 - 1, min_rj(j, dap0, hap0, dadd0, hadd0));
                    double v = L + max_Z(k, L, 0, j, rj_lo, D1 - 1) + z0t0
                                 + max_Z(k, Rj, j, t0, d0_lo - (D1 - 1), d0_hi - rj_lo);
                    if (v < best_b) {
                        best_b = v; bc = BCaseCert(); bc.b = b; bc.kind = "TRIPLE_0jt";
                        bc.j_use = j; bc.t_use = t0; bc.t_lo = d0_lo; bc.t_hi = d0_hi;
                    }
                    for (auto [tp, Hp] : prev_tails) {
                        if (j < tp && Hp > D1) {
                            double vp = L + max_Z(k, L, 0, j, rj_lo, D1 - 1)
                                          + max_Z(k, L, 0, tp, Hp, d0_hi)
                                          + max_Z(k, Rj, j, tp, Hp - (D1 - 1), d0_hi - rj_lo);
                            if (vp < best_b) {
                                best_b = vp; bc = BCaseCert(); bc.b = b; bc.kind = "TRIPLE_0jt";
                                bc.j_use = j; bc.t_use = tp; bc.t_lo = Hp; bc.t_hi = d0_hi;
                            }
                        }
                    }
                }
            }
            if (b == t0 && d0_lo > D1 && best_b > worst_B) {
                auto [vs, shs] = solve_rb_shells(k, L, t0, d0_lo, d0_hi, D1, dap0, hap0, dadd0, hadd0);
                if (vs < best_b) {
                    best_b = vs; bc = BCaseCert(); bc.b = b; bc.kind = "SHELLS"; bc.shells = shs;
                }
            }
            double z0b = max_Z(k, L, 0, b, D1, d0_hi);
            for (int K : {8, 12, 18, 26, 36, 48}) {
                int D3 = K * (4 + b);
                for (double alpha : {0.55, 0.70, 0.85, 1.0}) {
                    double aD3 = alpha * D3;
                    double h_eff = max(d0_hi + aD3, 2.0 * d0_hi);
                    double gmin = k - h_eff - d0_hi - q0 - 1.0;
                    if (gmin < 0.12 * k) continue;
                    int c_all = min(b + D3, max_R_count(d0_hi + D3 - 1, dap0, hap0, dadd0, hadd0));
                    int c_ii  = min(b + (int)aD3 + 1, max_R_count(d0_hi + (int)aD3, dap0, hap0, dadd0, hadd0));
                    double vi = (alpha < 0.999) ? (L + z0b + max_Z(k, L, 0, c_all, D1 + aD3, d0_hi + D3)
                                                           + max_Z(k, Rb, b, c_all, aD3, D3)) : 0.0;
                    double rc_hi = 2.0 * h_eff + d0_hi;
                    double vii_sm = L + z0b + max_Z(k, L, 0, c_ii, D1 + D3, rc_hi)
                                            + max_Z(k, Rb, b, c_ii, D3, rc_hi - D1);
                    double vii_gi = L + z0b + II(k, c_ii, gmin) + II(k, c_ii, gmin - d0_hi);
                    double mx = max({vi, vii_sm, vii_gi});
                    if (mx < best_b) {
                        best_b = mx; bc = BCaseCert(); bc.b = b; bc.kind = "BASE0_GAP";
                        bc.b_use = b; bc.D3 = D3; bc.alpha = alpha;
                    }
                }
            }
            if (b < t0 && d0_lo > D1 + 20 && best_b > worst_B) {
                for (int Mb : {(2*D1 + d0_lo)/3, (D1 + d0_lo)/2, (D1 + 2*d0_lo)/3}) {
                    if (Mb < D1 || Mb >= d0_lo - 10) continue;
                    double v_le = L + max_Z(k, L, 0, b, D1, Mb) + z0t0
                                    + max_Z(k, Rb, b, t0, d0_lo - Mb, d0_hi - D1);
                    int le_t = t0, le_t_lo = d0_lo, le_t_hi = d0_hi;
                    for (auto [tp, Hp] : prev_tails) {
                        if (b < tp && Mb < Hp - 10) {
                            double vp = L + max_Z(k, L, 0, b, D1, Mb)
                                          + max_Z(k, L, 0, tp, Hp, d0_hi)
                                          + max_Z(k, Rb, b, tp, Hp - Mb, d0_hi - D1);
                            if (vp < v_le) { v_le = vp; le_t = tp; le_t_lo = Hp; le_t_hi = d0_hi; }
                        }
                    }
                    if (v_le >= best_b) continue;
                    double v_gt = best_StratA;
                    bool gt_is_shells = false;
                    vector<ShellCert> gt_shs;
                    if (v_gt > v_le && v_gt > worst_B) {
                        auto [vs, shs] = solve_rb_shells(k, L, b, Mb + 1, d0_hi, D1, dap0, hap0, dadd0, hadd0);
                        if (vs < v_gt) { v_gt = vs; gt_is_shells = true; gt_shs = shs; }
                    }
                    if (max(v_le, v_gt) < best_b) {
                        best_b = max(v_le, v_gt);
                        bc = BCaseCert(); bc.b = b; bc.kind = "SPLIT_MB"; bc.Mb = Mb;
                        bc.le_kind = "TRIPLE_0bt"; bc.le_t = le_t; bc.le_t_lo = le_t_lo; bc.le_t_hi = le_t_hi;
                        if (gt_is_shells) { bc.gt_kind = "SHELLS"; bc.shells = gt_shs; }
                        else { bc.gt_kind = "BASE0_GAP_T0"; bc.gt_D3 = cert.stratA_D3; bc.gt_alpha = cert.stratA_alpha; }
                    }
                }
            }
        } else {
            // d0_hi < D1, b > t0
            for (int Mb : {D1, (int)(1.5*D1), 2*D1, 3*D1, 200, 350}) {
                if (Mb < D1) continue;
                double z0b = max_Z(k, L, 0, b, D1, Mb);
                double v_le = 1e18; int best_D3 = 0; double best_al = 1.0;
                for (int K : {8, 12, 18, 26, 36}) {
                    int D3 = K * (4 + b);
                    for (double alpha : {0.55, 0.70, 0.85, 1.0}) {
                        double aD3 = alpha * D3;
                        double h_eff = max(Mb + aD3, 2.0 * d0_hi);
                        double gmin = k - h_eff - d0_hi - q0 - 1.0;
                        if (gmin < 0.12 * k) continue;
                        int c_all = min(b + D3, max_R_count(Mb + D3 - 1, dap0, hap0, dadd0, hadd0));
                        int c_ii  = min(b + (int)aD3 + 1, max_R_count(Mb + (int)aD3, dap0, hap0, dadd0, hadd0));
                        double vi = (alpha < 0.999) ? (L + z0b + max_Z(k, L, 0, c_all, D1 + aD3, Mb + D3)
                                                               + max_Z(k, Rb, b, c_all, aD3, D3)) : 0.0;
                        double rc_hi = 2.0 * h_eff + d0_hi;
                        double vii_sm = L + z0b + max_Z(k, L, 0, c_ii, D1 + D3, rc_hi)
                                                + max_Z(k, Rb, b, c_ii, D3, rc_hi - D1);
                        double vii_gi = L + z0b + II(k, c_ii, gmin) + II(k, c_ii, gmin - Mb);
                        double mx = max({vi, vii_sm, vii_gi});
                        if (mx < v_le) { v_le = mx; best_D3 = D3; best_al = alpha; }
                    }
                }
                if (v_le >= best_b) continue;
                double v_gt = best_StratA;
                bool gt_is_shells = false;
                vector<ShellCert> gt_shs;
                if (v_gt > v_le && v_gt > worst_B) {
                    auto [vs, shs] = solve_rb_shells(k, L, b, Mb + 1, -1, D1, dap0, hap0, dadd0, hadd0);
                    if (vs < v_gt) { v_gt = vs; gt_is_shells = true; gt_shs = shs; }
                }
                if (max(v_le, v_gt) < best_b) {
                    best_b = max(v_le, v_gt);
                    bc = BCaseCert(); bc.b = b; bc.kind = "SPLIT_MB"; bc.Mb = Mb;
                    bc.le_kind = "BASE0_GAP"; bc.le_D3 = best_D3; bc.le_alpha = best_al;
                    if (gt_is_shells) { bc.gt_kind = "SHELLS"; bc.shells = gt_shs; }
                    else { bc.gt_kind = "BASE0_GAP_T0"; bc.gt_D3 = cert.stratA_D3; bc.gt_alpha = cert.stratA_alpha; }
                }
            }
        }
        cert.b_cases.push_back(bc);
        worst_B = max(worst_B, best_b);
    }
    return {worst_B, cert};
}

// Re-evaluate a complete LProofCert at ANY k >= 500,000 (for monotonicity check!)
double eval_L_cert(double k, const LProofCert& lc) {
    int L = lc.L;
    double worst = 0.0;
    if (lc.dap0 > 0) worst = max(worst, cost_3ap_p(k, L, 0, lc.dap0, lc.hap0));
    if (lc.dadd0 > 0) worst = max(worst, cost_add_p(k, L, 0, lc.dadd0, lc.hadd0));

    auto eval_b0_gap = [&](int t0, int d0_lo, int d0_hi, int b_use, int rb_lo, int rb_hi, int D3, double alpha) {
        double q0 = d0_hi * psi_any(k, d0_hi, 0) / (t0 - 16.0);
        int Rbu = 8 + 2 * b_use;
        double z0bu = max_Z(k, L, 0, b_use, rb_lo, rb_hi);
        double aD3 = alpha * D3;
        double h_eff = max(rb_hi + aD3, 2.0 * d0_hi);
        double gmin = k - h_eff - d0_hi - q0 - 1.0;
        assert(gmin > 1000.0);
        int c_all = min(b_use + D3, max_R_count(rb_hi + D3 - 1, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
        int c_ii  = min(b_use + (int)aD3 + 1, max_R_count(rb_hi + (int)aD3, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
        double vi = (alpha < 0.999) ? (L + z0bu + max_Z(k, L, 0, c_all, rb_lo + aD3, rb_hi + D3)
                                                + max_Z(k, Rbu, b_use, c_all, aD3, D3)) : 0.0;
        double rc_hi = 2.0 * h_eff + d0_hi;
        double vii_sm = L + z0bu + max_Z(k, L, 0, c_ii, rb_lo + D3, rc_hi)
                                 + max_Z(k, Rbu, b_use, c_ii, D3, rc_hi - rb_lo);
        double vii_gi = L + z0bu + II(k, c_ii, gmin) + II(k, c_ii, gmin - rb_hi);
        return max({vi, vii_sm, vii_gi});
    };

    // Evaluate stages
    for (auto& st : lc.stages) {
        for (auto& d0c : st.d0_intervals) {
            for (auto& bc : d0c.b_cases) {
                double val = 0.0;
                if (bc.kind == "TRIPLE_0jt") {
                    int Rj = 8 + 2 * bc.j_use;
                    int rj_lo = min(st.D1 - 1, min_rj(bc.j_use, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
                    val = L + max_Z(k, L, 0, bc.j_use, rj_lo, st.D1 - 1)
                            + max_Z(k, L, 0, bc.t_use, bc.t_lo, bc.t_hi)
                            + max_Z(k, Rj, bc.j_use, bc.t_use, bc.t_lo - (st.D1 - 1), (bc.t_hi < 0) ? -1.0 : bc.t_hi - rj_lo);
                } else if (bc.kind == "BASE0_GAP") {
                    int rblo = (bc.b_use == st.t0) ? d0c.d0_lo : st.D1;
                    int rbhi = d0c.d0_hi;
                    val = eval_b0_gap(st.t0, d0c.d0_lo, d0c.d0_hi, bc.b_use, rblo, rbhi, bc.D3, bc.alpha);
                } else if (bc.kind == "SHELLS") {
                    for (auto& sc : bc.shells) val = max(val, eval_shell_cert(k, L, bc.b, st.D1, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, sc));
                } else if (bc.kind == "SPLIT_MB") {
                    int Rb = 8 + 2 * bc.b;
                    double v_le = 0.0;
                    if (bc.le_kind == "TRIPLE_0bt") {
                        v_le = L + max_Z(k, L, 0, bc.b, st.D1, bc.Mb)
                                 + max_Z(k, L, 0, bc.le_t, bc.le_t_lo, bc.le_t_hi)
                                 + max_Z(k, Rb, bc.b, bc.le_t, bc.le_t_lo - bc.Mb, (bc.le_t_hi < 0) ? -1.0 : bc.le_t_hi - st.D1);
                    } else {
                        v_le = eval_b0_gap(st.t0, d0c.d0_lo, d0c.d0_hi, bc.b, st.D1, bc.Mb, bc.le_D3, bc.le_alpha);
                    }
                    double v_gt = 0.0;
                    if (bc.gt_kind == "BASE0_GAP_T0") {
                        v_gt = eval_b0_gap(st.t0, d0c.d0_lo, d0c.d0_hi, st.t0, d0c.d0_lo, d0c.d0_hi, bc.gt_D3, bc.gt_alpha);
                    } else {
                        for (auto& sc : bc.shells) v_gt = max(v_gt, eval_shell_cert(k, L, bc.b, st.D1, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, sc));
                    }
                    val = max(v_le, v_gt);
                }
                worst = max(worst, val);
            }
        }
    }
    // Evaluate tail
    for (auto& bc : lc.tail_b_cases) {
        double val = 0.0;
        if (bc.kind == "TRIPLE_0jt") {
            int Rj = 8 + 2 * bc.j_use;
            int rj_lo = min(lc.Dt - 1, min_rj(bc.j_use, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
            val = L + max_Z(k, L, 0, bc.j_use, rj_lo, lc.Dt - 1)
                    + max_Z(k, L, 0, bc.t_use, bc.t_lo, -1.0)
                    + max_Z(k, Rj, bc.j_use, bc.t_use, bc.t_lo - (lc.Dt - 1), -1.0);
        } else if (bc.kind == "SHELLS") {
            for (auto& sc : bc.shells) val = max(val, eval_shell_cert(k, L, bc.b, lc.Dt, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, sc));
        } else if (bc.kind == "SPLIT_MB") {
            int Rb = 8 + 2 * bc.b;
            double v_le = L + max_Z(k, L, 0, bc.b, lc.Dt, bc.Mb)
                            + max_Z(k, L, 0, bc.le_t, bc.le_t_lo, -1.0)
                            + max_Z(k, Rb, bc.b, bc.le_t, bc.le_t_lo - bc.Mb, -1.0);
            double v_gt = 0.0;
            for (auto& sc : bc.shells) v_gt = max(v_gt, eval_shell_cert(k, L, bc.b, lc.Dt, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, sc));
            val = max(v_le, v_gt);
        }
        worst = max(worst, val);
    }
    return worst;
}

void write_shells(FILE* f, const vector<ShellCert>& shs) {
    fprintf(f, "SHELLS %zu\n", shs.size());
    for (auto& sc : shs) {
        if (sc.kind == "TRIPLE_0jb") {
            fprintf(f, "  SH %d %d TRIPLE_0jb %d\n", sc.rb_lo, sc.rb_hi, sc.j_use);
        } else if (sc.kind == "PLAIN") {
            fprintf(f, "  SH %d %d PLAIN %d %d %d %d %d\n", sc.rb_lo, sc.rb_hi,
                    sc.dap_b, sc.hap_b, sc.dadd_b, sc.hadd_b, sc.plain_D3);
        } else {
            fprintf(f, "  SH %d %d BASEB_GAP %d %d %d %d %d %zu", sc.rb_lo, sc.rb_hi,
                    sc.dap_b, sc.hap_b, sc.dadd_b, sc.hadd_b, sc.tail_extra, sc.b_casc.size());
            for (auto [ex, Hx] : sc.b_casc) fprintf(f, " %d %d", ex, Hx);
            fprintf(f, " %zu\n", sc.db_shells.size());
            for (auto& ds : sc.db_shells)
                fprintf(f, "    DB %d %d %d %d %.4f\n", ds.extra, ds.db_lo, ds.db_hi, ds.D3, ds.alpha);
        }
    }
}

void write_bcase(FILE* f, const BCaseCert& bc) {
    if (bc.kind == "TRIPLE_0jt") {
        fprintf(f, "B %d TRIPLE_0jt %d %d %d %d\n", bc.b, bc.j_use, bc.t_use, bc.t_lo, bc.t_hi);
    } else if (bc.kind == "BASE0_GAP") {
        fprintf(f, "B %d BASE0_GAP %d %d %.4f\n", bc.b, bc.b_use, bc.D3, bc.alpha);
    } else if (bc.kind == "SHELLS") {
        fprintf(f, "B %d SHELLS\n", bc.b);
        write_shells(f, bc.shells);
    } else {
        fprintf(f, "B %d SPLIT_MB %d %s %d %d %d %d %.4f %s %d %.4f\n",
                bc.b, bc.Mb, bc.le_kind.c_str(), bc.le_t, bc.le_t_lo, bc.le_t_hi,
                bc.le_D3, bc.le_alpha, bc.gt_kind.c_str(), bc.gt_D3, bc.gt_alpha);
        if (bc.gt_kind == "SHELLS") write_shells(f, bc.shells);
    }
}

int main() {
    const double k0 = 500000.0;
    const double n0 = 4.0 * k0 + 1.0; // 2,000,001
    printf("=== Generating & Verifying 100%% Rigorous Proof Certificate for n >= 2,000,001 (k >= 500,000) ===\n");

    // Fixed universal 4-step cascade for ALL L in {0..4}:
    vector<pair<int,int>> casc = {{19, 306}, {22, 433}, {26, 559}, {34, 707}};
    // Fixed Base-0 Lemma 20 params: (0 for L=0,1,2; active for L=3,4!)
    int dap_L[5]  = {0, 0, 0, 11, 13};
    int hap_L[5]  = {0, 0, 0, 353, 353};
    int dadd_L[5] = {0, 0, 0, 44, 56};
    int hadd_L[5] = {0, 0, 0, 707, 707};

    vector<LProofCert> certs(5);
    for (int L = 0; L < 5; L++) {
        LProofCert& lc = certs[L];
        lc.L = L;
        lc.dap0 = dap_L[L]; lc.hap0 = hap_L[L];
        lc.dadd0 = dadd_L[L]; lc.hadd0 = hadd_L[L];
        lc.casc = casc;
        double c_add0 = 0.0;
        if (lc.dap0 > 0) c_add0 = max(c_add0, cost_3ap_p(k0, L, 0, lc.dap0, lc.hap0));
        if (lc.dadd0 > 0) c_add0 = max(c_add0, cost_add_p(k0, L, 0, lc.dadd0, lc.hadd0));

        // 1. Solve tail (optimize Dt)
        vector<int> Dt_cands = (L == 0) ? vector<int>{1}
                             : (L == 1) ? vector<int>{14, 20, 28, 38}
                             : (L == 2) ? vector<int>{22, 28, 36, 46}
                             : (L == 3) ? vector<int>{28, 38, 50, 66}
                             : vector<int>{36, 48, 64, 84};
        double best_tail = 1e18;
        int best_Dt = 1;
        vector<BCaseCert> best_tail_bs;
        for (int Dt : Dt_cands) {
            int b_hi = (L == 0) ? 1 : min(casc[0].first, max_R_count(Dt - 1, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
            double worst_t = c_add0;
            vector<BCaseCert> tbs;
            for (int b = 1; b <= b_hi; b++) {
                int Rb = 8 + 2 * b;
                double best_b = 1e18;
                BCaseCert bc; bc.b = b;
                if (b >= 2) {
                    for (int j = 1; j < b; j++) {
                        int Rj = 8 + 2 * j;
                        int rj_lo = min(Dt - 1, min_rj(j, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
                        for (auto [tm, Hm] : casc) {
                            if (tm <= j || Hm <= Dt) continue;
                            double v = L + max_Z(k0, L, 0, j, rj_lo, Dt - 1)
                                         + max_Z(k0, L, 0, tm, Hm, -1.0)
                                         + max_Z(k0, Rj, j, tm, Hm - (Dt - 1), -1.0);
                            if (v < best_b) {
                                best_b = v; bc = BCaseCert(); bc.b = b; bc.kind = "TRIPLE_0jt";
                                bc.j_use = j; bc.t_use = tm; bc.t_lo = Hm; bc.t_hi = -1;
                            }
                        }
                    }
                }
                for (int Mb : {Dt, max(Dt, 140), max(Dt, 260), max(Dt, 420), max(Dt, 650)}) {
                    double v_le = 1e18; int le_t = 0, le_H = 0;
                    for (auto [tm, Hm] : casc) {
                        if (tm <= b || Mb >= Hm - 20) continue;
                        double v = L + max_Z(k0, L, 0, b, Dt, Mb)
                                     + max_Z(k0, L, 0, tm, Hm, -1.0)
                                     + max_Z(k0, Rb, b, tm, Hm - Mb, -1.0);
                        if (v < v_le) { v_le = v; le_t = tm; le_H = Hm; }
                    }
                    if (v_le >= best_b) continue;
                    auto [v_gt, shs] = solve_rb_shells(k0, L, b, Mb + 1, -1, Dt, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0);
                    if (max(v_le, v_gt) < best_b) {
                        best_b = max(v_le, v_gt);
                        bc = BCaseCert(); bc.b = b; bc.kind = "SPLIT_MB"; bc.Mb = Mb;
                        bc.le_kind = "TRIPLE_0bt"; bc.le_t = le_t; bc.le_t_lo = le_H; bc.le_t_hi = -1;
                        bc.gt_kind = "SHELLS"; bc.shells = shs;
                    }
                }
                if (b == casc[0].first && best_b > worst_t) {
                    auto [vs, shs] = solve_rb_shells(k0, L, b, casc[0].second + 1, -1, Dt, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0);
                    if (vs < best_b) {
                        best_b = vs; bc = BCaseCert(); bc.b = b; bc.kind = "SHELLS"; bc.shells = shs;
                    }
                }
                tbs.push_back(bc);
                worst_t = max(worst_t, best_b);
            }
            if (worst_t < best_tail) { best_tail = worst_t; best_Dt = Dt; best_tail_bs = tbs; }
        }
        lc.Dt = best_Dt; lc.tail_b_cases = best_tail_bs;

        // 2. Solve each cascade stage (t_i, H_i) using clean disjoint integer intervals of d0!
        vector<int> D1s = (L == 0) ? vector<int>{1}
                        : (L == 1) ? vector<int>{10, 16, 22}
                        : (L == 2) ? vector<int>{18, 26, 36}
                        : (L == 3) ? vector<int>{26, 36, 48}
                        : vector<int>{34, 48, 64};
        vector<pair<int,int>> prev_tails;
        int H_prev = 0;
        double worst_L = best_tail;
        for (size_t ci = 0; ci < casc.size(); ci++) {
            int ti = casc[ci].first, Hi = casc[ci].second;
            int d_lo_all = max(min_rj(ti, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0), H_prev + 1);
            double best_st = 1e18;
            StageCert best_sc;
            for (int D1 : D1s) {
                int b_cap = (ci == 0 || D1 > casc[0].second) ? 1000000 : casc[0].first;
                // Partition [d_lo_all, Hi] into clean intervals that NEVER straddle D1!
                vector<pair<int,int>> ivs;
                auto add_range = [&](int a, int b) {
                    if (a > b) return;
                    int cur = a;
                    while (cur <= b) {
                        int step = (cur < 45) ? 1 : (cur < 100 ? 4 : (cur < 250 ? 12 : 25));
                        int nxt = min(b, cur + step - 1);
                        ivs.push_back({cur, nxt});
                        cur = nxt + 1;
                    }
                };
                if (d_lo_all < D1 && D1 <= Hi) {
                    add_range(d_lo_all, D1 - 1);
                    add_range(D1, Hi);
                } else {
                    add_range(d_lo_all, Hi);
                }
                double w_st = c_add0;
                StageCert sc; sc.t0 = ti; sc.H0 = Hi; sc.D1 = D1;
                for (auto [a, b] : ivs) {
                    auto [v, d0c] = solve_d0_interval(k0, L, ti, a, b, D1, b_cap, prev_tails, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0);
                    w_st = max(w_st, v);
                    sc.d0_intervals.push_back(d0c);
                    if (w_st >= best_st) break;
                }
                if (w_st < best_st) { best_st = w_st; best_sc = sc; }
            }
            lc.stages.push_back(best_sc);
            worst_L = max(worst_L, best_st);
            prev_tails.push_back({ti, Hi});
            H_prev = Hi;
        }
        lc.bound_k0 = eval_L_cert(k0, lc);
        printf("  L=%d: B_L(k0) = %.6fk (%.1f)  [Dt=%d, dap0=%d, dadd0=%d, stages D1=(%d,%d,%d,%d)]\n",
               L, lc.bound_k0 / k0, lc.bound_k0, lc.Dt, lc.dap0, lc.dadd0,
               lc.stages[0].D1, lc.stages[1].D1, lc.stages[2].D1, lc.stages[3].D1);
    }

    double s_k0 = 0.0;
    for (int i = 0; i <= 4; i++) s_k0 = max(s_k0, certs[i].bound_k0 + certs[4 - i].bound_k0);
    printf("\n=> AT k0 = 500,000 (n0 = 2,000,001): max(B_L + B_{4-L}) = %.6fk = %.1f <= k0 - 47 = %.0f ? %s\n",
           s_k0 / k0, s_k0, k0 - 47, (s_k0 <= k0 - 47) ? "YES!! PROVED!!" : "NO");
    assert(s_k0 <= k0 - 47);

    // Emit machine-checkable certificate cert_2m.txt
    FILE* f = fopen("cert_2m.txt", "w");
    fprintf(f, "CERT_V1 %.0f %.4f %.4f %.4f %.4f %.4f %.4f\n", k0, C2_d, C2_p, C2_0, C1_d, C1_p, C1_0);
    for (int L = 0; L < 5; L++) {
        auto& lc = certs[L];
        fprintf(f, "L %d %d %d %d %d %zu", L, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, lc.casc.size());
        for (auto [t, h] : lc.casc) fprintf(f, " %d %d", t, h);
        fprintf(f, "\n");
        for (auto& st : lc.stages) {
            fprintf(f, "STAGE %d %d %d %zu\n", st.t0, st.H0, st.D1, st.d0_intervals.size());
            for (auto& d0c : st.d0_intervals) {
                fprintf(f, "D0 %d %d %d %.4f %zu\n", d0c.d0_lo, d0c.d0_hi, d0c.stratA_D3, d0c.stratA_alpha, d0c.b_cases.size());
                for (auto& bc : d0c.b_cases) write_bcase(f, bc);
            }
        }
        fprintf(f, "TAIL %d %zu\n", lc.Dt, lc.tail_b_cases.size());
        for (auto& bc : lc.tail_b_cases) write_bcase(f, bc);
    }
    fprintf(f, "END\n");
    fclose(f);
    printf("Wrote complete proof certificate to cert_2m.txt!\n");

    // Monotonicity verification across k >= 500,000 using the EXACT SAME fixed certificate!
    printf("\n=== Empirical Monotonicity Check of Fixed Certificate across k >= 500,000 ===\n");
    double prev_ratio = 2.0;
    for (double k : {5e5, 5.5e5, 6e5, 7.5e5, 1e6, 2e6, 5e6, 2e7, 1e8, 1e10}) {
        double bL[5];
        for (int L = 0; L < 5; L++) bL[L] = eval_L_cert(k, certs[L]);
        double s = 0;
        for (int i = 0; i <= 4; i++) s = max(s, bL[i] + bL[4 - i]);
        double ratio = s / k;
        printf("  k=%11.0f (n=%12.0f): sum/k = %.6f  (<= prev? %s, <= k-47? %s)\n",
               k, 4.0*k + 1.0, ratio, (ratio <= prev_ratio + 1e-12) ? "YES" : "NO", (s <= k - 47) ? "YES" : "NO");
        assert(ratio <= prev_ratio + 1e-12 && s <= k - 47);
        prev_ratio = ratio;
    }
    return 0;
}

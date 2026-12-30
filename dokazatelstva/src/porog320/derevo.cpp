// Строит дерево разбора для porog320.md. запуск: ./derevo k L 1 цель файл (k = 80000; цели: 0.37 0.435 0.485 0.54 0.59 для L = 0..4; до двух минут)
// Сделано из src/porog400/derevo.cpp: граница 0,0107n, теорема T3, пять ступеней. Проверяют дерево другие программы.
#define DAL 0.0107
#include <climits>
#include <array>
#include <set>
#include <map>
#include <tuple>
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
inline double I2(double k, int R, double d, int p) { return R * (2.0 * k / d + 1.0) + 2.0 * psi2(d, p) + d; }
inline double I1(double k, int R, double d, int p) { return R * (2.0 * k / d + 1.0) + 2.0 * psi1(d, p) + d; }
int LP = 0;
inline double II(double k, int q, double d) { return (2.0 * (4 + q) - LP) * (2.0 * k / d + 1.0); }


// ---- точные по расстоянию оценки: леммы 16', 17' с целыми e_A, e_B и лемма H ----
struct Otkl { double N; vector<array<double,2>> a1; vector<double> a2; double mA, m2; };   // допустимые наибольшие пары (e_A,e_B): alpha1A, alpha1B, alpha2
Otkl otkl(double k, int d) {
    Otkl o; o.N = 2.0 * k / d; double N = o.N, T = 2.0 * d * d + 2.0 * d; int e1 = (int)floor((d * (double)d + d) / (k - 1 + d));
    auto al1 = [&](int e) { return 2.0 + (e * N / d + 2.0 / d) / (1.0 - (double)e / d); };
    auto al2 = [&](int a, int b) { return 2.0 + 4.0 / d + (a + b) * (N + max(al1(a), al1(b))) / d; };
    auto dop = [&](int a, int b) { if (a > e1 || b > e1) return false; double mn = min(a, b), mx = max(a, b); return (a + b) * (2 * k - 2 + 2.0 * d) - 2 * mn * (mx * (N + 1) + d * al2(a, b) + 1) <= T; };
    if (N > 0) { o.a1.push_back({2 + 2.0 / d, 2 + 2.0 / d}); o.a2.push_back(2 + 4.0 / d); o.mA = 2 + 2.0 / d; o.m2 = 2 + 4.0 / d; return o; }
    o.mA = o.m2 = 0; for (int a = 0; a <= e1; a++) for (int b = 0; b <= e1; b++) if (dop(a, b) && !dop(a + 1, b) && !dop(a, b + 1)) { o.a1.push_back({al1(b), al1(a)}); o.a2.push_back(al2(a, b)); o.mA = max(o.mA, max(al1(a), al1(b))); o.m2 = max(o.m2, al2(a, b)); }
    return o;
}
double novW(double d, double p) { double al = 2 + 2 / d, a2 = 2 + 4 / d, c = a2 + 2 * al - 2, r = 0;
    for (int q = 1; q <= d; q++) { double P = 1 + (d - q) * a2; for (double v : {min(P, c * q), P}) r = max(r, 1.5 * P + v + 2.5 * (d - q) * (al - max(0.0, v - c * q) / d) + 1.5 * p + (4.5 + al / 2) * q); } return r; }
double perel(const Otkl& o, double d, double p, bool C) { return novW(d, p); }
double KP = 0; vector<Otkl> OT; map<int, vector<double>> TP, TC;
void podgP(double k) { if (KP == k) return; KP = k; int lim = (int)floor(DAL * (4 * k + 1)); OT.assign(lim + 1, Otkl()); for (int d = 1; d <= lim; d++) OT[d] = otkl(k, d); TP.clear(); TC.clear(); }
const vector<double>& tab(double k, int p, bool) { podgP(k); auto& t = TP[p]; const bool C = false; if (t.empty()) { t.assign(OT.size(), 0.0); for (size_t d = 1; d < OT.size(); d++) t[d] = perel(OT[d], d, p, C); } return t; }
double psi_any(double k, double d, int p) { const auto& t = tab(k, p, false); return t[min((int)ceil(d), (int)t.size() - 1)]; }
inline double psiC(double k, double d, int p) { return tab(k, p, true)[(int)d]; }
inline double nedA(double k, double d) { podgP(k); return d * OT[(int)d].mA; }
inline double izbD(double k, double d) { podgP(k); return d * OT[(int)d].m2; }
const int RM = 260; double CU[5][RM];
struct IniCU { IniCU() { for (int n = 0; n < RM; n++) CU[1][n] = n; for (int j = 2; j <= 4; j++) for (int n = 0; n < RM; n++) { CU[j][n] = CU[j-1][n]; for (int m = 1; m < n; m++) CU[j][n] = min(CU[j][n], CU[j-1][m] + (double)(n - m) / m); } } } iniCU;
inline double fU(int n, double Cx, double W) { if (n == 0) return 0; double r = 1e18; for (int j = 1; j <= 4; j++) r = min(r, CU[j][n] * Cx + j * W); return r; }
double cS_[5][260];
inline double kapH(double k, double d) { podgP(k); const Otkl& o = OT[(int)d]; return 2.0 * o.mA + 2.0 * o.m2 - 2.0 - min(2.0, min(o.mA, o.m2)); }
inline double dopH(double k, int R, double d, double p) { double Cx = 0.5 * nedA(k, d), W = izbD(k, d) + 1.0 + 1.5 * (nedA(k, d) + p), r = 0; double B = 2.0 * d + p + 2.0, kap = kapH(k, d);
    static map<int, double> memo; auto it = memo.find(R); double mx;
    if (it == memo.end()) { mx = 0; for (int a = 0; 2 * a <= R; a++) { int b = R - a; double best = 1e18; for (int j = (a ? 1 : 0); j <= (a ? 4 : 0); j++) for (int l = (b ? 1 : 0); l <= (b ? 4 : 0); l++) best = min(best, max(0.5 * ((a ? CU[j][a] : 0.0) + (b ? CU[l][b] : 0.0)), 1.5 * (j + l))); mx = max(mx, best); } memo[R] = mx; } else mx = it->second;
    for (int a = 0; 2 * a <= R; a++) r = max(r, fU(a, Cx, W) + fU(R - a, Cx, W));
    return min(r, mx * B + 3.0 * kap * R) + 3.0 * R; }
inline double IH(double k, int R, double d, int p) { return R * k / d + 2.0 * psiC(k, d, p) + d + dopH(k, R, d, p); }
inline double Iany(double k, int R, double d, int p) { return min(R * (2.0 * k / d + 1.0) + 2.0 * psi_any(k, d, p) + d, IH(k, R, d, p)); }
inline double IIH(double k, int R, int p, int q, int d) { static map<pair<double,int>,double> al; auto key=make_pair(k,d); auto it=al.find(key); double a; if(it==al.end()) a=al[key]=otkl(k,d).mA; else a=it->second;
    double N=2.0*k/d, h=min(N/2+a+2,N+1), nov=(2.0*(4+q)-R-LP)*h+R*(N+1); return min(nov,(2.0*(4+q)-LP)*(N+1)); }
struct Mas { double k; int lim, lim2; map<tuple<int,int,int>, vector<double>> J; map<pair<int,int>, vector<double>> I; vector<double> inv; };
Mas MM;
void podg(double k) { if (MM.k != k) { MM.k = k; MM.lim = (int)floor(DAL * (4.0 * k + 1.0)); MM.I.clear(); MM.J.clear(); MM.lim2=(int)floor(DAL*(4.0*k+1.0)); MM.inv.assign(MM.lim + 2, 0.0); for (int d = 1; d <= MM.lim + 1; d++) MM.inv[d] = 2.0 * k / d + 1.0; } }
vector<double> HD, ND;   // h и N0+1 для каждого расстояния (лемма 3)
__attribute__((optimize("O3","fast-math"))) static double naib(const double* I, const double* H, const double* N, double c1, double c2, double w, int lo, int e) { double b = 0; for (int d = lo; d <= e; d++) { double x = c1 * H[d] + c2 * N[d], y = w * N[d]; x = x < y ? x : y; x = x < I[d] ? x : I[d]; b = b > x ? b : x; } return b; }
double max_Z(double k, int R, int p, int q, double d_lo, double d_hi) {
    if (d_lo < 1) return 1e18;
    podg(k); int lo = (int)floor(d_lo), hi = d_hi < 0 ? INT_MAX : (int)ceil(d_hi); double w = 2.0 * (4 + q) - LP, best = 0.0;
    if (lo > MM.lim2) return w * (2.0 * k / lo + 1.0);
    static double hk = 0; if (hk != k) { hk = k; HD.assign(MM.lim2 + 2, 0); ND = HD; for (int d = 1; d <= MM.lim2; d++) { double N = 2.0 * k / d; ND[d] = N + 1; HD[d] = min(N / 2 + otkl(k, d).mA + 2, N + 1); } }
    auto& I = MM.I[{R, p}]; if (I.empty()) { I.assign(MM.lim + 2, 0.0); for (int d = 1; d <= MM.lim; d++) I[d] = Iany(k, R, d, p); }
    if (hi > MM.lim2) best = w * (2.0 * k / (MM.lim2 + 1) + 1.0);
    return max(best, naib(I.data(), HD.data(), ND.data(), 2.0 * (4 + q) - R - LP, R, w, lo, min(hi, MM.lim2)));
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


// три строки подряд запрещены на [0, M3cur] (теорема T3); -1: запрета нет
int M3cur = -1;
int max_R_count_T3(int M, int D_ap, int H_ap, int D_add, int H_add, int M3_max = -1) {
    if (M < 0) return 0;
    int b1 = max_no_3ap(M, D_ap, H_ap);
    if (M3_max >= 2) {
        if (M <= M3_max) {
            b1 = min(b1, (2 * M + 4) / 3);
        } else {
            // On [0, L3] where L3 = min(M3_max, D_ap > 0 ? D_ap - 1 : M3_max), no 3 consecutive => lose >= (L3 + 1)/3!
            int L3 = (D_ap > 0) ? min(M3_max, D_ap - 1) : M3_max;
            if (L3 >= 2) b1 = min(b1, max_no_3ap(M, D_ap, H_ap) - (L3 + 1) / 3);
        }
    }
    if (D_add > 0 && M >= D_add) {
        int M2 = min(M, H_add);
        int pref = max_R_count_T3(D_add - 1, D_ap, H_ap, 0, 0, M3_max);
        int sf = pref + (M2 + 1) / 2 + max(0, M - M2);
        b1 = min(b1, sf);
    }
    return b1;
}

int min_rj_T3(int j, int D_ap, int H_ap, int D_add, int H_add, int M3_max = -1) {
    int lo = j, hi = 2 * j + 10;
    while (max_R_count_T3(hi, D_ap, H_ap, D_add, H_add, M3_max) < j + 1) hi *= 2;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (max_R_count_T3(mid, D_ap, H_ap, D_add, H_add, M3_max) >= j + 1) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

double one_3ap(double k, int R, double d, int p) {
    double st = R * (2.0 * k / d + 1.0) + 2.0 * psi_any(k, d, p) + 2.0 * psi_any(k, 2.0 * d, p) + 2.0 * d;
    double nv = 1.5 * R * k / d + 2.0 * psiC(k, d, p) + 2.0 * psiC(k, 2.0 * d, p) + 2.0 * d + dopH(k, R, d, p) + dopH(k, R, 2.0 * d, p) + 5.0 * R;
    return min(st, nv);
}
double one_add(double k, int R, double d1, double d2, int p) {
    double d3 = d1 + d2, st = R * (2.0 * k / d1 + 4.0 * k / d2 + 2.0 * k / d3 + 4.0) + 2.0 * (psi_any(k, d1, p) + psi_any(k, d2, p) + psi_any(k, d3, p)) + 2.0 * d3;
    double nv = R * (k / d1 + k / d2 + k / d3) + 2.0 * (psiC(k, d1, p) + psiC(k, d2, p) + psiC(k, d3, p)) + 2.0 * d3 + dopH(k, R, d1, p) + dopH(k, R, d2, p) + dopH(k, R, d3, p) + 9.0 * R;
    return min(st, nv);
}
double cost_3ap_p(double k, int Rp, int p, int D_ap, int H_ap) {
    if (D_ap <= 0 || H_ap < D_ap || 2 * H_ap > DAL * (4.0 * k + 1.0)) return 1e18;
    double r = 0; for (int d = D_ap; d <= H_ap; d++) r = max(r, one_3ap(k, Rp, d, p)); return r;
}
double cost_add_p(double k, int Rp, int p, int D_add, int H_add) {
    if (H_add > DAL * (4.0 * k + 1.0) || H_add < 2 * D_add || D_add <= 0) return 1e18;
    static map<tuple<double,int,int,int,int>, double> mem; auto key = make_tuple(k, Rp, p, D_add, H_add); auto it = mem.find(key); if (it != mem.end()) return it->second;
    double r = 0; for (int a = D_add; 2 * a <= H_add; a++) for (int b = a; a + b <= H_add; b++) r = max(r, one_add(k, Rp, a, b, p)); return mem[key] = r;
}
int naiti_ap(double k, int R, int p, int H, double cel) { int D = 0; for (int d = H; d >= 1; d--) { if (one_3ap(k, R, d, p) > cel) break; D = d; } return D; }   // наименьшее D с ценой <= cel на [D,H]
int naiti_add(double k, int R, int p, int D0, int H, double cel) { int lo = max(1, D0), hi = H / 2; if (cost_add_p(k, R, p, hi, H) > cel) return 0; while (lo < hi) { int m = (lo + hi) / 2; if (cost_add_p(k, R, p, m, H) <= cel) hi = m; else lo = m + 1; } return lo; }
int GLUB_dummy = 0; double CEL[5] = {0.35, 0.43, 0.495, 0.55, 0.615}; int ONLY = -1, FIL = 0;

int GZ = 1;   // 1: лемма G*, 0: лемма G с минус L
inline int dG(int b, int L) { if (!GZ) return 17 + 4 * b - 2 * L; return b >= 2 * L + 3 ? 16 + 2 * b - 3 * L : max(16 + 2 * b - 3 * L, 17 + 4 * b - 2 * L); }
inline double dst(double db, int b, int L, int Dp) { return GZ && b >= 2 * L + 3 ? min(db, (double)max(1, Dp - 1)) : db; }
inline double d0G(int L) { return GZ ? (L <= 2 ? 8.0 : L == 3 ? 7.0 : 9.0) : (L == 4 ? 9.0 : 16.0 - 2.0 * L); }
double max_H_psi1(double k, int p, double denom, double q_frac = 0.74) { const auto& t = tab(k, p, false); static double HC = getenv("HC") ? atof(getenv("HC")) : 0.0039; const size_t top = min(t.size(), (size_t)floor(HC * (4 * k + 1)) + 1); int H = 1; for (size_t d = 1; d < top; d++) if (d * t[d] <= q_frac * k * denom) H = d; else break; return H; }
double max_H_psi2(double k, int p, double denom, double q_frac = 0.74) { return min(ds_of(k), max_H_psi1(k, p, denom, q_frac)); }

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
    int M3 = -1;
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
    int Rb = 8 + 2 * b - LP;
    double rb_a = sc.rb_lo, rb_b = sc.rb_hi;
    double z0b = max_Z(k, L, 0, b, rb_a, rb_b);
    if (sc.kind == "TRIPLE_0jb") {
        int j = sc.j_use, Rj = 8 + 2 * j - LP;
        int rj_lo = min(D_prev - 1, min_rj_T3(j, dap0, hap0, dadd0, hadd0, M3cur));
        return L + max_Z(k, L, 0, j, rj_lo, D_prev - 1) + z0b
                 + max_Z(k, Rj, j, b, rb_a - (D_prev - 1), (rb_b < 0) ? -1.0 : rb_b - rj_lo);
    }
    double c_add_b = 0.0;
    if (sc.dap_b > 0) c_add_b = max(c_add_b, cost_3ap_p(k, Rb, b, sc.dap_b, sc.hap_b));
    if (sc.dadd_b > 0) c_add_b = max(c_add_b, cost_add_p(k, Rb, b, sc.dadd_b, sc.hadd_b));
    auto c_bound = [&](int M) -> int {
        int cb = b + max_R_count(M, sc.dap_b, sc.hap_b, sc.dadd_b, sc.hadd_b) - 1;
        if (rb_b >= 0 && (dap0 > 0 || dadd0 > 0))
            cb = min(cb, max_R_count_T3((int)rb_b + M, dap0, hap0, dadd0, hadd0, M3cur) - 1);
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
    int tbx_tail = dG(b,L) + sc.tail_extra;
    int Hx_tail = 0;
    for (auto [ex, Hx] : sc.b_casc) if (ex == sc.tail_extra) Hx_tail = Hx;
    worst = max(worst, L + z0b + max_Z(k, L, 0, b + tbx_tail, rb_a + Hx_tail, -1.0)
                               + max_Z(k, Rb, b, b + tbx_tail, Hx_tail, -1.0));
    for (auto& ds_c : sc.db_shells) {
        int tb = dG(b,L) + ds_c.extra, c_t = b + tb;
        double db_lo = ds_c.db_lo, db_hi = ds_c.db_hi;
        if (ds_c.D3 == 0) {
            worst = max(worst, L + z0b + max_Z(k, L, 0, c_t, rb_a + db_lo, (rb_b < 0) ? -1.0 : rb_b + db_hi)
                                       + max_Z(k, Rb, b, c_t, db_lo, db_hi));
        } else {
            double qb = db_hi * psi_any(k, db_hi, b) / (double)ds_c.extra;
            int D3 = ds_c.D3;
            double aD3 = ds_c.alpha * D3;
            double h_eff = max(aD3, 2.0 * db_hi);
            double gmin = k - h_eff - dst(db_hi,b,L,D_prev) - qb - 1.0;
            assert(gmin > 1000.0);
            int c_i = c_bound(D3 - 1), c_ii = c_bound((int)aD3) + 1;
            double vi = (ds_c.alpha < 0.999) ? (L + z0b + max_Z(k, L, 0, c_i, rb_a + aD3, (rb_b < 0) ? -1.0 : rb_b + D3)
                                                        + max_Z(k, Rb, b, c_i, aD3, D3)) : 0.0;
            double dbc_hi = 2.0 * h_eff + dst(db_hi,b,L,D_prev);
            double vii_sm = L + z0b + max_Z(k, L, 0, c_ii, rb_a + D3, (rb_b < 0) ? -1.0 : rb_b + dbc_hi)
                                    + max_Z(k, Rb, b, c_ii, D3, dbc_hi);
            double vii_gi = L + z0b + II(k, c_ii, rb_a + gmin) + II(k, c_ii, gmin);
            worst = max(worst, max({vi, vii_sm, vii_gi}));
        }
    }
    return worst;
}

int GMAX = 5; int GLUB = 0;
// Build optimal ShellCert for ONE integer shell [rb_a, rb_b] (rb_b = -1 means +inf)
pair<double, ShellCert> solve_one_shell(double k, int L, int b, int rb_a, int rb_b, int D_prev,
                                        int dap0, int hap0, int dadd0, int hadd0) {
    double ds = ds_of(k);
    int Rb = 8 + 2 * b - LP;
    double z0b = max_Z(k, L, 0, b, rb_a, rb_b);
    double best = 1e18;
    ShellCert best_cert;
    best_cert.rb_lo = rb_a; best_cert.rb_hi = rb_b;

    if (b >= 2 && rb_a > D_prev) {
        for (int j = 1; j < b; j++) {
            int Rj = 8 + 2 * j - LP;
            int rj_lo = min(D_prev - 1, min_rj_T3(j, dap0, hap0, dadd0, hadd0, M3cur));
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
    for (double cel : {CEL[L] - 0.04, CEL[L]}) {
        int dap_b = naiti_ap(k, Rb, b, Hap, cel * k); if (!dap_b) continue;
        double c1 = cost_3ap_p(k, Rb, b, dap_b, Hap); if (c1 < best) opts.push_back({dap_b, Hap, 0, 0, c1});
        for (int Hadd : {(int)ds, min((int)(DAL*(4*k+1)), (int)(1.5*ds))}) { int da = naiti_add(k, Rb, b, dap_b, Hadd, cel * k); if (da) { double c2 = max(c1, cost_add_p(k, Rb, b, da, Hadd)); if (c2 < best) opts.push_back({dap_b, Hap, da, Hadd, c2}); } }
    }

    for (auto [dap_b, hap_b, dadd_b, hadd_b, c_add_b] : opts) {
        if (c_add_b >= best) continue;
        auto c_bound = [&](int M) -> int {
            int cb = b + max_R_count(M, dap_b, hap_b, dadd_b, hadd_b) - 1;
            if (rb_b >= 0 && (dap0 > 0 || dadd0 > 0))
                cb = min(cb, max_R_count_T3(rb_b + M, dap0, hap0, dadd0, hadd0, M3cur) - 1);
            return cb;
        };
        for (int K : {6, 8, 10, 12, 15, 20, 26, 32, 40, 48}) {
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
            int tb = dG(b,L) + extra, c_t = b + tb;
            if (db_start > db_end) return 0.0;
            vector<pair<int,int>> och;
            { int cur = db_start; while (cur <= db_end) { int nx = min(db_end, (int)ceil(cur * 1.20 + 6.0)); och.push_back({cur, nx}); cur = nx + 1; } }
            reverse(och.begin(), och.end());
            double worst_sh = 0.0;
            static const vector<int> K0 = {8, 11, 14, 18, 23, 29, 36, 45, 56, 70}, K1 = {5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 19, 21, 24, 27, 30, 34, 38, 43, 49, 56, 65, 78}; static const vector<double> A0 = {0.50, 0.60, 0.70, 0.80, 0.90, 1.0}, A1 = {0.35, 0.42, 0.50, 0.56, 0.62, 0.68, 0.74, 0.80, 0.86, 0.92, 1.0};
            while (!och.empty()) {
                auto [db_lo, db_hi] = och.back(); och.pop_back();
                double qb = db_hi * psi_any(k, db_hi, b) / (double)extra;
                double v1 = L + z0b + max_Z(k, L, 0, c_t, rb_a + db_lo, (rb_b < 0) ? -1.0 : rb_b + db_hi)
                                    + max_Z(k, Rb, b, c_t, db_lo, db_hi);
                double v2 = v1;
                int chosen_D3 = 0; double chosen_alpha = 1.0;
                if (v2 > worst_sh && qb < 0.82 * k) {
                    for (int K : (GLUB ? K1 : K0)) {
                        int D3 = K * (4 + b);
                        for (double alpha : (GLUB ? A1 : A0)) {
                            double aD3 = alpha * D3;
                            double h_eff = max(aD3, 2.0 * db_hi);
                            double gmin = k - h_eff - dst(db_hi,b,L,D_prev) - qb - 1.0;
                            if (gmin < 0.12 * k) continue;
                            int c_i = c_bound(D3 - 1), c_ii = c_bound((int)aD3) + 1;
                            double vi = (alpha < 0.999) ? (L + z0b + max_Z(k, L, 0, c_i, rb_a + aD3, (rb_b < 0) ? -1.0 : rb_b + D3)
                                                                   + max_Z(k, Rb, b, c_i, aD3, D3)) : 0.0;
                            double dbc_hi = 2.0 * h_eff + dst(db_hi,b,L,D_prev);
                            double vii_sm = L + z0b + max_Z(k, L, 0, c_ii, rb_a + D3, (rb_b < 0) ? -1.0 : rb_b + dbc_hi)
                                                    + max_Z(k, Rb, b, c_ii, D3, dbc_hi);
                            double vii_gi = L + z0b + II(k, c_ii, rb_a + gmin) + II(k, c_ii, gmin);
                            double mx = max({vi, vii_sm, vii_gi});
                            if (mx < v2) { v2 = mx; chosen_D3 = D3; chosen_alpha = alpha; }
                        }
                    }
                }
                if (v2 > CEL[L] * k && v2 > c_add_b && GLUB && db_hi - db_lo >= max(2, db_lo / 40)) { int m = (db_lo + db_hi) / 2; och.push_back({m + 1, db_hi}); och.push_back({db_lo, m}); continue; }
                out.push_back({extra, db_lo, db_hi, chosen_D3, chosen_alpha});
                worst_sh = max(worst_sh, max(c_add_b, v2));
                if (worst_sh >= cur_best) return worst_sh;
            }
            return worst_sh;
        };

        auto Hf = [&](int e) { return (int)max(max_H_psi2(k, b, e), max_H_psi1(k, b, e)); };
        vector<vector<pair<int,int>>> b_cascs;
        for (auto& es : vector<vector<int>>{{1}, {2}, {3}, {4}, {6}, {10}, {16}, {24}, {40}, {65}, {1, 6}, {2, 12}, {1, 4, 16}, {4, 24}, {10, 65}, {24, 100}, {4, 10, 24, 65}, {7, 16, 36, 80, 160}}) {
            vector<pair<int,int>> bc; int pH = 0; bool ok = true;
            for (int e : es) { int H = Hf(e); if (H <= dG(b,L) + e + 5 || H <= pH + 5) { ok = false; break; } bc.push_back({e, H}); pH = H; }
            if (ok) b_cascs.push_back(bc);
        }

        for (auto& bc : b_cascs) {
            double tbest = 1e18; int best_ex = bc[0].first;
            for (auto [ex, Hx] : bc) {
                int tbx = dG(b,L) + ex;
                double vt = L + z0b + max_Z(k, L, 0, b + tbx, rb_a + Hx, -1.0)
                                    + max_Z(k, Rb, b, b + tbx, Hx, -1.0);
                if (vt < tbest) { tbest = vt; best_ex = ex; }
            }
            double w = max(c_add_b, tbest);
            if (w >= best) continue;
            vector<DbShellCert> dbs;
            int prev_H = 0;
            for (auto [ex, Hx] : bc) {
                int tbx = dG(b,L) + ex;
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

double drob(double k, int L, int b, int lo, int hi, int D_prev, int dap0, int hap0, int dadd0, int hadd0, int gl, vector<ShellCert>& res) {
    int st = GLUB; GLUB = gl; auto [v, sc] = solve_one_shell(k, L, b, lo, hi, D_prev, dap0, hap0, dadd0, hadd0); GLUB = st;
    if (v > CEL[L] * k && gl < GMAX && (hi < 0 || hi - lo >= 4)) {
        int m = hi < 0 ? (int)(lo * 1.35) + 1 : (lo + hi) / 2; vector<ShellCert> r2;
        double v2 = drob(k, L, b, lo, m, D_prev, dap0, hap0, dadd0, hadd0, gl + 1, r2);
        if (v2 < v || gl < 2) { v2 = max(v2, drob(k, L, b, m + 1, hi, D_prev, dap0, hap0, dadd0, hadd0, gl + 1, r2)); if (v2 < v - 1e-9) { for (auto& x : r2) res.push_back(x); return v2; } }
    }
    res.push_back(sc); return v;
}
pair<double, vector<ShellCert>> solve_rb_shells(double k, int L, int b, int rb_lo, int rb_hi, int D_prev, int dap0, int hap0, int dadd0, int hadd0) {
    double ds = ds_of(k); vector<ShellCert> res; double worst = 0.0;
    static map<tuple<int,int,int,int,int,int,int,int>, pair<double, vector<ShellCert>>> mem; auto key = make_tuple(L, b, rb_lo, rb_hi, D_prev, dap0, dadd0, M3cur); auto it = mem.find(key); if (it != mem.end()) return it->second;
    int cur = rb_lo, top = rb_hi < 0 ? (int)(10.0 * ds) : rb_hi;
    while (cur <= top) { int nx = min(top, (int)ceil(cur * 1.15 + 35.0)); worst = max(worst, drob(k, L, b, cur, nx, D_prev, dap0, hap0, dadd0, hadd0, 0, res)); cur = nx + 1; }
    if (rb_hi < 0) worst = max(worst, drob(k, L, b, cur, -1, D_prev, dap0, hap0, dadd0, hadd0, 0, res));
    return mem[key] = {worst, res};
}

// Solve ONE d0 interval [d0_lo, d0_hi] for stage (t0, D1)
double cost_T3(double k, int L, int t0, int lo, int hi, int M3) {
    if (M3 < 2) return 0; static map<tuple<int,int,int,int>, double> mem; auto key = make_tuple(t0, lo, hi, M3); auto it = mem.find(key); if (it != mem.end()) return it->second;
    double q0 = 0; for (int d = 1; d <= hi; d++) q0 = max(q0, d * psi_any(k, d, 0)); q0 /= t0 - d0G(L); double z0 = max_Z(k, L, 0, t0, lo, hi), worst = 0; auto Rb = [&](int p) { return p ? 8 + 2 * p - LP : L; };
    int lim = (int)floor(DAL * (4 * k + 1));
    for (int rp = 0; rp <= M3 - 2; rp++) for (int p = 0; p <= (2 * rp + 1) / 3; p++) { int X = Rb(p) + 2 * Rb(p + 1) + Rb(p + 2); double best = 1e18; int Ds = max(2 * hi + 1 - rp, 20);
        for (int D = Ds; D <= max(Ds, 200); D += 5) { int h = rp + D - 1; double gmin = k - h - hi - q0 - 1; if (h < 2 * hi || gmin <= 0.1 * k) continue; int dh = rp + 2 * D - 2 + hi; if (dh > lim) continue; double b1 = 0;
            for (int ps : {p, p + 1}) { int R = Rb(ps); for (int d = D - 1; d <= dh; d++) b1 = max(b1, R + d * (X + 2) / 2.0 + Iany(k, R, d, ps)); }
            best = min(best, max(b1, L + z0 + II(k, p + D, gmin) + II(k, p + D, gmin - hi))); }
        worst = max(worst, best); }
    return mem[key] = worst;
}
pair<double, StageD0IntervalCert> solve_d0_vnutr(double k, int L, int t0, int d0_lo, int d0_hi,
                                                    int D1, int b_cap, const vector<pair<int,int>>& prev_tails,
                                                    int dap0, int hap0, int dadd0, int hadd0) {
    StageD0IntervalCert cert;
    cert.d0_lo = d0_lo; cert.d0_hi = d0_hi;
    double q0 = d0_hi * psi_any(k, d0_hi, 0) / (t0 - d0G(L));
    int Rt0 = 8 + 2 * t0 - LP;
    double z0t0 = max_Z(k, L, 0, t0, d0_lo, d0_hi);

    // Strategy A: Base-0 Universal Gap Lemma with b' = t0
    double best_StratA = 1e18;
    for (int D3 : {140, 220, 340, 520, 800, 1200}) {
        for (double alpha : {0.55, 0.70, 0.85, 1.0}) {
            double aD3 = alpha * D3;
            double h_eff = max(d0_hi + aD3, 2.0 * d0_hi);
            double gmin = k - h_eff - d0_hi - q0 - 1.0;
            if (gmin < 0.12 * k) continue;
            int c_all = min(t0 + D3, max_R_count_T3(d0_hi + D3 - 1, dap0, hap0, dadd0, hadd0, M3cur));
            int c_ii  = min(t0 + (int)aD3 + 1, max_R_count_T3(d0_hi + (int)aD3, dap0, hap0, dadd0, hadd0, M3cur));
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

    int b_max_D1 = (L == 0) ? 1 : min(b_cap, max_R_count_T3(D1 - 1, dap0, hap0, dadd0, hadd0, M3cur));
    // Note: we ensure intervals [d0_lo, d0_hi] NEVER straddle D1 (either d0_hi < D1 or d0_lo >= D1)!
    assert(d0_hi < D1 || d0_lo >= D1);
    int b_lo = (d0_hi < D1) ? (t0 + 1) : 1;
    int b_hi = (d0_hi < D1) ? b_max_D1 : min(t0, b_max_D1);
    if (b_lo > b_hi) return {0.0, cert};

    double worst_B = 0.0;
    for (int b = b_lo; b <= b_hi; b++) {
        int Rb = 8 + 2 * b - LP;
        double best_b = best_StratA;
        BCaseCert bc;
        bc.b = b; bc.kind = "BASE0_GAP"; bc.b_use = t0; bc.D3 = cert.stratA_D3; bc.alpha = cert.stratA_alpha;

        if (d0_lo >= D1) {
            if (b >= 2 && d0_lo > D1) {
                for (int j = 1; j < b; j++) {
                    int Rj = 8 + 2 * j - LP;
                    int rj_lo = min(D1 - 1, min_rj_T3(j, dap0, hap0, dadd0, hadd0, M3cur));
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
                    int c_all = min(b + D3, max_R_count_T3(d0_hi + D3 - 1, dap0, hap0, dadd0, hadd0, M3cur));
                    int c_ii  = min(b + (int)aD3 + 1, max_R_count_T3(d0_hi + (int)aD3, dap0, hap0, dadd0, hadd0, M3cur));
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
                for (int Mb : {(5*D1 + d0_lo)/6, (2*D1 + d0_lo)/3, (D1 + d0_lo)/2, (D1 + 2*d0_lo)/3}) {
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
            for (int Mb : {D1, (int)(1.5*D1), 2*D1, 3*D1, 5*D1, 120, 200, 280, 350}) {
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
                        int c_all = min(b + D3, max_R_count_T3(Mb + D3 - 1, dap0, hap0, dadd0, hadd0, M3cur));
                        int c_ii  = min(b + (int)aD3 + 1, max_R_count_T3(Mb + (int)aD3, dap0, hap0, dadd0, hadd0, M3cur));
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

pair<double, StageD0IntervalCert> solve_d0_interval(double k, int L, int t0, int lo, int hi, int D1, int b_cap, const vector<pair<int,int>>& pt, int a0, int h0, int d0, int H0) {
    double best = 1e18; StageD0IntervalCert bc; vector<int> cand = {-1}; if (hi <= 60) { for (int M : {D1 - 1, hi}) if (M >= 2) cand.push_back(M); }
    for (int M3 : cand) { double c = cost_T3(k, L, t0, lo, hi, M3); if (c >= best) continue; StageD0IntervalCert ce; ce.d0_lo = lo; ce.d0_hi = hi; double v = c;
        if (M3 >= 2 && max_R_count_T3(hi, a0, h0, d0, H0, M3) < t0 + 1) { ce.stratA_D3 = 0; }
        else { M3cur = M3; auto r = solve_d0_vnutr(k, L, t0, lo, hi, D1, b_cap, pt, a0, h0, d0, H0); M3cur = -1; ce = r.second; v = max(v, r.first); }
        ce.M3 = M3; if (v < best) { best = v; bc = ce; } }
    return {best, bc};
}

// Re-evaluate a complete LProofCert at ANY k >= 500,000 (for monotonicity check!)
double eval_L_cert(double k, const LProofCert& lc) {
    int L = lc.L;
    double worst = 0.0;
    if (lc.dap0 > 0) worst = max(worst, cost_3ap_p(k, L, 0, lc.dap0, lc.hap0));
    if (lc.dadd0 > 0) worst = max(worst, cost_add_p(k, L, 0, lc.dadd0, lc.hadd0));

    auto eval_b0_gap = [&](int t0, int d0_lo, int d0_hi, int b_use, int rb_lo, int rb_hi, int D3, double alpha) {
        double q0 = d0_hi * psi_any(k, d0_hi, 0) / (t0 - d0G(L));
        int Rbu = 8 + 2 * b_use - LP;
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
                    int Rj = 8 + 2 * bc.j_use - LP;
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
                    int Rb = 8 + 2 * bc.b - LP;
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
            int Rj = 8 + 2 * bc.j_use - LP;
            int rj_lo = min(lc.Dt - 1, min_rj(bc.j_use, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
            val = L + max_Z(k, L, 0, bc.j_use, rj_lo, lc.Dt - 1)
                    + max_Z(k, L, 0, bc.t_use, bc.t_lo, -1.0)
                    + max_Z(k, Rj, bc.j_use, bc.t_use, bc.t_lo - (lc.Dt - 1), -1.0);
        } else if (bc.kind == "SHELLS") {
            for (auto& sc : bc.shells) val = max(val, eval_shell_cert(k, L, bc.b, lc.Dt, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, sc));
        } else if (bc.kind == "SPLIT_MB") {
            int Rb = 8 + 2 * bc.b - LP;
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

int main(int argc, char** argv) {
    const double k0 = atof(argv[1]); ONLY = atoi(argv[2]); FIL = atoi(argv[3]); LP = ONLY; if (getenv("GZ")) GZ = atoi(getenv("GZ")); if (argc > 4) CEL[ONLY] = atof(argv[4]); double DS = ds_of(k0);
    const double n0 = 4.0 * k0 + 1.0; // 2,000,001

    // Fixed universal 4-step cascade for ALL L in {0..4}:
    int dg = (int)d0G(ONLY); double KS = getenv("KS") ? atof(getenv("KS")) : 1; vector<pair<int,int>> casc = {{dg + 3, (int)(.45 * KS * DS)}, {dg + 6, (int)(.70 * KS * DS)}, {dg + 10, (int)(1.05 * KS * DS)}, {dg + 18, (int)(1.60 * KS * DS)}, {dg + 34, (int)(2.40 * KS * DS)}};
    // Fixed Base-0 Lemma 20 params: (0 for L=0,1,2; active for L=3,4!)
    int dap_L[5] = {0,0,0,0,0}, hap_L[5] = {0,0,0,0,0}, dadd_L[5] = {0,0,0,0,0}, hadd_L[5] = {0,0,0,0,0};
    if (FIL) for (int L = 0; L < 5; L++) { hap_L[L] = (int)DS; hadd_L[L] = (int)(2 * DS); dap_L[L] = naiti_ap(k0, L, 0, hap_L[L], CEL[L] * k0); dadd_L[L] = naiti_add(k0, L, 0, max(dap_L[L], 1), hadd_L[L], CEL[L] * k0); if (!dap_L[L]) hap_L[L] = 0; if (!dadd_L[L]) hadd_L[L] = 0; }
    vector<LProofCert> certs(5);
    for (int L = ONLY; L <= ONLY; L++) {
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
                             : (L == 1) ? vector<int>{6, 8, 10, 14, 20}
                             : (L == 2) ? vector<int>{9, 12, 16, 22, 28}
                             : (L == 3) ? vector<int>{12, 16, 22, 28, 38}
                             : vector<int>{15, 20, 27, 36, 48};
        double best_tail = 1e18;
        int best_Dt = 1;
        vector<BCaseCert> best_tail_bs;
        for (int Dt : Dt_cands) {
            int b_hi = (L == 0) ? 1 : min(casc[0].first, max_R_count(Dt - 1, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0));
            double worst_t = c_add0;
            vector<BCaseCert> tbs;
            for (int b = 1; b <= b_hi; b++) {
                int Rb = 8 + 2 * b - LP;
                double best_b = 1e18;
                BCaseCert bc; bc.b = b;
                if (b >= 2) {
                    for (int j = 1; j < b; j++) {
                        int Rj = 8 + 2 * j - LP;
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
                set<int> MBS = {Dt}; for (int z : {30, 45, 60, 80, 100, 120, 140, 165, 190, 220, 260, 300, 350, 420, 520, 650}) MBS.insert(max(Dt, z)); for (int Mb : MBS) {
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
                        : (L == 1) ? vector<int>{5, 7, 10, 16}
                        : (L == 2) ? vector<int>{9, 13, 18, 26}
                        : (L == 3) ? vector<int>{13, 18, 26, 36}
                        : vector<int>{17, 24, 34, 48};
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
        lc.bound_k0 = worst_L;
        printf("  L=%d: B_L(k0) = %.6fk (%.1f)  [Dt=%d, dap0=%d, dadd0=%d, stages D1=(%d,%d,%d,%d)]\n",
               L, lc.bound_k0 / k0, lc.bound_k0, lc.Dt, lc.dap0, lc.dadd0,
               lc.stages[0].D1, lc.stages[1].D1, lc.stages[2].D1, lc.stages[3].D1);
    }

    // Emit machine-checkable certificate cert_2m.txt
    FILE* f = fopen(argv[5], "w");
    fprintf(f, "CERT_V1 %.0f %.4f %.4f %.4f %.4f %.4f %.4f\n", k0, C2_d, C2_p, C2_0, C1_d, C1_p, C1_0);
    for (int L = ONLY; L <= ONLY; L++) {
        auto& lc = certs[L];
        fprintf(f, "L %d %d %d %d %d %zu", L, lc.dap0, lc.hap0, lc.dadd0, lc.hadd0, lc.casc.size());
        for (auto [t, h] : lc.casc) fprintf(f, " %d %d", t, h);
        fprintf(f, "\n");
        for (auto& st : lc.stages) {
            fprintf(f, "STAGE %d %d %d %zu\n", st.t0, st.H0, st.D1, st.d0_intervals.size());
            for (auto& d0c : st.d0_intervals) {
                fprintf(f, "D0 %d %d %d %.4f %zu %d\n", d0c.d0_lo, d0c.d0_hi, d0c.stratA_D3, d0c.stratA_alpha, d0c.b_cases.size(), d0c.M3);
                for (auto& bc : d0c.b_cases) write_bcase(f, bc);
            }
        }
        fprintf(f, "TAIL %d %zu\n", lc.Dt, lc.tail_b_cases.size());
        for (auto& bc : lc.tail_b_cases) write_bcase(f, bc);
    }
    fprintf(f, "END\n");
    fclose(f);
    return 0;
}

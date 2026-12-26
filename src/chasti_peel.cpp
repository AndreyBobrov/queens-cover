// Written by Gemini (Google) on 26 December 2026 at the request of the repository owner; checked and measured independently before it was added here.
// Three-stage center-focused random-subsampled peeling solver for half-turn queen-domination matching.
//
// Algorithm:
//   1. Hold back frac (~32%) of odd labels (Uh, Vh) selected via stratified random 1-of-2 sampling
//      in the central band around 0.805*k (balanced mod 4), and solve max-entropy (ocenka) with
//      block isolation (u in Uh) == (v in Vh). This reduces Stage-1 hard constraints from ~0.70*k
//      to ~0.20*k (e.g. 158 -> 45 on n=901).
//   2. Stage 1 (Um -> Vm): runs the fast Gumbel-swap engine (dvizhok_peel.h) with periodic basin
//      restarts / fresh splits so it never stays trapped in an infeasible soft-magnitude drift basin.
//   3. Residual filter: on each Stage-1 zero-violation hit, runs a 2-stage warm-started Sinkhorn/GIS
//      pre-filter (~0.5-1.5 ms) followed by block-Cholesky exact max-entropy (res < 0.0005, relative
//      gauge-invariant multiplier spread < max(50, 1.5 * root_spread), min_deg >= 1) to reject
//      infeasible or degenerate-face leaves.
//   4. Stage 2a (Uh -> Vh): solves the small central odd residual (~38-56 pairs) at elevated
//      temperature (T2a ~ 0.72) with an exact targeted depth-1/depth-2 finisher (catching 1-swaps,
//      2-swaps, and 3-cycles from bad <= 2..4 that high-T Gumbel noise would otherwise skip).
//   5. Stage 2b (even labels): fills the exact remaining residual, typically in < 0.05 s.
//
// Usage:
//   chasti_peel SEED SEC [FRAC=0.32 PMULT=2.0 T1=0(auto) ETA1=0.03 T2A=0.72 ETA2A=0.06
//                         ST2A=160000 RESTARTS2A=2 KAP1=0.2 SKIP=120 SK_THR=0.030]
#include "dvizhok_peel.h"
#include <map>
#include <set>
#include <array>

struct OcenkaOut {
    double lnN = -1e9, res = 1e9, max_spread = 0;
    vector<vector<char>> may;
    vector<vector<float>> pmat;
    vector<float> g, s_even, s_next;
};

static OcenkaOut run_ocenka(int k, int N, const vector<int>& U, const vector<int>& V,
                            const vector<int>& cap, const set<int>& UH, const set<int>& VH,
                            bool need_full = false) {
    OcenkaOut out;
    map<int, int> cu, cv;
    for (int x : U) cu[x]++;
    for (int x : V) cv[x]++;
    vector<double> t;
    map<int, int> iu, iv, im;
    for (auto& p : cu) { iu[p.first] = t.size(); t.push_back(p.second); }
    const int nU_c = t.size();
    for (auto& p : cv) { iv[p.first] = t.size(); t.push_back(p.second); }
    const int nUV_c = t.size();
    for (int m = 1; m <= k; m++) if (cap[m] > 0) { im[m] = t.size(); t.push_back(cap[m]); }
    const int R = t.size();

    vector<array<int, 4>> E;
    vector<pair<int, int>> Euv;
    E.reserve(U.size() * 64);
    Euv.reserve(U.size() * 64);

    bool isolate = !UH.empty();
    vector<int> deg(R, 0);
    for (auto& p : cu) for (auto& q : cv) {
        int u = p.first, v = q.first;
        if ((u ^ v) & 1) continue;
        if (isolate && (u & 1) && UH.count(u) != VH.count(v)) continue;
        int s = (u + v) >> 1, d = abs(u - v) >> 1;
        if (s < 1 || s > k || d < 1 || !cap[s] || !cap[d] || s == d) continue;
        int a0 = iu[u], a1 = iv[v], a2 = im[s], a3 = im[d];
        E.push_back({a0, a1, a2, a3});
        Euv.push_back({u, v});
        deg[a0]++; deg[a1]++; deg[a2]++; deg[a3]++;
    }
    for (int i = 0; i < R; i++) {
        if (deg[i] < (int)t[i]) { out.res = 99.0; return out; }
    }

    const int nE = E.size();
    vector<double> l(R, 0.0), g(R), H((size_t)R * R), x(R), pr(nE);
    double mu = 1e-6;
    for (int i = 0; i < nU_c; i++) l[i] = -3.0;

    auto dual = [&](const vector<double>& y) {
        double f = 0;
        for (int q = 0; q < nE; q++) {
            const auto& e = E[q];
            double z = y[e[0]] + y[e[1]] + y[e[2]] + y[e[3]];
            f += z > 30 ? z : log1p(exp(z));
        }
        for (int i = 0; i < R; i++) f -= y[i] * t[i] - 0.5 * mu * y[i] * y[i];
        return f;
    };
    // Exploit diagonal U-U block in Cholesky (H[j][0..j-1] == 0 for j < nU_c)
    auto chol = [&](vector<double>& A) -> double {
        double ld = 0;
        for (int j = 0; j < nU_c; j++) {
            double s = A[(size_t)j * R + j];
            if (s < 1e-12) s = 1e-12;
            double r = sqrt(s); A[(size_t)j * R + j] = r; ld += 2 * log(r);
            double inv_r = 1.0 / r;
            for (int i = nU_c; i < R; i++) A[(size_t)i * R + j] *= inv_r;
        }
        for (int j = nU_c; j < R; j++) {
            double* Aj = &A[(size_t)j * R]; double s = Aj[j];
            for (int q = 0; q < j; q++) s -= Aj[q] * Aj[q];
            if (s < 1e-12) s = 1e-12;
            double r = sqrt(s); Aj[j] = r; ld += 2 * log(r);
            double inv_r = 1.0 / r;
            for (int i = j + 1; i < R; i++) {
                double* Ai = &A[(size_t)i * R]; double w = Ai[j];
                for (int q = 0; q < j; q++) w -= Ai[q] * Aj[q];
                Ai[j] = w * inv_r;
            }
        }
        return ld;
    };

    double f = dual(l), ld = 0, res = 1e9;
    int max_it = need_full ? 60 : 50;
    double tol = need_full ? 1e-6 : 5e-5;
    for (int it = 0; it < max_it; it++) {
        fill(H.begin(), H.end(), 0.0);
        for (int i = 0; i < R; i++) g[i] = t[i] - mu * l[i];
        for (int q = 0; q < nE; q++) {
            const auto& e = E[q];
            double z = l[e[0]] + l[e[1]] + l[e[2]] + l[e[3]];
            double p = 1.0 / (1.0 + exp(-z)), w = p * (1.0 - p);
            pr[q] = p;
            g[e[0]] -= p; g[e[1]] -= p; g[e[2]] -= p; g[e[3]] -= p;
            for (int a = 0; a < 4; a++) {
                int ea = e[a]; double* Ha = &H[(size_t)ea * R];
                for (int b = 0; b < 4; b++) if (e[b] <= ea) Ha[e[b]] += w;
            }
        }
        res = 0; for (int i = 0; i < R; i++) res = max(res, fabs(g[i]));
        for (int i = 0; i < R; i++) H[(size_t)i * R + i] += mu;
        ld = chol(H);
        if (res < tol) break;
        for (int i = 0; i < nU_c; i++) x[i] = g[i] / H[(size_t)i * R + i];
        for (int i = nU_c; i < R; i++) {
            double s = g[i]; const double* Hi = &H[(size_t)i * R];
            for (int q = 0; q < i; q++) s -= Hi[q] * x[q];
            x[i] = s / Hi[i];
        }
        for (int i = R - 1; i >= 0; i--) {
            double s = x[i];
            for (int q = i + 1; q < R; q++) s -= H[(size_t)q * R + i] * x[q];
            x[i] = s / H[(size_t)i * R + i];
        }
        double sl = 0; for (int i = 0; i < R; i++) sl += g[i] * x[i];
        double st = 1.0; vector<double> y(R);
        for (;;) {
            for (int i = 0; i < R; i++) y[i] = l[i] + st * x[i];
            double nf = dual(y);
            if (nf <= f - 1e-4 * st * sl || st < 1e-9) { l = y; f = nf; break; }
            st *= 0.5;
        }
        if (sl < 1e-10) break;
    }

    double S = 0, mr = 0; vector<double> ax(R, 0.0);
    for (int q = 0; q < nE; q++) {
        double p = pr[q];
        if (p > 1e-300 && p < 1.0) S -= p * log(p) + (1.0 - p) * log1p(-p);
        for (int i : E[q]) ax[i] += p;
    }
    for (int i = 0; i < R; i++) mr = max(mr, fabs(ax[i] - t[i]));
    auto spread = [&](int a, int b) {
        if (a >= b) return 0.0;
        double mn = 1e18, mx = -1e18;
        for (int i = a; i < b; i++) { mn = min(mn, l[i]); mx = max(mx, l[i]); }
        return mx - mn;
    };
    out.max_spread = max({spread(0, nU_c), spread(nU_c, nUV_c), spread(nUV_c, R)});
    out.lnN = S - 0.5 * (ld + R * log(2 * M_PI));
    out.res = mr;
    if (!need_full && mr > 0.001) return out;

    out.may.assign(N + 1, vector<char>(N + 1, 0));
    if (need_full) out.pmat.assign(N + 1, vector<float>(N + 1, 0.0f));
    out.g.assign(N + 1, 0.0f);
    out.s_even.assign(N + 1, 0.0f);
    out.s_next.assign(N + 1, 0.0f);
    double mean_m = 0; int cnt_m = R - nUV_c;
    for (int i = nUV_c; i < R; i++) mean_m += l[i];
    if (cnt_m > 0) mean_m /= cnt_m;
    for (int m = 1; m <= k; m++) out.g[m] = im.count(m) ? (float)(l[im[m]] - mean_m) : 0.0f;
    for (int q = 0; q < nE; q++) {
        int u = Euv[q].first, v = Euv[q].second;
        if (need_full) out.pmat[u][v] = (float)pr[q];
        if (pr[q] > 0.001) out.may[u][v] = 1;
        int hi = (u + v) >> 1, lo = abs(u - v) >> 1;
        if ((u & 1) == 0) {
            out.s_even[hi] += (float)pr[q]; out.s_even[lo] += (float)pr[q];
            out.s_next[hi] += (float)pr[q]; out.s_next[lo] += (float)pr[q];
        } else if (isolate && UH.count(u)) {
            out.s_next[hi] += (float)pr[q]; out.s_next[lo] += (float)pr[q];
        }
    }
    return out;
}

static double sinkhorn2(int k, const vector<int>& U, const vector<int>& V, const vector<int>& cap,
                        const vector<vector<float>>& p0) {
    int nu = U.size(), nv = V.size();
    vector<int> e_u, e_v, e_s, e_d;
    vector<float> q;
    e_u.reserve(nu * 32); e_v.reserve(nu * 32); e_s.reserve(nu * 32); e_d.reserve(nu * 32); q.reserve(nu * 32);
    vector<float> su(nu, 0.f), sv(nv, 0.f), sm(k + 1, 0.f), sc_m(k + 1, 0.f);
    for (int i = 0; i < nu; i++) {
        int u = U[i];
        const float* p0u = p0[u].data();
        for (int j = 0; j < nv; j++) {
            int v = V[j];
            if ((u ^ v) & 1) continue;
            int s = (u + v) >> 1, d = abs(u - v) >> 1;
            if (s < 1 || s > k || d < 1 || !cap[s] || !cap[d] || s == d) continue;
            e_u.push_back(i); e_v.push_back(j); e_s.push_back(s); e_d.push_back(d);
            q.push_back(max(1e-4f, p0u[v]));
            su[i] += 1.0f; sv[j] += 1.0f; sm[s] += 1.0f; sm[d] += 1.0f;
        }
    }
    for (int i = 0; i < nu; i++) if (su[i] < 1.0f) return 99.0;
    for (int j = 0; j < nv; j++) if (sv[j] < 1.0f) return 99.0;
    for (int m = 1; m <= k; m++) if (cap[m] > 0 && sm[m] < cap[m]) return 99.0;
    const int nE = q.size();
    auto sweep = [&](int n_it) {
        for (int it = 0; it < n_it; it++) {
            fill(su.begin(), su.end(), 0.f);
            for (int e = 0; e < nE; e++) su[e_u[e]] += q[e];
            for (int i = 0; i < nu; i++) su[i] = 1.0f / max(su[i], 1e-30f);
            for (int e = 0; e < nE; e++) q[e] *= su[e_u[e]];

            fill(sv.begin(), sv.end(), 0.f);
            for (int e = 0; e < nE; e++) sv[e_v[e]] += q[e];
            for (int j = 0; j < nv; j++) sv[j] = 1.0f / max(sv[j], 1e-30f);
            for (int e = 0; e < nE; e++) q[e] *= sv[e_v[e]];

            fill(sm.begin(), sm.end(), 0.f);
            for (int e = 0; e < nE; e++) { float qe = q[e]; sm[e_s[e]] += qe; sm[e_d[e]] += qe; }
            for (int m = 1; m <= k; m++) sc_m[m] = cap[m] > 0 ? sqrtf((float)cap[m] / max(sm[m], 1e-30f)) : 0.0f;
            for (int e = 0; e < nE; e++) q[e] *= sc_m[e_s[e]] * sc_m[e_d[e]];
        }
        fill(su.begin(), su.end(), 0.f);
        fill(sv.begin(), sv.end(), 0.f);
        fill(sm.begin(), sm.end(), 0.f);
        for (int e = 0; e < nE; e++) { float qe = q[e]; su[e_u[e]] += qe; sv[e_v[e]] += qe; sm[e_s[e]] += qe; sm[e_d[e]] += qe; }
        float mx = 0.f;
        for (int i = 0; i < nu; i++) mx = max(mx, fabsf(su[i] - 1.0f));
        for (int j = 0; j < nv; j++) mx = max(mx, fabsf(sv[j] - 1.0f));
        for (int m = 1; m <= k; m++) if (cap[m] > 0) mx = max(mx, fabsf(sm[m] - (float)cap[m]));
        return mx;
    };
    float e1 = sweep(35);
    if (e1 > 0.12f) return e1;
    return sweep(140);
}

int main(int ac, char** av) {
    if (ac < 3) {
        fprintf(stderr, "usage: %s SEED SEC [FRAC PMULT T1 ETA1 T2A ETA2A ST2A RESTARTS2A KAP1 SKIP SK_THR]\n", av[0]);
        return 2;
    }
    uint64_t seed = strtoull(av[1], 0, 10);
    rg.seed(seed * 7919 + 13);
    mt19937_64 s_rng(seed * 2654435761ULL + 97);
    double lim        = atof(av[2]);
    double frac       = ac > 3  ? atof(av[3])  : 0.32;
    double pmult      = ac > 4  ? atof(av[4])  : 2.0;
    double T1         = ac > 5  ? atof(av[5])  : 0.0;
    double eta1       = ac > 6  ? atof(av[6])  : 0.03;
    double T2a        = ac > 7  ? atof(av[7])  : 0.72;
    double eta2a      = ac > 8  ? atof(av[8])  : 0.06;
    long st2a         = ac > 9  ? atol(av[9])  : 160000;
    int restarts2a    = ac > 10 ? atoi(av[10]) : 2;
    double kap1       = ac > 11 ? atof(av[11]) : 0.2;
    int skip_steps    = ac > 12 ? atoi(av[12]) : 120;
    double sk_thr     = ac > 13 ? atof(av[13]) : 0.030;

    int r; if (scanf("%d", &r) != 1) return 2;
    vector<int> u(r), v(r); int L = 0;
    for (int& x : u) { if (scanf("%d", &x) != 1) return 2; L = max(L, x); }
    for (int& x : v) { if (scanf("%d", &x) != 1) return 2; L = max(L, x); }
    int na = 0; if (scanf("%d", &na) != 1) return 2;
    const int k = r + na / 2, N = max(L, k);
    vector<int> cap(N + 1, 0); for (int m = 1; m <= k; m++) cap[m] = 2;
    for (int i = 0, x; i < na; i++) { if (scanf("%d", &x) != 1) return 2; cap[x]--; }
    int nc; if (scanf("%d", &nc) != 1) return 2;
    for (int i = 0, x, y; i < nc; i++) { if (scanf("%d %d", &x, &y) != 2) return 2; }
    vector<float> g_in(N + 1, 0), s_in(N + 1, 0);
    for (int m = 1; m <= k; m++) if (scanf("%f", &g_in[m]) != 1) return 2;
    for (int m = 1; m <= k; m++) if (scanf("%f", &s_in[m]) != 1) return 2;

    vector<int> pu[2], pv[2];
    for (int x : u) pu[x & 1].push_back(x);
    for (int x : v) pv[x & 1].push_back(x);
    if (pu[0].size() != pv[0].size()) { puts("BADPARITY"); return 2; }
    const int big = pu[1].size() >= pu[0].size(), sm = !big;
    vector<int> U1 = pu[big], V1 = pv[big];
    sort(U1.begin(), U1.end()); sort(V1.begin(), V1.end());

    auto t0 = chrono::steady_clock::now();
    auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };

    if (T1 <= 0) {
        int n_board = 4 * k + 1;
        T1 = min(0.50, max(0.39, 0.55 - (n_board - 400) * 0.0006));
    }

    int hh = (int)lrint(frac * U1.size());
    int center = (int)lrint(0.805 * k);
    auto by_c = [&](int a, int b) { return abs(a - center) < abs(b - center); };
    vector<int> Us = U1, Vs = V1;
    sort(Us.begin(), Us.end(), by_c); sort(Vs.begin(), Vs.end(), by_c);

    static const set<int> empty_set;
    const bool old_end = getenv("OLDEND"), more = getenv("MANY"); long end_inf = 0, end_fail = 0, found = 0;   // OLDEND: the former last step; MANY: go on after a solution
    vector<char> allh(N + 1, 1);
    vector<float> one(N + 1, 1.f);

    long tot_n1 = 0, tot_sk = 0, tot_feas = 0, tot_healthy = 0, tot_n2a = 0, tot_fin = 0;
    double tot_oc = 0, tot_t1 = 0, tot_tf = 0, tot_t2a = 0;
    int splits_tried = 0;

    while (el() < lim) {
        splits_tried++;
        double z_oc = el();
        vector<int> Uh, Vh, Um, Vm;
        set<int> UH, VH;
        OcenkaOut oc;
        for (int tr = 0; tr < 12; tr++) {
            int psz = min<int>(Us.size(), max(2 * hh, (int)lrint(pmult * hh)));
            vector<int> Up(Us.begin(), Us.begin() + psz), Vp(Vs.begin(), Vs.begin() + psz);
            sort(Up.begin(), Up.end()); sort(Vp.begin(), Vp.end());
            for (int m4t = 0; m4t < 20; m4t++) {
                Uh.clear(); Vh.clear();
                int c1u = 0, c1v = 0;
                for (int i = 0; i < hh; i++) {
                    int a = (int)((long long)i * psz / hh), b = (int)((long long)(i + 1) * psz / hh);
                    int xu = Up[a + (s_rng() % max(1, b - a))];
                    int xv = Vp[a + (s_rng() % max(1, b - a))];
                    Uh.push_back(xu); Vh.push_back(xv);
                    if ((xu & 3) == 1) c1u++;
                    if ((xv & 3) == 1) c1v++;
                }
                if (abs(c1u - c1v) <= 2) break;
            }
            UH.clear(); VH.clear(); UH.insert(Uh.begin(), Uh.end()); VH.insert(Vh.begin(), Vh.end());
            oc = run_ocenka(k, N, u, v, cap, UH, VH, true);
            if (oc.res < 0.0005) break;
        }
        tot_oc += el() - z_oc;
        if (oc.res >= 0.001 || el() >= lim) break;

        for (int x : U1) if (!UH.count(x)) Um.push_back(x);
        for (int x : V1) if (!VH.count(x)) Vm.push_back(x);

        vector<char> h1(N + 1, 1);
        vector<float> tau1(N + 1, 0), g1(N + 1, 0), kp1(N + 1, 1.f);
        int soft1 = 0;
        for (int m = 1; m <= k; m++) {
            if (oc.s_next[m] > 0.05f && cap[m] > 0) { h1[m] = 0; soft1++; }
            tau1[m] = cap[m] - (h1[m] ? 0 : oc.s_next[m]);
            g1[m] = max(-25.f, min(25.f, (float)(-.7 * T1 * oc.g[m])));
            if (!h1[m]) {
                double q = min<double>(oc.s_next[m], cap[m] - .02), vv = q * (1.0 - q / cap[m]);
                kp1[m] = min(2., kap1 / (2 * max(vv, .02)));
            }
        }

        vector<int> U_st2 = Uh; U_st2.insert(U_st2.end(), pu[sm].begin(), pu[sm].end());
        vector<int> V_st2 = Vh; V_st2.insert(V_st2.end(), pv[sm].begin(), pv[sm].end());

        Eng E; E.init(Um, Vm, N, cap, h1, tau1, g1, kp1, T1, eta1, &oc.may);
        double split_deadline = min(lim, el() + 14.0);
        double basin_start = el();
        int basin_hits_no_feas = 0, dead_basins = 0;
        double mark = el();

        for (;;) {
            if ((E.it & 255) == 0) {
                double now = el();
                if (now >= split_deadline) break;
                if (basin_hits_no_feas == 0 && now - basin_start > 5.0) {
                    dead_basins++;
                    if (dead_basins >= 2) break;
                    E.g = g1; fill(E.acc.begin(), E.acc.end(), 0.0); E.ns = 0;
                    E.restart();
                    basin_start = el(); mark = basin_start;
                }
            }
            E.step();
            if (E.bad) continue;
            if (el() >= split_deadline) break;
            tot_n1++;
            basin_hits_no_feas++;
            double z1 = el(); tot_t1 += z1 - mark;

            vector<int> rest1(N + 1, 0);
            for (int m = 1; m <= k; m++) rest1[m] = cap[m] - E.c[m];

            int extra_skip = 0;
            double se = sinkhorn2(k, U_st2, V_st2, rest1, oc.pmat);
            if (se < sk_thr) {
                tot_sk++;
                OcenkaOut sub_oc = run_ocenka(k, N, U_st2, V_st2, rest1, empty_set, empty_set, false);
                double zf = el(); tot_tf += zf - z1;

                if (sub_oc.res < 0.0005 && sub_oc.lnN > 10.0) {
                    tot_feas++;
                    basin_hits_no_feas = 0;
                    int min_deg = 999;
                    double sp_lim = max(50.0, 1.50 * oc.max_spread);
                    if (sub_oc.max_spread < sp_lim) {
                        for (int x : Uh) {
                            int d = 0; for (int y : Vh) if (sub_oc.may[x][y]) d++;
                            if (d < min_deg) min_deg = d;
                        }
                        for (int y : Vh) {
                            int d = 0; for (int x : Uh) if (sub_oc.may[x][y]) d++;
                            if (d < min_deg) min_deg = d;
                        }
                    }
                    if (sub_oc.max_spread < sp_lim && min_deg >= 1) {
                        tot_healthy++;
                        vector<char> h2a(N + 1, 1);
                        vector<float> t2a_v(N + 1, 0), kp2a(N + 1, 1.f);
                        for (int m = 1; m <= k; m++) {
                            if (sub_oc.s_even[m] > 0.05f && rest1[m] > 0) h2a[m] = 0;
                            t2a_v[m] = rest1[m] - (h2a[m] ? 0.0f : sub_oc.s_even[m]);
                            if (!h2a[m]) {
                                double q = min<double>(sub_oc.s_even[m], rest1[m] - .02), vv = q * (1.0 - q / rest1[m]);
                                kp2a[m] = min(2., 0.2 / (2 * max(vv, .02)));
                            }
                        }
                        static const double dT[4] = {0.0, -0.15, -0.25, +0.08};
                        int tries2a = 0;                                    // further attempts when only the even pairs failed
                        bool done_here = false;
                        for (int rt = 0; rt < restarts2a && !done_here && el() < lim; rt++) {
                            double Tr = max(0.35, T2a + dT[rt & 3]);
                            vector<float> g2a_v(N + 1, 0);
                            for (int m = 1; m <= k; m++) g2a_v[m] = max(-25.f, min(25.f, (float)(-.7 * Tr * sub_oc.g[m])));
                            Eng F1; F1.init(Uh, Vh, N, rest1, h2a, t2a_v, g2a_v, kp2a, Tr, eta2a, &sub_oc.may);
                            int fin_used = 0;
                            for (long q = 0; q < st2a && F1.bad; q++) {
                                if ((q & 1023) == 0 && el() >= lim) break;
                                F1.step();
                                if (F1.bad > 0 && F1.bad <= 4) {
                                    int dp = (F1.bad <= 2) ? 2 : 1;
                                    if (F1.try_finish_rec(dp)) {
                                        fin_used = 1; tot_fin++; break;
                                    }
                                }
                            }
                            if (!F1.bad) {
                                tot_n2a++;
                                vector<int> rest2(N + 1, 0);
                                vector<float> t2b_v(N + 1, 0), g2b_v(N + 1, 0);
                                bool ok = true;
                                for (int m = 1; m <= k; m++) {
                                    rest2[m] = rest1[m] - F1.c[m];
                                    if (rest2[m] < 0) ok = false;
                                    t2b_v[m] = (float)rest2[m];
                                    g2b_v[m] = max(-25.f, min(25.f, (float)(-.7 * 0.9 * sub_oc.g[m])));
                                }
                                if (ok) {
                                    // The even pairs get a fractional solution of their own (Gemini): an impossible rest is dropped at once, a possible one gets its own multipliers
                                    OcenkaOut last; if (!old_end) last = run_ocenka(k, N, pu[sm], pv[sm], rest2, empty_set, empty_set, false);
                                    if (!old_end && last.res >= 0.0005) { end_inf++; if (tries2a < 8) { tries2a++; rt--; } continue; }
                                    Eng F2;
                                    for (int e = 0; e < (old_end ? 1 : 3); e++) {
                                        const double Te = old_end ? 0.9 : e == 0 ? 0.60 : e == 1 ? 0.75 : 0.90;
                                        if (!old_end) for (int m = 1; m <= k; m++) g2b_v[m] = rest2[m] ? max(-25.f, min(25.f, (float)(-.5 * Te * last.g[m]))) : 0.f;
                                        F2 = Eng(); F2.init(pu[sm], pv[sm], N, rest2, allh, t2b_v, g2b_v, one, Te, 0.05, old_end ? &sub_oc.may : &last.may);
                                        for (long q = 0; q < (old_end ? 600000 : 200000) && F2.bad; q++) {
                                            if ((q & 1023) == 0 && el() >= lim) break;
                                            F2.step();
                                            if (F2.bad > 0 && F2.bad <= 2 && F2.try_finish_rec(1)) break;
                                        }
                                        if (!F2.bad) break;
                                    }
                                    if (F2.bad) { end_fail++; if (!old_end && tries2a < 8) { tries2a++; rt--; } }
                                    if (!F2.bad) {
                                        tot_t2a += el() - zf;
                                        printf("FOUND sec=%.2f spl=%d st1=%ld sk=%ld feas=%ld hlth=%ld fin=%d (oc=%.2fs t1=%.2fs tf=%.2fs t2a=%.2fs hard1=%d ln2=%.1f)\n",
                                               el(), splits_tried, tot_n1, tot_sk, tot_feas, tot_healthy, fin_used, tot_oc, tot_t1, tot_tf, tot_t2a, k - soft1, sub_oc.lnN);
                                        for (int i = 0; i < E.h; i++) printf("%d %d\n", E.X[i], E.Y[i]);
                                        for (int i = 0; i < F1.h; i++) printf("%d %d\n", F1.X[i], F1.Y[i]);
                                        for (int i = 0; i < F2.h; i++) printf("%d %d\n", F2.X[i], F2.Y[i]);
                                        puts(""); fflush(stdout); found++;
                                        if (!more) return 0;
                                        done_here = true;
                                    }
                                }
                            }
                        }
                        tot_t2a += el() - zf;
                        extra_skip = 400;
                    }
                }
            } else {
                tot_tf += el() - z1;
            }
            if (el() >= split_deadline) break;
            if (basin_hits_no_feas >= 40) {
                dead_basins++;
                if (dead_basins >= 2) break;
                E.g = g1; fill(E.acc.begin(), E.acc.end(), 0.0); E.ns = 0;
                E.restart();
                basin_hits_no_feas = 0;
                basin_start = el(); mark = basin_start;
                continue;
            }
            mark = el();
            int sk_n = skip_steps + extra_skip;
            for (int q = 0; q < sk_n; q++) {
                if ((q & 255) == 0 && el() >= split_deadline) break;
                E.step();
            }
        }
    }
    fprintf(stderr, "even pairs: impossible %ld, not found %ld, found %ld | ", end_inf, end_fail, found);
    fprintf(stderr, "fr=%.2f spl=%d oc=%.2fs | st1=%ld(t1=%.2fs) sk=%ld feas=%ld hlth=%ld(tf=%.2fs) st2a=%ld fin=%ld(t2a=%.2fs)\n",
            frac, splits_tried, tot_oc, tot_n1, tot_t1, tot_sk, tot_feas, tot_healthy, tot_tf, tot_n2a, tot_fin, tot_t2a);
    if (!found) printf("NONE\n");
    return found ? 0 : 1;
}

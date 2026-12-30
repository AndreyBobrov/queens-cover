// Empirical verifier for new lemmas:
//  - Sharper Lemma 17' ingredients (Extended Lemma 5 +0.5, G_tot, F(x,y) <= x_- + 1.5*y_-)
//  - Upgraded Fixed Lemma G (base p = 0..4, Gamma > 2h + d0, spoiled <= 2*(L_left+L_bot) <= 16+4p)
//  - Lemma 20 (3-term AP with exact +2*delta, general additive triple d1+d2=d3 with +2*d3)
// Tests on:
//  1) dannye/polnyj_33.txt, dannye/simm_41.txt, dannye/simm_61.txt (both '?' modes!)
//  2) Random coverings with g <= 4 at k = 40, 80, 150, 220 (including gap-rich families!)
#include <bits/stdc++.h>
using namespace std;
typedef vector<char> VC;

int O;
struct Cf { int k; vector<int> A, B; VC a, b, S, D; };
mt19937 rn;
map<string, array<double, 3>> st; // name -> {count, violations, max_ratio}
long prn = 0;

void chk(const char* nm, double fact, double bound, const Cf& c, string ex = "") {
    auto& t = st[nm];
    t[0]++;
    double r = (bound > 0) ? (fact / bound) : (fact > bound ? 9.0 : (fact > 0 ? 9.0 : 0.0));
    if (fact > bound + 1e-9) {
        t[1]++;
        if (prn++ < 15) {
            printf("VIOLATION %s: fact=%g > bound=%g k=%d %s\n", nm, fact, bound, c.k, ex.c_str());
        }
    }
    if (fact > 0 && r > t[2]) t[2] = r;
}

Cf refl(const Cf& c, int m) {
    Cf r = c;
    int Z = c.S.size();
    auto neg = [&](const VC& v) { VC w(Z, 0); for (int i = 0; i < Z; i++) w[Z - 1 - i] = v[i]; return w; };
    auto nl = [](vector<int> v) { for (int& x : v) x = -x; reverse(v.begin(), v.end()); return v; };
    if (m & 1) { r.A = nl(r.A); r.a = neg(r.a); swap(r.S, r.D); }
    if (m & 2) { r.B = nl(r.B); r.b = neg(r.b); VC s = r.S, d = r.D; r.S = neg(d); r.D = neg(s); }
    if (m & 4) { swap(r.A, r.B); swap(r.a, r.b); r.D = neg(r.D); }
    return r;
}

int cnt(const VC& v) { int s = 0; for (char x : v) s += x; return s; }

void test1(const Cf& c) {
    int k = c.k;
    const auto& A = c.A;
    const auto& B = c.B;
    int a1 = A[0], a2 = A.back(), b1 = B[0], b2 = B.back();
    int W = a2 - a1;
    int nS = cnt(c.S), nD = cnt(c.D);
    int g = nS + nD + 2 - (int)A.size() - (int)B.size();
    auto S = [&](int s) -> int { return (s + O >= 0 && s + O < (int)c.S.size()) ? (int)c.S[s + O] : 0; };
    auto D = [&](int d) -> int { return (d + O >= 0 && d + O < (int)c.D.size()) ? (int)c.D[d + O] : 0; };
    auto iA = [&](int x) -> int { return (x + O >= 0 && x + O < (int)c.a.size()) ? (int)c.a[x + O] : 0; };
    auto iB = [&](int y) -> int { return (y + O >= 0 && y + O < (int)c.b.size()) ? (int)c.b[y + O] : 0; };

    int nB = B.size();
    int mA = 0;
    for (int x = a1 + k + 1; x < a2 - k; x++) mA += iA(x);

    // 1. Test Sharper Lemma 17' ingredients (Extended Lemma 5 with +0.5, G_tot, F(x,y))
    for (int p = 0; p < min(4, nB - 3); p++) {
        int fp = B[p];
        // Extended Lemma 5 with +0.5 on full truncated rectangle
        int V_leb = 0;
        for (int d = -4 * k; d <= fp - a1; d++) V_leb += D(d);
        int nF = nB - p, gp = g + p;
        chk("ExtLemma5 (+0.5) full", V_leb, (nD + max(0, (int)A.size() - nF)) / 2.0 + gp + 0.5, c);

        // Test G_tot and ExtLemma5 mod delta
        for (int q = p + 1; q < min(nB - 1, p + 8); q++) {
            int fq = B[q], de = fq - fp;
            if (de < 2 || de >= k) continue;
            auto md = [&](int x) { return ((x % de) + de) % de; };
            vector<int> cA(de, 0), cBp(de, 0), cS(de, 0), cD(de, 0), mnA(de, 1e9), mnB(de, 1e9);
            for (int x : A) { cA[md(x)]++; mnA[md(x)] = min(mnA[md(x)], x); }
            for (int y : B) if (y >= fp) { cBp[md(y)]++; mnB[md(y)] = min(mnB[md(y)], y); }
            for (int s = -4 * k; s <= 4 * k; s++) { if (S(s)) cS[md(s)]++; if (D(s)) cD[md(s)]++; }
            int Gtot = 0, eA = 0, eB = 0;
            for (int i = 0; i < de; i++) { eA += !cA[i]; eB += !cBp[i]; }
            if (eA == 0 && eB == 0) {
                for (int i = 0; i < de; i++) for (int j = 0; j < de; j++)
                    Gtot += cS[md(i + j)] + cD[md(j - i)] + 2 - cA[i] - cBp[j];
                // Fact 2 for B' (|B'| = |B| - p): sum g_{ij} = 2*de^2 + de*(|S|+|D|-|A|-|B|+p) <= 2*de^2 + de*(2+p)
                chk("Fact2 Gtot (no-empty)", Gtot, 2.0 * de * de + de * (2.0 + p), c);
            }
            // Test ExtLemma5 (+0.5) on every non-empty pair (A_i, B'_j) with |A_i|>=2, |B'_j|>=2
            for (int i = 0; i < de; i++) if (cA[i] >= 2) {
                for (int j = 0; j < de; j++) if (cBp[j] >= 2) {
                    int l = md(j - i);
                    int v_le = 0;
                    for (int d = -4 * k; d <= mnB[j] - mnA[i]; d++) if (md(d) == l && D(d)) v_le++;
                    int gg = cS[md(i + j)] + cD[l] + 2 - cA[i] - cBp[j];
                    chk("ExtLemma5 (+0.5) mod delta", v_le, (cD[l] + max(0, cA[i] - cBp[j])) / 2.0 + gg + 0.5, c);
                }
            }
        }
    }

    // 2. Test Upgraded Fixed Lemma G (base p = 0..4)
    for (int p = 0; p <= min(4, nB - 5); p++) {
        int fp = B[p];
        auto ap = [&](int u) { return S(a1 + fp + u); };
        auto bp = [&](int u) { return D(fp - a1 - u); };
        auto rp = [&](int u) { return ap(u) + bp(u) - iA(a1 + u); };

        // Check bottom + open-left losses <= 2*(g + p)
        int Lbot = 0, Lleft = 0;
        for (int u = 0; u <= W; u++) Lbot += rp(u);
        for (int y = fp + 1; y < b2; y++) Lleft += S(a1 + y) + D(y - a1) - iB(y);
        chk("LemmaG: Lbot+Lleft <= 2(g+p)", Lbot + Lleft, 2 * (g + p), c);

        // Scan consecutive pairs (h, Gamma) in B' - fp
        vector<int> R;
        for (int j = p; j < nB; j++) R.push_back(B[j] - fp);
        for (size_t m = 3; m < R.size(); m++) {
            int rprev = R[m - 1], Gam = R[m];
            for (size_t t = 1; t < m; t++) {
                int d0 = R[t];
                // Universal Lemma G: h = max(rprev, 2*d0) does NOT need to be in R!
                int h = max(rprev, 2 * d0);
                if (Gam <= 2 * h + d0) continue;
                bool is_univ = (rprev < 2 * d0);
                // Compute REAL reflected overflow Psi_real on row fp with step d0
                vector<char> bad_cl(d0, 0);
                for (int u = 0; u <= W; u++) if (rp(u) > 0) bad_cl[u % d0] = 1;
                int psi_real = 0;
                for (int u = 0; u < W - k; u++) {
                    if (!bad_cl[u % d0]) {
                        if (ap(u) == 1 && bp(u - d0) == 0) psi_real++;
                    }
                }
                // Check Case 1 vs Case 2
                int v = -1;
                for (int u = h + 1; u < Gam - h && u <= W; u++) if (iA(a1 + u)) { v = u; break; }
                if (v >= 0) {
                    if ((int)t > 8 + 2 * p) {
                        chk(is_univ ? "UnivLemmaG(h=2d0) C1: v<=h+d0" : "LemmaG C1: v <= h + d0", v, h + d0, c);
                    }
                    if (v <= h + d0) {
                        int good = 0;
                        for (size_t ji = 0; ji < t; ji++) {
                            int i = R[ji];
                            int y = Gam + v - i;
                            int cl = y % d0;
                            if (bad_cl[cl]) continue;
                            bool ok_chain = true;
                            if (y < W - k) {
                                for (int u = y; u <= W; u += d0) {
                                    if (!(ap(u) == 1 && bp(u - d0) == 0 && iA(a1 + u))) {
                                        ok_chain = false;
                                        break;
                                    }
                                }
                            } else {
                                ok_chain = (ap(y) == 1 && ap(y - d0) == 1);
                            }
                            if (ok_chain) good++;
                        }
                        int spoiled = (int)t - good;
                        chk(is_univ ? "UnivLemmaG(h=2d0) C1: spoiled<=2(Lb+Ll)" : "LemmaG C1: spoiled <= 2(Lbot+Lleft)", spoiled, 2 * (Lbot + Lleft), c);
                        chk("LemmaG C1: spoiled <= 16+4p", spoiled, 16 + 4 * p, c);
                        if ((int)t > 16 + 4 * p) {
                            double q_real = (double)d0 * psi_real / (double)((int)t - 16 - 4 * p);
                            chk(is_univ ? "UnivLemmaG(h=2d0) C1: Gamma bound" : "LemmaG C1: Gamma >= W-k-h-d0-q_real", W - k - h - d0 - q_real, Gam, c);
                        }
                    }
                } else {
                    int gam = -1;
                    for (int u = h + 1; u <= W; u++) if (iA(a1 + u)) { gam = u; break; }
                    if (gam >= 0) {
                        int good = 0;
                        for (size_t ji = 1; ji < t; ji++) {
                            int i = R[ji];
                            int y = gam + i;
                            if (bad_cl[y % d0]) continue;
                            bool ok_chain = true;
                            if (y < W - k) {
                                for (int u = y; u <= W; u += d0) {
                                    if (!(ap(u) == 1 && bp(u - d0) == 0 && iA(a1 + u))) {
                                        ok_chain = false;
                                        break;
                                    }
                                }
                            } else ok_chain = (ap(y) == 1);
                            if (ok_chain) good++;
                        }
                        int spoiled = ((int)t - 1) - good;
                        chk(is_univ ? "UnivLemmaG(h=2d0) C2: spoiled<=2Lb" : "LemmaG C2: spoiled <= 2*Lbot", spoiled, 2 * Lbot, c);
                        if ((int)t > 17 + 4 * p) {
                            double q_real = (double)d0 * psi_real / (double)((int)t - 17 - 4 * p);
                            chk(is_univ ? "UnivLemmaG(h=2d0) C2: k<=h+d0+q+1" : "LemmaG C2: k <= h+d0+q_real+1", k, h + d0 + q_real + 1.0, c);
                        }
                    }
                }
            }
        }
    }

    // 3. Test Lemma 20 (3-Term AP with +2*d AND General Additive Triple d1+d2=d3 with +2*d3)
    for (int p = 0; p <= min(3, nB - 4); p++) {
        int fp = B[p];
        vector<int> R;
        set<int> Rset;
        for (int j = p; j < nB - 1; j++) { // strictly below b2 so there is a row above fp + d3!
            int d = B[j] - fp;
            R.push_back(d);
            Rset.insert(d);
        }
        int Rp = 0;
        for (int x = a1; x <= a2; x++) Rp += S(x + fp) + D(fp - x) - iA(x);

        auto real_ov = [&](int de) -> tuple<int, int, int> {
            // returns (nbad_classes, psi_minus, psi_plus)
            auto md = [&](int x) { return ((x % de) + de) % de; };
            vector<char> bad(de, 0);
            for (int x = a1; x <= a2; x++) if (S(x + fp) + D(fp - x) - iA(x) > 0) bad[md(x)] = 1;
            int nb = 0; for (char z : bad) nb += z;
            int om = 0, op = 0;
            for (int x = a1; x <= a2; x++) if (!bad[md(x)]) {
                int Gx = S(x + fp + de) - D(fp - x);
                int Gxm = S(x + fp) - D(fp - (x - de));
                if (x > a1 + k && Gx == -1) om++;
                if (x < a2 - k && Gxm == 1) op++;
            }
            return {nb, om, op};
        };

        // 3a. 3-term AP: (d, 2d) in R
        int tested_ap = 0;
        for (size_t i = 1; i < R.size() && tested_ap < 8; i++) {
            int d = R[i];
            if (2 * d >= k || !Rset.count(2 * d)) continue;
            tested_ap++;
            auto [nb1, om1, op1] = real_ov(d);
            auto [nb2, om2, op2] = real_ov(2 * d);
            double bound_ap = nb1 * (2.0 * k / d + 1.0) + (om1 + op1) + (om2 + op2) + 2.0 * d;
            chk("Lemma20 3AP (real ov, +2d)", mA, bound_ap, c);
        }

        // 3b. General additive triple: d1 < d2, d1 + d2 = d3 in R
        int tested_add = 0;
        for (size_t i = 1; i < R.size() && tested_add < 10; i++) {
            for (size_t j = i + 1; j < R.size() && tested_add < 10; j++) {
                int d1 = R[i], d2 = R[j], d3 = d1 + d2;
                if (d3 >= k || !Rset.count(d3)) continue;
                tested_add++;
                auto [nb1, om1, op1] = real_ov(d1);
                auto [nb2, om2, op2] = real_ov(d2);
                auto [nb3, om3, op3] = real_ov(d3);
                double bound_add = nb1 * (2.0 * k / d1 + 1.0) + 2.0 * nb2 * (2.0 * k / d2 + 1.0)
                                 + nb3 * (2.0 * k / d3 + 1.0)
                                 + (om1 + op1) + (om2 + op2) + (om3 + op3) + 2.0 * d3;
                chk("Lemma20 Gen (real ov, +2d3)", mA, bound_add, c);
            }
        }
    }
}

void test(const Cf& c) { for (int m = 0; m < 8; m++) test1(refl(c, m)); }

struct HK {
    int nl, nr; vector<vector<int>> ad; vector<int> ml, mr, d;
    bool bfs() {
        queue<int> q; d.assign(nl, -1);
        for (int i = 0; i < nl; i++) if (ml[i] < 0) { d[i] = 0; q.push(i); }
        bool f = false;
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int v : ad[u]) {
                int w = mr[v];
                if (w < 0) f = true;
                else if (d[w] < 0) { d[w] = d[u] + 1; q.push(w); }
            }
        }
        return f;
    }
    bool dfs(int u) {
        for (int v : ad[u]) {
            int w = mr[v];
            if (w < 0 || (d[w] == d[u] + 1 && dfs(w))) { ml[u] = v; mr[v] = u; return true; }
        }
        d[u] = -1; return false;
    }
    int run() {
        ml.assign(nl, -1); mr.assign(nr, -1); int r = 0;
        while (bfs()) for (int i = 0; i < nl; i++) if (ml[i] < 0 && dfs(i)) r++;
        return r;
    }
};

bool cover(Cf& c, int gmax, int mode) {
    int k = c.k; int Z = 2 * O + 1;
    c.a.assign(Z, 0); c.b.assign(Z, 0); c.S.assign(Z, 0); c.D.assign(Z, 0);
    for (int x : c.A) c.a[x + O] = 1;
    for (int y : c.B) c.b[y + O] = 1;
    HK h; h.nl = 8 * k + 1; h.nr = 8 * k + 1; h.ad.resize(h.nl);
    for (int x : c.A) for (int y : c.B) h.ad[x + y + 4 * k].push_back(y - x + 4 * k);
    for (auto& v : h.ad) shuffle(v.begin(), v.end(), rn);
    int m = h.run();
    int g = m + 2 - (int)c.A.size() - (int)c.B.size();
    if (g > gmax) return false;
    int n = h.nl; vector<int> sel(n, -1);
    function<void(int)> off = [&](int s) {
        vector<int> q{s};
        while (!q.empty()) {
            int u = q.back(); q.pop_back();
            if (sel[u] == 0) continue; sel[u] = 0;
            for (int v : h.ad[u]) { int w = h.mr[v]; if (w >= 0 && sel[w] != 0) q.push_back(w); }
        }
    };
    for (int i = 0; i < n; i++) if (h.ad[i].size() && h.ml[i] < 0) off(i);
    vector<vector<int>> back(n);
    for (int u = 0; u < n; u++) for (int v : h.ad[u]) back[v].push_back(u);
    auto on = [&](int s) {
        vector<int> q{s};
        while (!q.empty()) {
            int w = q.back(); q.pop_back();
            if (sel[w] == 1) continue; sel[w] = 1;
            int r = h.ml[w]; if (r < 0) continue;
            for (int u : back[r]) if (sel[u] != 1) q.push_back(u);
        }
    };
    for (int r = 0; r < n; r++) if (back[r].size() && h.mr[r] < 0) for (int u : back[r]) on(u);
    vector<int> o(n); iota(o.begin(), o.end(), 0); shuffle(o.begin(), o.end(), rn);
    if (mode == 3) sort(o.begin(), o.end(), [&](int x, int y) { return abs(x - 4 * k) < abs(y - 4 * k); });
    for (int i : o) if (h.ad[i].size() && sel[i] < 0) {
        int w = mode == 0 ? 1 : mode == 1 ? 0 : mode == 2 ? rn() % 2 : 1;
        if (w) on(i); else off(i);
    }
    for (int i = 0; i < n; i++) if (h.ad[i].size()) {
        if (sel[i] == 1) c.S[i - 4 * k + O] = 1;
        else if (h.ml[i] >= 0) c.D[h.ml[i] - 4 * k + O] = 1;
    }
    return true;
}

bool okq(const Cf& c) {
    int s = cnt(c.S), d = cnt(c.D);
    if (s > 2 * c.k + 1 || d > 2 * c.k + 1) return false;
    for (int q = 0; q < 2; q++) {
        int u = 0, v = 0;
        for (int i = -4 * c.k; i <= 4 * c.k; i++) if ((i & 1) == q) { u += c.S[i + O]; v += c.D[i + O]; }
        if (max(u, v) > c.k + 2) return false;
    }
    return true;
}

int main(int ac, char** av) {
    rn.seed(ac > 1 ? atoi(av[1]) : 42);
    // Part 1: test files (both '?' modes!)
    vector<pair<string, double>> files = {
        {"dannye/polnyj_33.txt", 1.0},
        {"dannye/simm_41.txt", 0.25},
        {"dannye/simm_61.txt", 0.15}
    };
    long nf = 0;
    for (auto& [fn, dol] : files) {
        ifstream f(fn);
        if (!f) continue;
        string l;
        while (getline(f, l)) {
            if (l.empty() || l[0] != 'L' || (rn() % 100000) >= dol * 100000) continue;
            stringstream ss(l); string t, x, y, d, s; ss >> t >> x >> y >> d >> s;
            int h = (x.size() - 1) / 2, k = h / 2;
            O = 16 * k + 50;
            for (int mode = 0; mode < 2; mode++) {
                Cf c; c.k = k; int Z = 2 * O + 1;
                c.a.assign(Z, 0); c.b.assign(Z, 0); c.S.assign(Z, 0); c.D.assign(Z, 0);
                for (int i = 0; i < (int)x.size(); i++) {
                    if (x[i] == '.' || (mode && x[i] == '?')) { c.A.push_back(i - h); c.a[i - h + O] = 1; }
                    if (y[i] == '.' || (mode && y[i] == '?')) { c.B.push_back(i - h); c.b[i - h + O] = 1; }
                }
                for (int i = 0; i < (int)s.size(); i++) {
                    if (s[i] == '#') c.S[i - 2 * h + O] = 1;
                    if (d[i] == '#') c.D[2 * h - i + O] = 1;
                }
                if ((int)c.A.size() < 2 * k || (int)c.B.size() < 2 * k || !okq(c)) continue;
                test(c); nf++;
            }
        }
    }
    printf("Tested %ld patterns from dannye/ (both '?' modes)\n", nf);

    // Part 2: Random coverings with g <= 4, including gap-rich configurations!
    for (int k : {50, 100, 160}) {
        O = 16 * k + 50;
        auto t0 = chrono::steady_clock::now();
        auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
        double budget = (k <= 50) ? 2.5 : (k <= 100 ? 3.5 : 4.5);
        long nq = 0;
        while (el() < budget) {
            Cf c; c.k = k;
            int fam = rn() % 5;
            auto two = [&](int m, int w) {
                vector<int> v; int l = w, r = 2 * k - w; int L0 = -(w + m + r) / 2;
                for (int i = 0; i < l; i++) v.push_back(L0 + i);
                for (int i = 0; i < r; i++) v.push_back(L0 + l + m + i);
                return v;
            };
            if (fam <= 2) {
                // Gap-rich! Small prefix w in [25..k], large gap m!
                int w = min(k, max(22, (int)(22 + rn() % max(1, k - 22))));
                int m = max(2 * w + 5, (int)(rn() % max(1, 2 * k - 10)));
                if (w + m + (2 * k - w) > 4 * k + 1) m = 2 * k + 1 - 2 * k + (4 * k + 1 - 2 * k);
                if (m > 2 * k) m = 2 * k;
                c.A = two(m, w);
                c.B = two(m, w);
            } else if (fam == 3) {
                // Asymmetric A and B with big gap in B and small/no gap in A!
                int wB = min(k, max(24, (int)(24 + rn() % max(1, k / 2))));
                int mB = min(2 * k, max(wB + 20, (int)(rn() % (2 * k))));
                c.B = two(mB, wB);
                c.A = two(rn() % (2 * k), k);
            } else {
                // 3-chunk B with a medium-to-large gap!
                int w1 = min(k / 2, 26 + (int)(rn() % 20));
                int g1 = min(k, 2 * w1 + 10 + (int)(rn() % max(1, k / 2)));
                int rem = 2 * k - w1;
                int L0 = -2 * k + 2;
                for (int i = 0; i < w1; i++) c.B.push_back(L0 + i);
                for (int i = 0; i < rem && L0 + w1 + g1 + i <= 2 * k; i++) c.B.push_back(L0 + w1 + g1 + i);
                c.A = c.B;
            }
            auto norm = [&](vector<int>& v) {
                sort(v.begin(), v.end()); v.erase(unique(v.begin(), v.end()), v.end());
                return !v.empty() && v.front() >= -2 * k && v.back() <= 2 * k && (int)v.size() >= 2 * k && (int)v.size() <= 2 * k + 4;
            };
            if (!norm(c.A) || !norm(c.B)) continue;
            if (!cover(c, 4, rn() % 4)) continue;
            for (int step = 0; step < 25 && el() < budget; step++) {
                Cf d = c;
                int w = 1 + rn() % 3;
                for (int j = 0; j < w; j++) {
                    vector<int>& v = (rn() % 2) ? d.A : d.B;
                    int op = rn() % 3;
                    if (op == 0 && v.size() > 2 * (size_t)k) v.erase(v.begin() + rn() % v.size());
                    else if (op == 1) v.push_back(v[rn() % v.size()] + (int)(rn() % 7) - 3);
                    else v[rn() % v.size()] += (int)(rn() % 5) - 2;
                }
                if (!norm(d.A) || !norm(d.B)) continue;
                if (!cover(d, 4, rn() % 4)) continue;
                int g = cnt(d.S) + cnt(d.D) + 2 - (int)d.A.size() - (int)d.B.size();
                Cf e = d;
                while (g < 4 && rn() % 2) {
                    int p = rn() % (8 * k + 1) - 4 * k;
                    VC& v = (rn() % 2) ? e.S : e.D;
                    if (!v[p + O]) { v[p + O] = 1; g++; }
                }
                c = d;
                if (okq(e)) { nq++; test(e); }
            }
        }
        printf("Random coverings k=%d: tested %ld valid sets\n", k, nq);
    }

    printf("\n=== SUMMARY OF ALL CHECKS ===\n");
    for (auto& [nm, v] : st) {
        printf("  %-44s count=%10.0f  viol=%4.0f  max_ratio=%.3f\n", nm.c_str(), v[0], v[1], v[2]);
    }
    return 0;
}

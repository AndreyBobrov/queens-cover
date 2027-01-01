// Проверка (Gemini) лемм о потерях (здесь лемма 3), Ц1 и Ц2 текста porog80.md и нарочно испорченных вариантов (CORRUPT).
// L1, L2: лемма 3; L3: лемма Ц1; L4.1-L4.4: лемма Ц2, пункты 1-4. Случайные накрытия и, если даны, файлы списков наборов (stroenie.md).
// g++ -O3 -march=native -std=c++17 -w -o test_lemmy14 test_lemmy14.cpp && ./test_lemmy14 [n17.txt ...]
#include <bits/stdc++.h>
using namespace std;

struct Stat {
    long long cases = 0, viol = 0, tight = 0;
    long long max_diff = -1000000000LL; // max(LHS - RHS)
    void check(long long lhs, long long rhs) {
        cases++;
        long long d = lhs - rhs;
        if (d > 0) viol++;
        if (d == 0) tight++;
        if (d > max_diff) max_diff = d;
    }
};

map<string, Stat> ST;

// Test Lemmas 1, 2, 3, 4 on a general covering (A, B, S, D), where every (x,y) in A x B is covered by x+y in S or y-x in D.
void test_board(const vector<int>& A_vec, const vector<int>& B_vec,
                const unordered_set<int>& S, const unordered_set<int>& D,
                mt19937& rng, bool do_chains) {
    if (A_vec.size() < 3 || B_vec.size() < 3) return;
    int a1 = A_vec.front(), a2 = A_vec.back();
    int f0 = B_vec.front(), fmax = B_vec.back();
    int W = a2 - a1 + 1, H = fmax - f0 + 1;
    vector<char> inA(W, 0), inB(H, 0);
    for (int x : A_vec) inA[x - a1] = 1;
    for (int y : B_vec) inB[y - f0] = 1;

    int g = (int)S.size() + (int)D.size() + 2 - (int)A_vec.size() - (int)B_vec.size();

    auto hasS = [&](int s) -> int { return S.count(s) ? 1 : 0; };
    auto hasD = [&](int d) -> int { return D.count(d) ? 1 : 0; };
    auto f_fn = [&](int x) -> int { return hasD(f0 - x); };
    auto g_fn = [&](int x) -> int { return hasS(f0 + x); };

    // Row losses R_p on [a1, a2]
    int nb = (int)B_vec.size();
    vector<int> R(nb, 0), t(nb, 0);
    for (int p = 0; p < nb; p++) {
        int y = B_vec[p];
        t[p] = y - f0;
        int r = 0;
        for (int x = a1; x <= a2; x++) {
            int loss = hasS(x + y) + hasD(y - x) - inA[x - a1];
            assert(loss >= 0);
            r += loss;
        }
        R[p] = r;
    }

    // Column losses on a1 and a2 over rows [f0, fmax]
    vector<int> prefC(H + 1, 0); // prefC[dy+1] = losses of a1 and a2 on rows f0..f0+dy
    for (int dy = 0; dy < H; dy++) {
        int y = f0 + dy;
        int c1 = hasS(a1 + y) + hasD(y - a1) - inB[dy];
        int c2 = hasS(a2 + y) + hasD(y - a2) - inB[dy];
        assert(c1 >= 0 && c2 >= 0);
        prefC[dy + 1] = prefC[dy] + c1 + c2;
    }
    int col_loss_all = prefC[H];

    // --- LEMMA 2: 4 sides (corners counted twice) <= 2*g ---
    int sides_twice = R[0] + R[nb - 1] + col_loss_all;
    ST["L2: 4 sides (corners x2) <= 2g"].check(sides_twice, 2LL * g);
    ST["L2_CORRUPT: <= 2g - 1"].check(sides_twice, 2LL * g - 1);

    // --- LEMMA 1: R_p <= R_0 + 2p + C(a1,a2 on f0+1..f_p) ---
    for (int p = 1; p < min(nb, 15); p++) {
        int side_p = prefC[t[p] + 1] - prefC[1];
        ST["L1: R_p <= R_0 + 2p + C(f0+1..f_p)"].check(R[p], R[0] + 2 * p + side_p);
        ST["L1_CORRUPT: -1"].check(R[p], R[0] + 2 * p + side_p - 1);
    }

    // --- LEMMA 3 (pair): for any subinterval M = [m1, m2] subset [a1, a2],
    //     |A cap M| <= 2 * N_{t_p + t_q}(I_pair) + #{X in M : G(X) != 0}
    //     where I_pair = [m1 - t_q, m2 - t_p] ---
    int m1 = a1 + W / 4, m2 = a2 - W / 4;
    if (m1 <= m2) {
        int mA = 0;
        for (int X = m1; X <= m2; X++) mA += inA[X - a1];
        for (int trial = 0; trial < 4; trial++) {
            int p = rng() % (nb - 1);
            int q = p + 1 + rng() % (nb - 1 - p);
            int tp = t[p], tq = t[q];
            int z_cnt = 0;
            for (int X = m1; X <= m2; X++) {
                int Gx = g_fn(X + tq) - f_fn(X - tp);
                if (Gx != 0) z_cnt++;
            }
            int Npq = 0;
            for (int x = m1 - tq; x <= m2 - tp; x++) {
                if (f_fn(x) && g_fn(x + tp + tq)) Npq++;
            }
            ST["L3: m_A <= 2*N_{tp+tq} + Z_pq"].check(mA, 2 * Npq + z_cnt);
            ST["L3_CORRUPT: without factor 2 (N + Z)"].check(mA, Npq + z_cnt);
        }
    }

    // --- LEMMA 4(1): N_{2*t_p}(I) <= R_p whenever I + t_p subset [a1, a2] ---
    for (int p = 0; p < min(nb, 10); p++) {
        int tp = t[p];
        int N2 = 0;
        for (int x = a1 - tp; x <= a2 - tp; x++) {
            if (f_fn(x) && g_fn(x + 2 * tp)) N2++;
        }
        ST["L4.1: N_{2tp}(I) <= R_p"].check(N2, R[p]);
        ST["L4.1_CORRUPT: <= R_p - 1"].check(N2, R[p] - 1);
    }

    // --- LEMMA 4(3): Transfer (BOTH rules!) ---
    // Pick random p < q, sigma, interval I = [x1, x2]
    for (int trial = 0; trial < 6; trial++) {
        int p = rng() % (nb - 1);
        int q = p + 1 + rng() % (nb - 1 - p);
        int tp = t[p], tq = t[q], s = tq - tp, spq = tp + tq;
        int sig = (int)(rng() % (2 * H + 1)) - H / 2;
        auto N_iv = [&](int sg, int l, int r) {
            int c = 0;
            for (int x = l; x <= r; x++) if (f_fn(x) && g_fn(x + sg)) c++;
            return c;
        };
        // Rule 1 (razbor.cpp, diff chains): needs I + tp subset [a1, a2]
        int x1 = a1 - tp + (W > 4 ? (int)(rng() % (W / 3)) : 0);
        int x2 = a2 - tp - (W > 4 ? (int)(rng() % (W / 3)) : 0);
        if (x1 <= x2) {
            int Es = R[p] + N_iv(spq, x1, x2);
            int N_down = N_iv(sig - s, x1, x2);
            int N_base_down = N_iv(sig, x1 - s, x2 - s);
            ST["L4.3_R1 down: N_{sig-s}(I) <= N_sig(I-s) + E_s(I)"].check(N_down, N_base_down + Es);
            ST["L4.3_R1_CORRUPT down: drop R_p"].check(N_down, N_base_down + N_iv(spq, x1, x2));
            ST["L4.3_R1_CORRUPT down: wrong shift I instead of I-s"].check(N_down, N_iv(sig, x1, x2) + Es);

            int N_up = N_iv(sig + s, x1, x2);
            int N_base_up = N_iv(sig, x1 + s, x2 + s);
            ST["L4.3_R1 up: N_{sig+s}(I) <= N_sig(I+s) + s + E_s(I)"].check(N_up, N_base_up + s + Es);
            ST["L4.3_R1_CORRUPT up: drop +s"].check(N_up, N_base_up + Es);
            ST["L4.3_R1_CORRUPT up: drop R_p"].check(N_up, N_base_up + s + N_iv(spq, x1, x2));
        }
        // Rule 2 (razbor2.cpp, sum chains):
        // down: needs I + sig - s - tp subset [a1, a2]
        {
            int l = a1 - (sig - s - tp), r = a2 - (sig - s - tp);
            if (l <= r) {
                int sh = (r - l > 4) ? (int)(rng() % ((r - l) / 3)) : 0;
                l += sh; r -= sh;
                int N_down = N_iv(sig - s, l, r);
                int N_base = N_iv(sig, l, r);
                int N_pq = N_iv(spq, l + (sig - s) - spq, r + (sig - s) - spq);
                ST["L4.3_R2 down: N_{sig-s}(I) <= N_sig(I) + R_p + N_{pq}(I')"].check(N_down, N_base + R[p] + N_pq);
                ST["L4.3_R2_CORRUPT down: drop R_p"].check(N_down, N_base + N_pq);
                ST["L4.3_R2_CORRUPT down: unshifted N_{pq}(I)"].check(N_down, N_base + R[p] + N_iv(spq, l, r));
            }
        }
        // up: needs I + sig + s - tp subset [a1, a2]
        {
            int l = a1 - (sig + s - tp), r = a2 - (sig + s - tp);
            if (l <= r) {
                int sh = (r - l > 4) ? (int)(rng() % ((r - l) / 3)) : 0;
                l += sh; r -= sh;
                int N_up = N_iv(sig + s, l, r);
                int N_base = N_iv(sig, l, r);
                int N_pq = N_iv(spq, l + (sig + s) - spq, r + (sig + s) - spq);
                ST["L4.3_R2 up: N_{sig+s}(I) <= N_sig(I) + s + R_p + N_{pq}(I')"].check(N_up, N_base + s + R[p] + N_pq);
                ST["L4.3_R2_CORRUPT up: drop +s"].check(N_up, N_base + R[p] + N_pq);
            }
        }
    }

    // --- LEMMA 4(2) (Chain) & LEMMA 4(4) (Period) using independent unit-propagation solver ---
    if (do_chains && nb >= 3) {
        int m_rows = min(nb, 6);
        int BB = min(W / 2, 40);
        if (BB >= 4) {
            // Simple BFS/unit-propagation refuter on cells (X, i) with X in [-BB, BB]
            auto refute = [&](int type2, int val2, int pos2, vector<pair<int,int>>& cells) -> bool {
                // initial facts: f(0)=1 and (type2: 0=f,1=g) at pos2 has value val2
                const int OFF = 200;
                const int SZ = 401;
                if (abs(pos2) >= OFF - 10) return false;
                static int8_t vf[SZ], vg[SZ], vc[SZ];
                static int p1[3*SZ], p2[3*SZ], pcX[3*SZ], pci[3*SZ];
                memset(vf, -1, sizeof(vf)); memset(vg, -1, sizeof(vg)); memset(vc, -1, sizeof(vc));
                vector<int> q;
                auto getv = [&](int id) -> int8_t& {
                    int k = id / SZ, x = id % SZ;
                    return k == 0 ? vf[x] : (k == 1 ? vg[x] : vc[x]);
                };
                auto setf = [&](int id, int val, int a, int b, int X, int i) -> bool {
                    int8_t& cur = getv(id);
                    if (cur >= 0) return cur == val;
                    cur = val; p1[id] = a; p2[id] = b; pcX[id] = X; pci[id] = i;
                    q.push_back(id);
                    return true;
                };
                auto idF = [&](int x){ return 0*SZ + x + OFF; };
                auto idG = [&](int x){ return 1*SZ + x + OFF; };
                auto idC = [&](int x){ return 2*SZ + x + OFF; };
                setf(idF(0), 1, -1, -1, 0, -1);
                if (!setf((type2 == 0 ? idF(pos2) : idG(pos2)), val2, -1, -1, 0, -1)) return false;

                int c_a = -1, c_b = -1, c_c = -1, c_X = 0, c_i = -1;
                bool contra = false;
                for (size_t qi = 0; qi < q.size() && !contra; qi++) {
                    int id = q[qi];
                    int k = id / SZ, x = id % SZ - OFF;
                    for (int i = 0; i < m_rows && !contra; i++) {
                        int ti = t[i];
                        int X = (k == 0) ? x + ti : (k == 1 ? x - ti : x);
                        if (X < -BB || X > BB) continue;
                        if (X - ti < -OFF + 2 || X + ti >= OFF - 2) continue;
                        int fid = idF(X - ti), gid = idG(X + ti), cid = idC(X);
                        int a = vf[X - ti + OFF], b = vg[X + ti + OFF], c = vc[X + OFF];
                        if (a == 1) {
                            if (b == 1) { contra = true; c_a = fid; c_b = gid; c_X = X; c_i = i; break; }
                            if (c == 0) { contra = true; c_a = fid; c_b = cid; c_X = X; c_i = i; break; }
                            if (b < 0) setf(gid, 0, fid, -1, X, i);
                            if (c < 0) setf(cid, 1, fid, -1, X, i);
                        } else if (b == 1) {
                            if (c == 0) { contra = true; c_a = gid; c_b = cid; c_X = X; c_i = i; break; }
                            if (a < 0) setf(fid, 0, gid, -1, X, i);
                            if (c < 0) setf(cid, 1, gid, -1, X, i);
                        } else if (c == 0) {
                            if (a < 0) setf(fid, 0, cid, -1, X, i);
                            if (b < 0) setf(gid, 0, cid, -1, X, i);
                        } else if (c == 1) {
                            if (a == 0 && b == 0) { contra = true; c_a = cid; c_b = fid; c_c = gid; c_X = X; c_i = i; break; }
                            if (a == 0 && b < 0) setf(gid, 1, cid, fid, X, i);
                            if (b == 0 && a < 0) setf(fid, 1, cid, gid, X, i);
                        } else if (a == 0 && b == 0) {
                            if (c < 0) setf(cid, 0, fid, gid, X, i);
                        }
                    }
                }
                if (!contra) return false;
                // Collect cells in DAG
                set<pair<int,int>> used;
                used.insert({c_X, c_i});
                vector<int> st;
                if (c_a >= 0) st.push_back(c_a);
                if (c_b >= 0) st.push_back(c_b);
                if (c_c >= 0) st.push_back(c_c);
                vector<char> vis(3 * SZ, 0);
                while (!st.empty()) {
                    int u = st.back(); st.pop_back();
                    if (vis[u]) continue; vis[u] = 1;
                    if (pci[u] >= 0) {
                        used.insert({pcX[u], pci[u]});
                        if (p1[u] >= 0) st.push_back(p1[u]);
                        if (p2[u] >= 0) st.push_back(p2[u]);
                    }
                }
                cells.assign(used.begin(), used.end());
                return true;
            };

            // Test L4(2) chain for pair (p, q)
            int p = rng() % (m_rows - 1);
            int q = p + 1 + rng() % (m_rows - 1 - p);
            int sig = t[p] + t[q];
            vector<pair<int,int>> cells;
            if (refute(1, 1, sig, cells)) {
                int minX = 1e9, maxX = -1e9, cost = 0;
                for (auto [X, i] : cells) { minX = min(minX, X); maxX = max(maxX, X); cost += R[i]; }
                int xl = a1 - minX, xr = a2 - maxX;
                if (xl <= xr) {
                    int N_cnt = 0;
                    for (int x = xl; x <= xr; x++) if (f_fn(x) && g_fn(x + sig)) N_cnt++;
                    ST["L4.2: N_sig(I) <= sum R_i (chain)"].check(N_cnt, cost);
                    if (cost > 0) ST["L4.2_CORRUPT: cost - 1"].check(N_cnt, cost - 1);
                }
            }

            // Test L4(4) period for d = +-(t[q] - t[p]) or 2*(t[q]-t[p])
            int d_base = (rng() % 2 ? 1 : 2) * (t[q] - t[p]);
            int d = (rng() % 2 ? d_base : -d_base);
            if (refute(0, 0, d, cells)) {
                int minX = 1e9, maxX = -1e9, Fcost = 0;
                for (auto [X, i] : cells) { minX = min(minX, X); maxX = max(maxX, X); Fcost += R[i]; }
                int xl = a1 - minX, xr = a2 - maxX;
                if (xl <= xr) {
                    int s0 = (int)(rng() % (2 * H + 1)) - H / 2;
                    int lhs = 0, rhs_N = 0;
                    for (int x = xl; x <= xr; x++) {
                        if (f_fn(x) && g_fn(x + s0 + d)) lhs++;
                        if (f_fn(x + d) && g_fn(x + d + s0)) rhs_N++;
                    }
                    ST["L4.4: N_{s+d}(I) <= N_s(I+d) + F (period)"].check(lhs, rhs_N + Fcost);
                    ST["L4.4_CORRUPT: drop F"].check(lhs, rhs_N);
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    mt19937 rng(20261231);
    // 1. Полные доски из файлов, у каждой несколько положений
    vector<string> files(argv + 1, argv + argc);
    long long boards_dannye = 0;
    for (const string& fn : files) {
        ifstream in(fn);
        string tag, sa, sb, ss, sd, mult;
        long long cnt_file = 0;
        while (in >> tag >> sa >> sb >> ss >> sd >> mult) {
            if (sa.find('?') != string::npos || sb.find('?') != string::npos ||
                ss.find('?') != string::npos || sd.find('?') != string::npos) continue;
            int n = (int)sa.size();
            vector<int> A, B;
            unordered_set<int> S, D;
            for (int i = 0; i < n; i++) { if (sa[i] == '.') A.push_back(i); if (sb[i] == '.') B.push_back(i); }
            for (int i = 0; i < (int)sd.size(); i++) if (sd[i] == '#') S.insert(i);
            for (int i = 0; i < (int)ss.size(); i++) if (ss[i] == '#') D.insert((n - 1) - i);
            // 4 orientations: orig, flip y, transpose, transpose + flip y
            test_board(A, B, S, D, rng, true);
            { // flip y -> n-1-y: sum x+(n-1-y) = (n-1)-(y-x), diff (n-1-y)-x = (n-1)-(x+y)
                vector<int> Bf; for (int i = (int)B.size()-1; i >= 0; i--) Bf.push_back(n - 1 - B[i]);
                unordered_set<int> Sf, Df;
                for (int d : D) Sf.insert((n - 1) - d);
                for (int s : S) Df.insert((n - 1) - s);
                test_board(A, Bf, Sf, Df, rng, false);
            }
            { // transpose (swap x,y): sum same, diff -> -diff
                unordered_set<int> Dt; for (int d : D) Dt.insert(-d);
                test_board(B, A, S, Dt, rng, false);
            }
            boards_dannye++; cnt_file++;
        }
        printf("File %-15s: %lld complete boards tested\n", fn.c_str(), cnt_file);
    }
    printf("Total dannye complete boards: %lld\n", boards_dannye);

    // 2. Test 200,000 random coverings of varying size, density, and structure!
    const int NRAND = 200000;
    for (int it = 0; it < NRAND; it++) {
        int w = 6 + rng() % 35, h = 6 + rng() % 35;
        double pA = (it % 3 == 0) ? 1.0 : ((it % 3 == 1) ? 0.65 : 0.4);
        double pB = (it % 4 == 0) ? 1.0 : ((it % 4 == 1) ? 0.7 : 0.45);
        vector<int> A, B;
        A.push_back(0); for (int x = 1; x < w; x++) if (uniform_real_distribution<>(0,1)(rng) < pA) A.push_back(x); A.push_back(w);
        B.push_back(0); for (int y = 1; y < h; y++) if (uniform_real_distribution<>(0,1)(rng) < pB) B.push_back(y); B.push_back(h);
        unordered_set<int> S, D;
        vector<pair<int,int>> cells;
        for (int x : A) for (int y : B) cells.push_back({x, y});
        shuffle(cells.begin(), cells.end(), rng);
        double cut = uniform_real_distribution<>(0, w + h)(rng);
        int mode = it % 4;
        for (auto [x, y] : cells) {
            if (S.count(x + y) || D.count(y - x)) continue;
            bool pickS = (mode == 0) ? ((x + y > cut) != ((rng() % 5) == 0))
                       : (mode == 1) ? ((x + y) % 2 == 0)
                       : (mode == 2) ? ((rng() % 2) == 0)
                       : (y - x > (int)(cut - w));
            if (pickS) S.insert(x + y); else D.insert(y - x);
        }
        // Occasionally add extra lines to create losses
        int extra = rng() % 4;
        for (int e = 0; e < extra; e++) {
            if (rng() % 2) S.insert(rng() % (w + h + 1));
            else D.insert((int)(rng() % (w + h + 1)) - w);
        }
        test_board(A, B, S, D, rng, (it % 4 == 0));
    }

    printf("\n=== SUMMARY OF LEMMAS 1-4 EMPIRICAL AUDIT ===\n");
    for (const auto& [name, s] : ST) {
        printf("%-55s | cases=%9lld | viol=%8lld | tight=%8lld | max(L-R)=%lld\n",
               name.c_str(), s.cases, s.viol, s.tight, s.max_diff);
    }
    return 0;
}

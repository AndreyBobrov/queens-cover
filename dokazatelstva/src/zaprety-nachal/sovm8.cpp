// Совместный многомодульный анализ начал {0, a, b} (НОД(a,b)=1) — версия 6 (8 байт/слот, до b = 19!).
// Оптимизации для больших b (b = 15..19) при 100% сохранении математики sovm3/sovm4/sovm5:
//   1. Вся запись хэш-таблицы (Q:19 бит | F:19 бит | vp:12 бит | nz:12 бит | in_q:1 бит) упакована в ОДИН uint64_t (8 байт/слот!).
//      Поддерживает b <= 19 и (lm,sm) с <= 12 парами ((2,4): 12 пар; (3,3): 10 пар).
//      512M слотов (~360M состояний, b=18) = 4 ГБ RAM; 1024M слотов (~720M состояний, b=19) = 8 ГБ RAM!
//      Поддерживает INIT_POW=26..30 (сразу выделяет нужный размер без пика памяти на grow()!).
//   2. Все сдвиги масок (SDV_DL, OTS_NU, COMPAT) — за O(1) по таблицам 4096 элементов.
//   3. Флаг in_q в бите 62 запрещает повторное добавление состояния в очередь BFS (резко снижает память очереди).
//   4. Если m >= 7 и сплошных циклов нет (m_even >= 8), антицепь W хранит только U_F = U_D | U_S (в разы быстрее!).
// Запуск: ./sovm6 2 4 a,b ...   (env: PRED=700000000 INIT_POW=26 VERB=1 ONLY_COUNT=1)
#include <bits/stdc++.h>
using namespace std;
#include "lp.h"

typedef unsigned u;
typedef unsigned long long U;

static int a_, b_, d_, lm, sm, NP;
static u MM, ma_m, md_m, T_m;
static vector<u> OBR_T;

// Compact 12-bit (l, s) pair encoding!
static int pair_to_bit[24], bit_l[12], bit_s[12];
static uint16_t SDV_DL[3][4096];
static uint16_t OTS_NU[6][4096];
static uint16_t COMPAT[4096];

static void init_pair_tables() {
    memset(pair_to_bit, -1, sizeof(pair_to_bit));
    NP = 0;
    for (int l = 0; l <= lm; l++)
        for (int s = 0; s <= min(5, sm - l); s++) {
            assert(NP < 12);
            pair_to_bit[l * 6 + s] = NP;
            bit_l[NP] = l; bit_s[NP] = s;
            NP++;
        }
    int M12 = 1 << NP;
    for (int dl = 0; dl < 3; dl++) {
        for (int m = 0; m < M12; m++) {
            uint16_t r = 0;
            for (int i = 0; i < NP; i++) if (m >> i & 1) {
                int nl = bit_l[i] + dl, ns = bit_s[i];
                if (nl <= lm && nl + ns <= sm) r |= 1u << pair_to_bit[nl * 6 + ns];
            }
            SDV_DL[dl][m] = r;
        }
    }
    for (int nu = 0; nu < 6; nu++) {
        for (int m = 0; m < M12; m++) {
            uint16_t r = 0;
            for (int i = 0; i < NP; i++) if ((m >> i & 1) && bit_l[i] + bit_s[i] + nu <= sm) r |= 1u << i;
            OTS_NU[nu][m] = r;
        }
    }
    for (int m1 = 0; m1 < M12; m1++) {
        uint16_t comp_bits = 0;
        for (int j = 0; j < NP; j++) {
            bool ok = false;
            for (int i = 0; i < NP; i++) if (m1 >> i & 1) {
                if (bit_l[i] + bit_l[j] <= lm && bit_l[i] + bit_l[j] + bit_s[i] + bit_s[j] <= sm) { ok = true; break; }
            }
            if (ok) comp_bits |= 1u << j;
        }
        COMPAT[m1] = comp_bits;
    }
}

static inline int cost(int o) { return (o & 1) + ((o >> 1) & 1) - (o >> 2); }
static inline bool hod(u Q, u F, int o, u& Q2, u& F2) {
    int q = o & 1, r = (o >> 1) & 1, e = o >> 2;
    if ((F & 1) && !r) return false;
    if (e && !q && !r) return false;
    F2 = F >> 1;
    if (e) F2 |= T_m & ~Q;
    Q2 = ((Q << 1) | q) & MM;
    return true;
}

static inline int min_rem_needed(u Q, u F) {
    u Qb = OBR_T[Q];
    u mi = F & ~Qb;
    int pc_mi = __builtin_popcount(mi);
    int nu = 0;
    if (pc_mi > 1) {
        u sos = mi & ((mi << a_) | (mi >> d_)) & MM;
        int free_b = sos ? 2 : 1;
        if (pc_mi > free_b) nu = max(nu, pc_mi - free_b);
    }
    u Qa = OBR_T[Q & ma_m] >> d_;
    int pc_ma = __builtin_popcount(F & ma_m & ~Qa);
    if (pc_ma > 1) nu = max(nu, pc_ma - 1);
    u Fz = (F >> a_) & md_m;
    u Qz = OBR_T[(Q >> a_) & md_m] >> a_;
    int Nd = __builtin_popcount(Fz & ~Qz);
    if (Nd > 1) {
        // Exact disjointness of lr, s_1 = s_R(1..a-1), s_2 = s_R(a+1..b-1):
        // Nd <= 1 + s_2 + max(0, lr + Fa + 1 + s_1), and pc_ma <= 1 + lr + s_1, with lr + s_1 + s_2 <= ost.
        // Branch 1 (lr + Fa + 1 + s_1 >= 0): ost >= max(Nd - Fa - 2, -Fa - 1).
        // Branch 2 (lr + Fa + 1 + s_1 <= 0): ost >= max(Nd - 1, pc_ma + Nd - 2).
        int Fa = __builtin_popcount(Q & ma_m) - __builtin_popcount(F & ma_m);
        int b1 = max(Nd - Fa - 2, -Fa - 1);
        int b2 = max(Nd - 1, pc_ma + Nd - 2);
        int need = min(b1, b2);
        if (need > nu) nu = need;
    }
    return nu;
}

static inline uint16_t otsech12(u Q, u F, uint16_t m) {
    if (!m) return 0;
    int nu = min_rem_needed(Q, F);
    if (nu <= 0) return m;
    if (nu > sm) return 0;
    return OTS_NU[nu][m];
}

// 8-byte-per-slot hash table!
// Slot layout: [0..18] Q | [19..37] F | [38..49] vp (12b, !=0) | [50..61] nz (12b) | [62] in_q
static constexpr U KEY_MASK = (1ull << 38) - 1ull;
static constexpr U VP_SHIFT = 38, NZ_SHIFT = 50, INQ_BIT = 1ull << 62;
static constexpr U MASK12 = (1ull << 12) - 1ull;

struct Hash64 {
    vector<U> tab;
    size_t n = 0, cap = 0, mask = 0;

    void init(size_t initial_pow = 20) {
        cap = 1ull << initial_pow; mask = cap - 1; n = 0;
        tab.assign(cap, 0ull);
    }
    static inline size_t h(U k) {
        k ^= k >> 23; k *= 0x9E3779B97F4A7C15ull; k ^= k >> 29; return (size_t)k;
    }
    void grow() {
        size_t ncap = cap * 2, nmask = ncap - 1;
        vector<U> nt(ncap, 0ull);
        for (size_t i = 0; i < cap; i++) {
            U w = tab[i]; if (!w) continue;
            size_t p = h(w & KEY_MASK) & nmask;
            while (nt[p]) p = (p + 1) & nmask;
            nt[p] = w;
        }
        tab.swap(nt); cap = ncap; mask = nmask;
    }
    // Returns true if key should be pushed to queue (gained new vp bits AND not already in_q)
    inline bool add_vp(U key, uint16_t m) {
        if (n * 10 >= cap * 7) grow();
        size_t p = h(key) & mask;
        while (true) {
            U w = tab[p];
            if (!w) { tab[p] = key | ((U)m << VP_SHIFT) | INQ_BIT; n++; return true; }
            if ((w & KEY_MASK) == key) {
                uint16_t old_vp = (uint16_t)((w >> VP_SHIFT) & MASK12);
                if (m & ~old_vp) {
                    bool push = !(w & INQ_BIT);
                    tab[p] = w | ((U)m << VP_SHIFT) | INQ_BIT;
                    return push;
                }
                return false;
            }
            p = (p + 1) & mask;
        }
    }
    inline size_t find_slot(U key) const {
        size_t p = h(key) & mask;
        while (true) {
            U w = tab[p];
            if (!w) return ~size_t(0);
            if ((w & KEY_MASK) == key) return p;
            p = (p + 1) & mask;
        }
    }
    void clear() { vector<U>().swap(tab); n = cap = 0; }
};

struct CyInfo {
    int kind = 0, len = 0, F = 0, D = 0, S = 0, sol_d_par = 0;
    vector<int> st, o;
    double dev_tot = 0, dev_Dtot = 0, dev_Stot = 0, dev_par = 0;
    double dev_1[3] = {0,0,0}, dev_D1[3] = {0,0,0}, dev_S1[3] = {0,0,0};
    uint32_t d_mask_bits = 0, s_mask_bits = 0;
};

static inline uint32_t rot_step(uint32_t x, int step, int m) {
    int sh = ((step % m) + m) % m;
    if (!sh) return x;
    uint32_t mm = (1u << m) - 1u;
    return ((x >> sh) | (x << (m - sh))) & mm;
}
static inline uint64_t pack_ds(uint32_t ud, uint32_t us, int m) { return (uint64_t)ud | ((uint64_t)us << m); }
static inline uint64_t rot_ds(uint64_t pk, int step, int m) {
    uint32_t mm = (1u << m) - 1u;
    return pack_ds(rot_step((uint32_t)(pk & mm), step, m), rot_step((uint32_t)((pk >> m) & mm), step, m), m);
}
static inline uint64_t canon_ds(uint64_t pk, int m) {
    uint64_t best = pk;
    for (int r = 1; r < m; r++) best = min(best, rot_ds(pk, r, m));
    return best;
}
static inline void ac_add64(vector<uint64_t>& ac, uint64_t x) {
    for (uint64_t y : ac) if ((x & ~y) == 0) return;
    size_t w = 0;
    for (size_t i = 0; i < ac.size(); i++) if ((ac[i] & ~x) != 0) ac[w++] = ac[i];
    ac.resize(w); ac.push_back(x);
}

struct AcTable {
    int m = 1; bool only_F = false;
    vector<vector<uint64_t>> S;
    unordered_map<size_t, vector<int>> htab;
    unordered_map<uint64_t, int> u_cache;
    vector<int> rot1_cache;
    void init(int m_, bool only_F_) { m = m_; only_F = only_F_; S.clear(); htab.clear(); u_cache.clear(); rot1_cache.clear(); get({0ull}); }
    inline uint64_t rot_one(uint64_t x, int step) const {
        return only_F ? (uint64_t)rot_step((uint32_t)x, step, m) : rot_ds(x, step, m);
    }
    int get(vector<uint64_t> v) {
        vector<uint64_t> w; for (uint64_t x : v) ac_add64(w, x); sort(w.begin(), w.end());
        size_t h = w.size() * 0x9E3779B97F4A7C15ull;
        for (uint64_t x : w) h ^= (x + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2));
        auto& b = htab[h]; for (int id : b) if (S[id] == w) return id;
        int id = S.size(); S.push_back(std::move(w)); rot1_cache.push_back(-1); b.push_back(id); return id;
    }
    int uni(int a, int b) {
        if (a == b || b < 0) return a; if (a < 0) return b; if (a > b) swap(a, b);
        uint64_t k = ((uint64_t)a << 32) | (uint32_t)b;
        auto it = u_cache.find(k); if (it != u_cache.end()) return it->second;
        if (u_cache.size() > 2000000) u_cache.clear();
        vector<uint64_t> v = S[a]; v.insert(v.end(), S[b].begin(), S[b].end());
        return u_cache[k] = get(std::move(v));
    }
    int rot1(int a) {
        if (a < 0) return -1; if (rot1_cache[a] >= 0) return rot1_cache[a];
        vector<uint64_t> v; v.reserve(S[a].size());
        for (uint64_t x : S[a]) v.push_back(rot_one(x, 1));
        return rot1_cache[a] = get(std::move(v));
    }
};

static map<tuple<int, uint32_t, uint32_t>, double> osh_cache;
static double best_oshibka(int m, uint32_t VD, uint32_t VS) {
    uint32_t mm = (1u << m) - 1u; VD &= mm; VS &= mm;
    if (!VD && !VS) return 0.0;
    uint64_t best_pk = pack_ds(VD, VS, m);
    for (int r = 1; r < m; r++) best_pk = min(best_pk, rot_ds(pack_ds(VD, VS, m), r, m));
    uint32_t cD = (uint32_t)(best_pk & mm), cS = (uint32_t)((best_pk >> m) & mm);
    auto key = make_tuple(m, cD, cS);
    auto it = osh_cache.find(key); if (it != osh_cache.end()) return it->second;
    double res = oshibka(m, cD, cS);
    for (int g = 2; g < m; g++) {
        if (m % g != 0) continue;
        bool ok = true; uint32_t gD = 0, gS = 0;
        for (int r = 0; r < g && ok; r++) {
            int bD = (cD >> r) & 1, bS = (cS >> r) & 1;
            for (int q = r + g; q < m; q += g)
                if (((cD >> q) & 1) != bD || ((cS >> q) & 1) != bS) { ok = false; break; }
            if (bD) gD |= 1u << r; if (bS) gS |= 1u << r;
        }
        if (ok) res = min(res, best_oshibka(g, gD, gS));
    }
    return osh_cache[key] = res;
}

int main(int argc, char** argv) {
    if (argc < 4) { fprintf(stderr, "Usage: %s lm sm a,b ...\n", argv[0]); return 1; }
    lm = atoi(argv[1]); sm = atoi(argv[2]);
    init_pair_tables();
    int K0 = getenv("KK") ? atoi(getenv("KK")) : 587;
    size_t pred = getenv("PRED") ? atoll(getenv("PRED")) : 700000000ull;
    size_t init_pow = getenv("INIT_POW") ? atoll(getenv("INIT_POW")) : 20;
    bool VERBOSE = getenv("VERB") != nullptr;
    bool NOK = getenv("NOK") != nullptr;
    bool ONLY_COUNT = getenv("ONLY_COUNT") != nullptr;
    bool FORCE_DS = getenv("FORCE_DS") != nullptr;

    for (int ia = 3; ia < argc; ia++) {
        sscanf(argv[ia], "%d,%d", &a_, &b_);
        d_ = b_ - a_;
        if (b_ > 19) { printf("{0,%d,%d}: b > 19 not supported in 64-bit slot!\n", a_, b_); continue; }
        if (__gcd(a_, b_) != 1) { printf("{0,%d,%d}: gcd > 1, skip\n", a_, b_); continue; }
        int mods[3] = {a_, d_, b_};
        auto t0 = clock();

        MM = (1u << b_) - 1u; ma_m = (1u << a_) - 1u; md_m = (1u << d_) - 1u;
        T_m = (1u << (a_ - 1)) | (1u << (b_ - 1));
        OBR_T.resize(1u << b_);
        for (u q = 0; q < (1u << b_); q++) {
            u r = 0; for (int i = 0; i < b_; i++) r |= (q >> i & 1) << (b_ - 1 - i);
            OBR_T[q] = r;
        }

        // Phase 1: Initial b+1 columns in 8-byte open-addressing hash table!
        // Slot layout: [0..18] Q | [19..37] F | [38..39] fl | [40..51] mask (12b, !=0) | [52..57] mn (6b) | [58..63] mx (6b)
        static constexpr U P1_KMASK = (1ull << 40) - 1ull;
        struct Phase1Hash {
            vector<U> tab; size_t n = 0, cap = 0, mask = 0;
            void init(size_t pw = 16) { cap = 1ull << pw; mask = cap - 1; n = 0; tab.assign(cap, 0ull); }
            static inline size_t h(U k) { k ^= k >> 23; k *= 0x9E3779B97F4A7C15ull; k ^= k >> 29; return (size_t)k; }
            void grow() {
                size_t ncap = cap * 2, nmask = ncap - 1;
                vector<U> nt(ncap, 0ull);
                for (size_t i = 0; i < cap; i++) {
                    U w = tab[i]; if (!w) continue;
                    size_t p = h(w & P1_KMASK) & nmask;
                    while (nt[p]) p = (p + 1) & nmask;
                    nt[p] = w;
                }
                tab.swap(nt); cap = ncap; mask = nmask;
            }
            inline void add(U key40, uint16_t m, unsigned mn, unsigned mx) {
                if (n * 10 >= cap * 7) grow();
                size_t p = h(key40) & mask;
                while (true) {
                    U w = tab[p];
                    if (!w) {
                        tab[p] = key40 | ((U)m << 40) | ((U)mn << 52) | ((U)mx << 58);
                        n++; return;
                    }
                    if ((w & P1_KMASK) == key40) {
                        uint16_t om = (uint16_t)((w >> 40) & 0xFFFull);
                        unsigned omn = (unsigned)((w >> 52) & 63u), omx = (unsigned)((w >> 58) & 63u);
                        tab[p] = key40 | ((U)(om | m) << 40) | ((U)min(omn, mn) << 52) | ((U)max(omx, mx) << 58);
                        return;
                    }
                    p = (p + 1) & mask;
                }
            }
            void clear() { vector<U>().swap(tab); n = cap = 0; }
        };
        Phase1Hash A, B; A.init(16);
        {
            u occ_mask = MM & ~T_m;
            for (u Q = 0; Q <= MM; Q++) {
                int s0 = __builtin_popcount(Q & occ_mask);
                if (s0 > min(sm, 5)) continue;
                U fl = (U)(((Q >> (a_ - 1)) & 1) | (((Q >> (b_ - 1)) & 1) << 1));
                for (int o = 4; o < 8; o++) {
                    u Q2, F2; if (!hod(Q, 0, o, Q2, F2)) continue;
                    int l0 = cost(o);
                    if (l0 > lm || l0 + s0 > sm) continue;
                    uint16_t m2 = otsech12(Q2, F2, (uint16_t)(1u << pair_to_bit[l0 * 6 + s0]));
                    if (!m2) continue;
                    U key40 = (U)Q2 | ((U)F2 << 19) | (fl << 38);
                    A.add(key40, m2, 1u, 1u);
                }
            }
            bool ok_init = true;
            for (int x = 1; x <= b_; x++) {
                size_t next_pw = 16;
                while ((1ull << next_pw) < A.n * 3 && next_pw < 30) next_pw++;
                B.init(next_pw);
                for (size_t sl = 0; sl < A.cap; sl++) {
                    U w = A.tab[sl]; if (!w) continue;
                    u Q = (u)(w & MM), F = (u)((w >> 19) & MM);
                    unsigned fl = (unsigned)((w >> 38) & 3u);
                    uint16_t vm = (uint16_t)((w >> 40) & 0xFFFull);
                    unsigned vmn = (unsigned)((w >> 52) & 63u), vmx = (unsigned)((w >> 58) & 63u);
                    for (int o = 0; o < 8; o++) {
                        u Q2, F2; if (!hod(Q, F, o, Q2, F2)) continue;
                        int r = (o >> 1) & 1, ds = 0;
                        if (x == a_) { int v = (int)(fl & 1) + r - 1; if (v < 0) continue; ds = v; }
                        else if (x == b_) { int v = (int)((fl >> 1) & 1) + r - 1; if (v < 0) continue; ds = v; }
                        else ds = r;
                        uint16_t m2 = 0; int dl = cost(o);
                        for (int i = 0; i < NP; i++) if (vm >> i & 1) {
                            int nl = bit_l[i] + dl, ns = bit_s[i] + ds;
                            if (nl <= lm && nl + ns <= sm) m2 |= 1u << pair_to_bit[nl * 6 + ns];
                        }
                        m2 = otsech12(Q2, F2, m2);
                        if (!m2) continue;
                        U fl2 = (x == b_) ? 0ull : (x >= a_ ? (U)(fl & 2u) : (U)fl);
                        U key40 = (U)Q2 | ((U)F2 << 19) | (fl2 << 38);
                        unsigned e = (unsigned)(o >> 2);
                        B.add(key40, m2, vmn + e, vmx + e);
                    }
                }
                A.tab.swap(B.tab); swap(A.n, B.n); swap(A.cap, B.cap); swap(A.mask, B.mask);
                B.clear();
                if (A.n > pred) { ok_init = false; break; }
            }
            if (!ok_init) { printf("{0,%d,%d} (%d,%d): slishkom mnogo v NACH\n", a_, b_, lm, sm); A.clear(); fflush(stdout); continue; }
            if (VERBOSE) { fprintf(stderr, "  [phase1] init=%zu (%.1fs)\n", A.n, (clock() - t0) / 1e6); fflush(stderr); }
        }

        // Phase 2: Forward BFS in 8-byte Hash64!
        Hash64 H; H.init(init_pow);
        vector<array<U, 4>> raw_na; raw_na.reserve(A.n);
        deque<U> och;
        for (size_t sl = 0; sl < A.cap; sl++) {
            U w = A.tab[sl]; if (!w) continue;
            U k = w & KEY_MASK;
            uint16_t vm = (uint16_t)((w >> 40) & 0xFFFull);
            unsigned vmn = (unsigned)((w >> 52) & 63u), vmx = (unsigned)((w >> 58) & 63u);
            raw_na.push_back({k, (U)vm, (U)vmn, (U)vmx});
            if (H.add_vp(k, vm)) och.push_back(k);
        }
        A.clear();
        bool ok_fwd = true;
        while (!och.empty()) {
            U k = och.front(); och.pop_front();
            if (H.n > pred) { ok_fwd = false; break; }
            size_t sl = H.find_slot(k);
            U w = H.tab[sl];
            H.tab[sl] = w & ~INQ_BIT; // mark popped!
            uint16_t m = (uint16_t)((w >> VP_SHIFT) & MASK12);
            u Q = (u)(k & MM), F = (u)(k >> 19);
            for (int o = 0; o < 8; o++) {
                u Q2, F2; if (!hod(Q, F, o, Q2, F2)) continue;
                uint16_t r = otsech12(Q2, F2, SDV_DL[cost(o)][m]);
                if (!r) continue;
                U k2 = (U)Q2 | ((U)F2 << 19);
                if (H.add_vp(k2, r)) och.push_back(k2);
            }
        }
        if (!ok_fwd) {
            printf("{0,%d,%d} (%d,%d): slishkom mnogo sostoyanij (>%zu, %.1fs)\n", a_, b_, lm, sm, pred, (clock() - t0) / 1e6);
            H.clear(); fflush(stdout); continue;
        }
        size_t n_fwd = H.n; double t_fwd = (clock() - t0) / 1e6;
        if (VERBOSE) { fprintf(stderr, "  [phase2] fwd=%zu cap=%zu (%.1fs)\n", n_fwd, H.cap, t_fwd); fflush(stderr); }

        // Phase 3: On-the-fly Backward BFS (uses slot indices + INQ_BIT, zero extra arrays!)
        assert(H.cap <= (1ull << 32) - 1ull);
        deque<uint32_t> bq;
        for (size_t sl = 0; sl < H.cap; sl++) {
            U w = H.tab[sl]; if (!w) continue;
            w &= ~INQ_BIT;
            u Q = (u)(w & MM), F = (u)((w >> 19) & MM);
            uint16_t km = 0;
            for (int o = 4; o < 8; o++) {
                u Q2, F2; if (!hod(Q, F, o, Q2, F2)) continue;
                int ce = 0;
                for (int y = 1; y <= b_; y++) ce += (int)(Q >> (y - 1) & 1) + (int)(F2 >> (y - 1) & 1) - (int)(T_m >> (y - 1) & 1);
                if (ce <= 5 && cost(o) <= lm && cost(o) + ce <= sm) km |= 1u << pair_to_bit[cost(o) * 6 + ce];
            }
            if (km) { H.tab[sl] = w | ((U)km << NZ_SHIFT) | INQ_BIT; bq.push_back((uint32_t)sl); }
            else H.tab[sl] = w;
        }
        while (!bq.empty()) {
            size_t sl = bq.front(); bq.pop_front();
            U w = H.tab[sl];
            H.tab[sl] = w & ~INQ_BIT;
            u Q2 = (u)(w & MM), F2 = (u)((w >> 19) & MM);
            uint16_t m = (uint16_t)((w >> NZ_SHIFT) & MASK12);
            int q = Q2 & 1;
            for (int q_hi = 0; q_hi < 2; q_hi++) {
                u Q = (Q2 >> 1) | ((u)q_hi << (b_ - 1));
                for (int e = 0; e < 2; e++) {
                    u mask = e ? (T_m & ~Q) : 0u;
                    if (mask & ~F2) continue;
                    u remF2 = F2 & ~mask;
                    if (remF2 >> (b_ - 1)) continue;
                    u fixed_F_hi = remF2 << 1;
                    bool a_free = (mask >> (a_ - 1)) & 1;
                    for (int r = 0; r < 2; r++) {
                        if (e && !q && !r) continue;
                        int o = q | (r << 1) | (e << 2);
                        uint16_t m_prev = SDV_DL[cost(o)][m];
                        if (!m_prev) continue;
                        for (int fa = 0; fa <= (a_free ? 1 : 0); fa++) {
                            u F_hi = fixed_F_hi | (fa ? (1u << a_) : 0u);
                            for (int f0 = 0; f0 <= r; f0++) {
                                size_t psl = H.find_slot((U)Q | ((U)(F_hi | (u)f0) << 19));
                                if (psl != ~size_t(0)) {
                                    U pw = H.tab[psl];
                                    uint16_t old_nz = (uint16_t)((pw >> NZ_SHIFT) & MASK12);
                                    if (m_prev & ~old_nz) {
                                        bool push = !(pw & INQ_BIT);
                                        H.tab[psl] = pw | ((U)m_prev << NZ_SHIFT) | INQ_BIT;
                                        if (push) bq.push_back((uint32_t)psl);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // Phase 4: Extract compact live graph!
        // Overwrite upper 26 bits [38..63] of H.tab[sl] with live_id (1..n) or DEAD_ID (non-zero sentinel so linear probing never breaks on key==0!)
        static constexpr uint32_t DEAD_ID = (1u << 26) - 1u;
        vector<U> live_ky; vector<uint16_t> nz12, kon12;
        int n = 0;
        for (size_t sl = 0; sl < H.cap; sl++) {
            U w = H.tab[sl]; if (!w) continue;
            uint16_t vp_m = (uint16_t)((w >> VP_SHIFT) & MASK12);
            uint16_t nz_m = (uint16_t)((w >> NZ_SHIFT) & MASK12);
            if (COMPAT[vp_m] & nz_m) {
                live_ky.push_back(w & KEY_MASK);
                nz12.push_back(nz_m);
                n++;
                assert((uint32_t)n < DEAD_ID);
                H.tab[sl] = (w & KEY_MASK) | ((U)n << VP_SHIFT);
            } else {
                H.tab[sl] = (w & KEY_MASK) | ((U)DEAD_ID << VP_SHIFT);
            }
        }
        if (ONLY_COUNT) {
            printf("{0,%d,%d} (%d,%d): fwd %zu (%.1fs), zhivyh %d (graf %.1fs)\n",
                   a_, b_, lm, sm, n_fwd, t_fwd, n, (clock() - t0) / 1e6);
            H.clear(); fflush(stdout); continue;
        }
        vector<array<int, 8>> go(n); kon12.assign(n, 0);
        for (int x = 0; x < n; x++) {
            u Q = (u)(live_ky[x] & MM), F = (u)(live_ky[x] >> 19);
            for (int o = 0; o < 8; o++) {
                u Q2, F2; go[x][o] = -1;
                if (!hod(Q, F, o, Q2, F2)) continue;
                size_t sl2 = H.find_slot((U)Q2 | ((U)F2 << 19));
                if (sl2 != ~size_t(0)) {
                    uint32_t id2 = (uint32_t)(H.tab[sl2] >> VP_SHIFT);
                    if (id2 > 0 && id2 != DEAD_ID) go[x][o] = (int)id2 - 1;
                }
            }
            for (int o = 4; o < 8; o++) {
                u Q2, F2; if (!hod(Q, F, o, Q2, F2)) continue;
                int ce = 0;
                for (int y = 1; y <= b_; y++) ce += (int)(Q >> (y - 1) & 1) + (int)(F2 >> (y - 1) & 1) - (int)(T_m >> (y - 1) & 1);
                if (ce <= 5 && cost(o) <= lm && cost(o) + ce <= sm) kon12[x] |= 1u << pair_to_bit[cost(o) * 6 + ce];
            }
        }
        vector<array<int, 4>> na;
        for (auto& t : raw_na) {
            size_t sl = H.find_slot(t[0]);
            if (sl != ~size_t(0)) {
                uint32_t id = (uint32_t)(H.tab[sl] >> VP_SHIFT);
                if (id > 0 && id != DEAD_ID) na.push_back({(int)id - 1, (int)t[1], (int)t[2], (int)t[3]});
            }
        }
        H.clear(); vector<U>().swap(live_ky); vector<array<U, 4>>().swap(raw_na);
        double t_graph = (clock() - t0) / 1e6;
        if (VERBOSE) { fprintf(stderr, "  [phase4] live=%d (%.1fs)\n", n, t_graph); fflush(stderr); }

        // dop_m and kon_m in compact 12-bit encoding (uint16_t = 2 bytes/state!)
        vector<uint16_t> dop_m(n, 0), kon_m(n, 0);
        for (int i = 0; i < n; i++) {
            dop_m[i] = COMPAT[nz12[i]];
            kon_m[i] = COMPAT[kon12[i]];
        }
        vector<uint16_t>().swap(nz12); vector<uint16_t>().swap(kon12);

        // SCCs of 0-cost edges
        vector<int> num(n, 0), low(n), comp(n, -1), st, cs; vector<char> it(n, 0);
        int cnt = 0, nc = 0;
        for (int r = 0; r < n; r++) if (!num[r]) {
            cs.push_back(r); num[r] = low[r] = ++cnt; st.push_back(r);
            while (!cs.empty()) {
                int x = cs.back();
                if (it[x] < 8) {
                    int o = it[x]++; if (cost(o)) continue;
                    int w = go[x][o]; if (w < 0) continue;
                    if (!num[w]) { num[w] = low[w] = ++cnt; st.push_back(w); cs.push_back(w); }
                    else if (comp[w] < 0) low[x] = min(low[x], num[w]);
                } else {
                    cs.pop_back();
                    if (low[x] == num[x]) { int w; do { w = st.back(); st.pop_back(); comp[w] = nc; } while (w != x); nc++; }
                    if (!cs.empty()) low[cs.back()] = min(low[cs.back()], low[x]);
                }
            }
        }
        vector<int>().swap(num); vector<int>().swap(low); vector<char>().swap(it);
        vector<int> beg(nc + 1, 0), ord(n);
        for (int i = 0; i < n; i++) beg[comp[i] + 1]++;
        for (int k = 0; k < nc; k++) beg[k + 1] += beg[k];
        { vector<int> w(beg.begin(), beg.end() - 1); for (int i = 0; i < n; i++) ord[w[comp[i]]++] = i; }

        vector<CyInfo> ci(nc);
        bool weird = false, all_D_eq_S = true, has_any_solid = false;
        for (int k = 0; k < nc; k++) {
            int y0 = ord[beg[k]], y = y0; bool ok = true, cyc = false;
            do {
                int nxt = -1, bo = -1, sk = 0;
                for (int o = 0; o < 8; o++) if (!cost(o)) {
                    int w = go[y][o]; if (w >= 0 && comp[w] == k) { nxt = w; bo = o; sk++; }
                }
                if (sk > 1) { ok = false; break; } if (nxt < 0) break;
                cyc = true; ci[k].st.push_back(y); ci[k].o.push_back(bo);
                ci[k].len++; ci[k].F += bo >> 2; ci[k].D += bo & 1; ci[k].S += (bo >> 1) & 1;
                y = nxt;
            } while (y != y0);
            if (!ok || (cyc && ci[k].len != beg[k + 1] - beg[k])) { weird = true; break; }
            if (!cyc) continue;
            int L = ci[k].len;
            if (ci[k].D != ci[k].S) all_D_eq_S = false;
            double rho = (double)ci[k].F / L, rhoD = (double)ci[k].D / L, rhoS = (double)ci[k].S / L;
            {
                double p=0,mx=0,mn=0,pD=0,mxD=0,mnD=0,pS=0,mxS=0,mnS=0;
                for (int j = 0; j < L; j++) {
                    p += (ci[k].o[j] >> 2) - rho; mx = max(mx, p); mn = min(mn, p);
                    pD += (ci[k].o[j] & 1) - rhoD; mxD = max(mxD, pD); mnD = min(mnD, pD);
                    pS += ((ci[k].o[j] >> 1) & 1) - rhoS; mxS = max(mxS, pS); mnS = min(mnS, pS);
                }
                ci[k].dev_tot = mx - mn; ci[k].dev_Dtot = mxD - mnD; ci[k].dev_Stot = mxS - mnS;
            }
            for (int mi = 0; mi < 3; mi++) {
                int m = mods[mi], Per = L / __gcd(L, m) * m;
                vector<int> fc(m, 0), dc(m, 0), sc(m, 0);
                for (int j = 0; j < Per; j++) {
                    int bo = ci[k].o[j % L];
                    if (bo >> 2) fc[j % m]++; if (bo & 1) dc[j % m]++; if ((bo >> 1) & 1) sc[j % m]++;
                }
                bool uF = true, uDS = true;
                for (int r = 1; r < m; r++) { if (fc[r] != fc[0]) uF = false; if (dc[r] != dc[0] || sc[r] != sc[0]) uDS = false; }
                if (uF) {
                    double mx_d = 0;
                    for (int r = 0; r < m; r++) {
                        double p=0,mx=0,mn=0;
                        for (int j = 0; j < Per; j++) { p += (((j%m==r)&&(ci[k].o[j%L]>>2))?1.0:0.0) - rho/m; mx=max(mx,p); mn=min(mn,p); }
                        mx_d = max(mx_d, mx - mn);
                    }
                    ci[k].dev_1[mi] = mx_d;
                }
                if (uDS) {
                    double mxD=0, mxS=0;
                    for (int r = 0; r < m; r++) {
                        double pD=0,aD=0,bD=0,pS=0,aS=0,bS=0;
                        for (int j = 0; j < Per; j++) {
                            int bo = ci[k].o[j % L];
                            pD += (((j%m==r)&&(bo&1))?1.0:0.0) - rhoD/m; aD=max(aD,pD); bD=min(bD,pD);
                            pS += (((j%m==r)&&((bo>>1)&1))?1.0:0.0) - rhoS/m; aS=max(aS,pS); bS=min(bS,pS);
                        }
                        mxD = max(mxD, aD - bD); mxS = max(mxS, aS - bS);
                    }
                    ci[k].dev_D1[mi] = mxD; ci[k].dev_S1[mi] = mxS;
                }
            }
            if (ci[k].F == 0) ci[k].kind = 1;
            else if (ci[k].F == L) {
                ci[k].kind = 2; has_any_solid = true;
                if (L != 2 || ci[k].D != 1 || ci[k].S != 1) { weird = true; break; }
                ci[k].sol_d_par = (ci[k].o[0] & 1) ? 1 : 2;
            } else {
                bool da = (a_ % L == 0), dd = (d_ % L == 0), db = (b_ % L == 0);
                if (da && !dd && !db) ci[k].kind = 3;
                else if (dd && !da && !db) ci[k].kind = 4;
                else if (db && !da && !dd) ci[k].kind = 5;
                else { weird = true; break; }
                int m = mods[ci[k].kind - 3];
                for (int j = 0; j < m; j++) {
                    int bo = ci[k].o[j % L];
                    if (bo & 1) ci[k].d_mask_bits |= 1u << j;
                    if ((bo >> 1) & 1) ci[k].s_mask_bits |= 1u << j;
                }
                if (m % 2 == 1) {
                    int Per2 = 2 * L; double mx_p = 0;
                    for (int par0 = 0; par0 < 2; par0++) {
                        double p=0,mx=0,mn=0;
                        for (int j = 0; j < Per2; j++) {
                            int bo = ci[k].o[j % L], parity = (par0 + j) & 1;
                            int hit = ((bo & 1) && parity == 1) + (((bo >> 1) & 1) && parity == 0);
                            p += hit - 0.5 * (bo >> 2); mx = max(mx, p); mn = min(mn, p);
                        }
                        mx_p = max(mx_p, mx - mn);
                    }
                    ci[k].dev_par = mx_p;
                }
            }
        }
        if (weird) { printf("{0,%d,%d}: weird cycle!\n", a_, b_); continue; }

        // net_kuska (only if solid exists!)
        vector<vector<signed char>> gL(NP), gR(NP);
        if (has_any_solid) {
            vector<vector<signed char>> fL(NP, vector<signed char>(nc, -1)), fR(NP, vector<signed char>(nc, -1));
            for (int p = 0; p < NP; p++) { gL[p].assign(nc, -1); gR[p].assign(nc, -1); }
            for (auto& t : na) for (int p = 0; p < NP; p++) if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1)) {
                int k = comp[t[0]];
                fL[p][k] = max<int>(fL[p][k], NOK ? 26 : min(26, t[3]));
                gL[p][k] = max<int>(gL[p][k], NOK ? 26 : (t[2] < b_ + 1 ? min(26, t[3]) : 0));
            }
            auto kus_step = [&](int k, signed char& Fv, signed char& Gv) {
                if (NOK) { if (ci[k].kind == 2) Fv = Gv = 26; return; }
                if (ci[k].kind == 1) Gv = max(Gv, Fv);
                else if (ci[k].kind >= 3) Fv = Gv = 26;
                else if (ci[k].kind == 2) Fv = max<int>(Fv, Gv >= 26 ? 26 : min(26, Gv + 20 + 4 * Gv));
            };
            for (int s0 = 0; s0 <= min(5, sm); s0++) for (int l = 0; l <= lm && l + s0 <= sm; l++) {
                int p = pair_to_bit[l * 6 + s0];
                for (int k = nc - 1; k >= 0; k--) {
                    if (fL[p][k] < 0) continue;
                    kus_step(k, fL[p][k], gL[p][k]);
                    for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                        int y = ord[ii];
                        for (int o = 0; o < 8; o++) {
                            int w = go[y][o]; if (w < 0) continue;
                            int q = cost(o); if (!q && comp[w] == k) continue;
                            int l2 = l + q; if (l2 > lm || l2 + s0 > sm) continue;
                            int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1)) continue;
                            int kw = comp[w], e = o >> 2;
                            fL[p2][kw] = max<int>(fL[p2][kw], NOK ? 26 : min(26, fL[p][k] + e));
                            gL[p2][kw] = max<int>(gL[p2][kw], NOK ? 26 : (e ? gL[p][k] : fL[p][k]));
                        }
                    }
                }
            }
            for (int s0 = min(5, sm); s0 >= 0; s0--) for (int l = min(lm, sm - s0); l >= 0; l--) {
                int p = pair_to_bit[l * 6 + s0];
                for (int k = 0; k < nc; k++) {
                    signed char fv = -1, gv = -1;
                    for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                        int y = ord[ii]; if (!(dop_m[y] >> p & 1)) continue;
                        if (kon_m[y] >> p & 1) { fv = max<int>(fv, NOK ? 26 : 1); gv = max<int>(gv, NOK ? 26 : 0); }
                        for (int o = 0; o < 8; o++) {
                            int w = go[y][o]; if (w < 0) continue;
                            int q = cost(o); if (!q && comp[w] == k) continue;
                            int l2 = l + q; if (l2 > lm || l2 + s0 > sm) continue;
                            int p2 = pair_to_bit[l2 * 6 + s0], kw = comp[w];
                            if (fR[p2][kw] < 0) continue;
                            int e = o >> 2;
                            fv = max<int>(fv, NOK ? 26 : min(26, fR[p2][kw] + e));
                            gv = max<int>(gv, NOK ? 26 : (e ? gR[p2][kw] : fR[p2][kw]));
                        }
                    }
                    if (fv < 0) continue;
                    fR[p][k] = fv; gR[p][k] = gv; kus_step(k, fR[p][k], gR[p][k]);
                }
            }
        }
        auto is_mid_sol = [&](int p, int k) -> bool { return ci[k].kind == 2 && has_any_solid && gL[p][k] >= 26 && gR[p][k] >= 26; };

        int even_idx = (a_ % 2 == 0) ? 0 : (d_ % 2 == 0 ? 1 : 2);
        int m_even = mods[even_idx];

        // STEP 1: Reachable signatures
        auto swap2 = [](int x) { return ((x & 1) << 1) | ((x >> 1) & 1); };
        auto rot_sig = [&](int sig) { return (sig & 7) | (swap2((sig >> 3) & 3) << 3) | (swap2((sig >> 5) & 3) << 5); };
        auto rot_bs = [&](const bitset<128>& bs) { bitset<128> r; for (int s = 0; s < 128; s++) if (bs[s]) r[rot_sig(s)] = 1; return r; };
        bitset<128> sig_fin;
        {
            vector<vector<bitset<128>>> sig_dp(lm + 1);
            for (int s0 = 0; s0 <= min(5, sm); s0++) {
                int lmax = min(lm, sm - s0);
                for (int l = 0; l <= lmax; l++) sig_dp[l].assign(n, bitset<128>());
                for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                    int p = pair_to_bit[l * 6 + s0];
                    if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1)) sig_dp[l][t[0]][0] = 1;
                }
                for (int l = 0; l <= lmax; l++) {
                    int p = pair_to_bit[l * 6 + s0];
                    for (int k = nc - 1; k >= 0; k--) {
                        if (ci[k].kind >= 1) {
                            int L = ci[k].len; bitset<128> U0;
                            for (int j = 0; j < L; j++) if (sig_dp[l][ci[k].st[j]].any())
                                U0 |= ((L - j) & 1) ? rot_bs(sig_dp[l][ci[k].st[j]]) : sig_dp[l][ci[k].st[j]];
                            if (U0.none()) continue;
                            if (L & 1) U0 |= rot_bs(U0);
                            int addF = 0, addSol = 0, addEp = 0;
                            if (is_mid_sol(p, k)) addSol = ci[k].sol_d_par;
                            else if (ci[k].kind >= 3) {
                                int mi = ci[k].kind - 3; addF = 1 << mi;
                                if (mi == even_idx) for (int j = 0; j < L; j++) {
                                    if (ci[k].o[j] & 1) addEp |= 1 << (j & 1);
                                    if ((ci[k].o[j] >> 1) & 1) addEp |= 1 << (1 - (j & 1));
                                }
                            }
                            if (addF || addSol || addEp) {
                                bitset<128> U1;
                                for (int s = 0; s < 128; s++) if (U0[s])
                                    U1[(s & 7) | addF | ((((s >> 3) & 3) | addSol) << 3) | ((((s >> 5) & 3) | addEp) << 5)] = 1;
                                U0 = U1;
                            }
                            if (L & 1) U0 |= rot_bs(U0);
                            for (int j = 0; j < L; j++) sig_dp[l][ci[k].st[j]] = (j & 1) ? rot_bs(U0) : U0;
                        }
                        for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                            int y = ord[ii]; if (sig_dp[l][y].none()) continue;
                            if (kon_m[y] >> p & 1) for (int s = 0; s < 128; s++) if (sig_dp[l][y][s]) sig_fin[min(s, rot_sig(s))] = 1;
                            for (int o = 0; o < 8; o++) {
                                int w = go[y][o]; if (w < 0) continue;
                                int q = cost(o); if (!q && comp[w] == k) continue;
                                int l2 = l + q; if (l2 > lmax) continue;
                                int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1)) continue;
                                sig_dp[l2][w] |= rot_bs(sig_dp[l][y]);
                            }
                        }
                    }
                    vector<bitset<128>>().swap(sig_dp[l]);
                }
            }
        }

        bool both_sol = false;
        set<tuple<int, int, int>> uniq_buckets;
        int need_sol[2] = {0, 0};
        for (int s = 0; s < 128; s++) if (sig_fin[s]) {
            int F = s & 7, sol = (s >> 3) & 3, ep = (s >> 5) & 3;
            if (sol == 3) both_sol = true;
            if (sol == 2) { sol = 1; ep = swap2(ep); }
            else if (sol == 0 && ep == 2) ep = 1;
            uniq_buckets.insert({F, sol, ep});
            need_sol[sol] |= F;
        }
        if (both_sol) {
            printf("{0,%d,%d} (%d,%d) [fwd %zu, zhivyh %d, %.1fs]: BOTH SOLID PARITIES REACHABLE!\n",
                   a_, b_, lm, sm, n_fwd, n, (clock() - t0) / 1e6);
            continue;
        }

        // STEP 2: ONE-PASS exact fin_ac per (sol_flag, mi)
        // If m >= 7 && !has_any_solid, track pure U_F (uint32_t) — much smaller antichains!
        bool mod_only_F[2][3] = {};
        vector<uint64_t> all_fin_ac[2][3][8];
        for (int sol_flag = 0; sol_flag < 2; sol_flag++) {
            for (int mi = 0; mi < 3; mi++) if (need_sol[sol_flag] >> mi & 1) {
                int m = mods[mi];
                bool only_F = (!FORCE_DS && m >= 7 && !(sol_flag == 1 && mi == even_idx));
                if (VERBOSE) { fprintf(stderr, "  [step2] sol=%d m=%d only_F=%d\n", sol_flag, m, (int)only_F); fflush(stderr); }
                mod_only_F[sol_flag][mi] = only_F;
                bool track_sp = (sol_flag == 1 && mi == even_idx);
                auto ok_scc = [&](int p, int k) -> bool { return !(sol_flag == 0 && is_mid_sol(p, k)); };
                vector<int> sub_list; int sub_id[32]; memset(sub_id, -1, sizeof(sub_id));
                if (sol_flag == 0) { for (int fm = 0; fm < 8; fm++) { sub_id[fm] = sub_list.size(); sub_list.push_back(fm); } }
                else if (!track_sp) { for (int smk = 0; smk < 16; smk++) { sub_id[smk] = sub_list.size(); sub_list.push_back(smk); } }
                else { for (int smk = 0; smk < 32; smk++) if (((smk >> 3) & 3) <= 2) { sub_id[smk] = sub_list.size(); sub_list.push_back(smk); } }
                int NS = sub_list.size();
                auto shift_sub = [&](int smk, int step) -> int {
                    if (!track_sp || !(step & 1)) return smk;
                    return (smk & 7) | (swap2((smk >> 3) & 3) << 3);
                };

                AcTable ac; ac.init(m, only_F);
                vector<vector<int>> W(lm + 1);
                for (int s0 = 0; s0 <= min(5, sm); s0++) {
                    int lmax = min(lm, sm - s0);
                    for (int l = 0; l <= lmax; l++) W[l].assign((size_t)n * NS, -1);
                    for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                        int p = pair_to_bit[l * 6 + s0];
                        if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_scc(p, comp[t[0]]))
                            W[l][(size_t)t[0] * NS + sub_id[0]] = 0;
                    }
                    for (int l = 0; l <= lmax; l++) {
                        int p = pair_to_bit[l * 6 + s0];
                        for (int k = nc - 1; k >= 0; k--) {
                            if (!ok_scc(p, k)) continue;
                            if (ci[k].kind >= 1) {
                                int L = ci[k].len;
                                int add_bit = (ci[k].kind >= 3) ? (1 << (ci[k].kind - 3)) :
                                              (is_mid_sol(p, k) ? (track_sp ? (ci[k].sol_d_par << 3) : 8) : 0);
                                vector<vector<uint64_t>> A(NS); bool any = false;
                                for (int j = 0; j < L; j++) {
                                    int y = ci[k].st[j];
                                    for (int si = 0; si < NS; si++) {
                                        int id = W[l][(size_t)y * NS + si]; if (id < 0) continue;
                                        any = true;
                                        int smk2 = shift_sub(sub_list[si], L - j) | add_bit;
                                        if (track_sp && ((smk2 >> 3) & 3) == 3) continue;
                                        for (uint64_t x : ac.S[id]) ac_add64(A[sub_id[smk2]], ac.rot_one(x, L - j));
                                    }
                                }
                                if (any) {
                                    int g = __gcd(L, m);
                                    uint64_t cyc_bits = 0ull;
                                    if (ci[k].kind == 3 + mi) {
                                        cyc_bits = only_F ? (uint64_t)(ci[k].d_mask_bits | ci[k].s_mask_bits)
                                                          : pack_ds(ci[k].d_mask_bits, ci[k].s_mask_bits, m);
                                    }
                                    vector<vector<uint64_t>> B(NS);
                                    for (int si = 0; si < NS; si++) if (!A[si].empty())
                                        for (int t = 0; t < m / g; t++) {
                                            int si_t = sub_id[shift_sub(sub_list[si], t * g)];
                                            for (uint64_t x : A[si]) ac_add64(B[si_t], ac.rot_one(x | cyc_bits, t * g) | cyc_bits);
                                        }
                                    for (int j = 0; j < L; j++) {
                                        int y = ci[k].st[j];
                                        for (int si = 0; si < NS; si++) W[l][(size_t)y * NS + si] = -1;
                                        for (int si = 0; si < NS; si++) if (!B[si].empty()) {
                                            int si_j = sub_id[shift_sub(sub_list[si], j)];
                                            vector<uint64_t> tmp; tmp.reserve(B[si].size());
                                            for (uint64_t x : B[si]) tmp.push_back(ac.rot_one(x, j));
                                            int& dst = W[l][(size_t)y * NS + si_j];
                                            dst = ac.uni(dst, ac.get(std::move(tmp)));
                                        }
                                    }
                                }
                            }
                            for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                                int y = ord[ii];
                                if (kon_m[y] >> p & 1) {
                                    for (int fm = 1; fm < 8; fm++) if (fm >> mi & 1) {
                                        if (sol_flag == 0) {
                                            int id = W[l][(size_t)y * NS + sub_id[fm]];
                                            if (id >= 0) for (uint64_t x : ac.S[id]) {
                                                uint64_t best = x;
                                                for (int r = 1; r < m; r++) best = min(best, ac.rot_one(x, r));
                                                ac_add64(all_fin_ac[0][mi][fm], best);
                                            }
                                        } else if (!track_sp) {
                                            int id = W[l][(size_t)y * NS + sub_id[fm | 8]];
                                            if (id >= 0) for (uint64_t x : ac.S[id]) {
                                                uint64_t best = x;
                                                for (int r = 1; r < m; r++) best = min(best, ac.rot_one(x, r));
                                                ac_add64(all_fin_ac[1][mi][fm], best);
                                            }
                                        } else {
                                            for (int sp = 1; sp <= 2; sp++) {
                                                int id = W[l][(size_t)y * NS + sub_id[fm | (sp << 3)]]; if (id < 0) continue;
                                                for (uint64_t x : ac.S[id]) {
                                                    uint64_t x0 = (sp == 2) ? rot_ds(x, 1, m) : x, best = x0;
                                                    for (int r = 2; r < m; r += 2) best = min(best, rot_ds(x0, r, m));
                                                    ac_add64(all_fin_ac[1][mi][fm], best);
                                                }
                                            }
                                        }
                                    }
                                }
                                bool any_y = false;
                                for (int si = 0; si < NS; si++) if (W[l][(size_t)y * NS + si] >= 0) { any_y = true; break; }
                                if (!any_y) continue;
                                for (int o = 0; o < 8; o++) {
                                    int w = go[y][o]; if (w < 0) continue;
                                    int q = cost(o); if (!q && comp[w] == k) continue;
                                    int l2 = l + q; if (l2 > lmax) continue;
                                    int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_scc(p2, comp[w])) continue;
                                    for (int si = 0; si < NS; si++) {
                                        int id = W[l][(size_t)y * NS + si]; if (id < 0) continue;
                                        int& dst = W[l2][(size_t)w * NS + sub_id[shift_sub(sub_list[si], 1)]];
                                        dst = ac.uni(dst, ac.rot1(id));
                                    }
                                }
                            }
                        }
                        vector<int>().swap(W[l]); // free layer l immediately!
                    }
                }
                if (VERBOSE) { fprintf(stderr, "  [step2 done] sol=%d m=%d ac.S=%zu (%.1fs)\n", sol_flag, m, ac.S.size(), (clock()-t0)/1e6); fflush(stderr); }
            }
        }

        // Dv + Out (global F=7 first, auto-refine on failure)
        struct AuxRes { double d1=0, dt=0, dD1=0, dS1=0, dDt=0, dSt=0, oF1=0, oD1=-1, oS1=-1; };
        map<tuple<int, int, int>, AuxRes> aux_cache;

        auto get_aux = [&](int F_allow, int sol_flag, int mi, bool need_DS) -> const AuxRes& {
            auto key = make_tuple(F_allow, sol_flag, mi);
            auto itc = aux_cache.find(key);
            if (itc != aux_cache.end() && (!need_DS || itc->second.oD1 >= 0)) return itc->second;
            AuxRes& R = aux_cache[key];
            auto ok_scc = [&](int p, int k) -> bool {
                if (ci[k].kind >= 3 && !(F_allow >> (ci[k].kind - 3) & 1)) return false;
                if (sol_flag == 0 && is_mid_sol(p, k)) return false;
                return true;
            };
            int m = mods[mi];
            array<double, 6> best_dv = {0,0,0,0,0,0};
            vector<vector<array<double, 6>>> Dv(lm + 1);
            for (int s0 = 0; s0 <= min(5, sm); s0++) {
                int lmax = min(lm, sm - s0);
                for (int l = 0; l <= lmax; l++) Dv[l].assign(nc, {-1,-1,-1,-1,-1,-1});
                for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                    int p = pair_to_bit[l * 6 + s0], k = comp[t[0]];
                    if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_scc(p, k)) Dv[l][k] = {0,0,0,0,0,0};
                }
                for (int l = 0; l <= lmax; l++) {
                    int p = pair_to_bit[l * 6 + s0];
                    for (int k = nc - 1; k >= 0; k--) {
                        if (Dv[l][k][0] < 0 || !ok_scc(p, k)) continue;
                        bool ims = is_mid_sol(p, k);
                        if ((ci[k].kind >= 3 && ci[k].kind != 3 + mi) || ims) {
                            Dv[l][k][0] += ci[k].dev_1[mi]; Dv[l][k][1] += ci[k].dev_tot;
                            if (ci[k].kind >= 3 || (ims && mi != even_idx)) {
                                Dv[l][k][2] += ci[k].dev_D1[mi]; Dv[l][k][3] += ci[k].dev_S1[mi];
                                Dv[l][k][4] += ci[k].dev_Dtot; Dv[l][k][5] += ci[k].dev_Stot;
                            }
                        }
                        for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                            int y = ord[ii];
                            if (kon_m[y] >> p & 1) for (int z = 0; z < 6; z++) best_dv[z] = max(best_dv[z], Dv[l][k][z]);
                            for (int o = 0; o < 8; o++) {
                                int w = go[y][o]; if (w < 0) continue;
                                int q = cost(o); if (!q && comp[w] == k) continue;
                                int l2 = l + q; if (l2 > lmax) continue;
                                int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_scc(p2, comp[w])) continue;
                                for (int z = 0; z < 6; z++) Dv[l2][comp[w]][z] = max(Dv[l2][comp[w]][z], Dv[l][k][z]);
                            }
                        }
                    }
                }
            }
            R.d1=best_dv[0]; R.dt=best_dv[1]; R.dD1=best_dv[2]; R.dS1=best_dv[3]; R.dDt=best_dv[4]; R.dSt=best_dv[5];

            if (!need_DS) {
                int bF = 0;
                if (!has_any_solid) {
                    vector<vector<int8_t>> Z(lm + 1);
                    for (int s0 = 0; s0 <= min(5, sm); s0++) {
                        int lmax = min(lm, sm - s0);
                        for (int l = 0; l <= lmax; l++) Z[l].assign((size_t)n * m, -1);
                        for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                            int p = pair_to_bit[l * 6 + s0];
                            if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_scc(p, comp[t[0]])) {
                                for (int c = 0; c < m; c++) {
                                    int per = 0; for (int x = 0; x <= b_; x++) if (((x - (b_ + 1)) % m + m) % m == c) per++;
                                    int8_t& dst = Z[l][(size_t)t[0] * m + c];
                                    dst = max<int8_t>(dst, (int8_t)min(per, t[3]));
                                }
                            }
                        }
                        for (int l = 0; l <= lmax; l++) {
                            int p = pair_to_bit[l * 6 + s0];
                            for (int k = nc - 1; k >= 0; k--) {
                                if (!ok_scc(p, k)) continue;
                                if (ci[k].kind >= 1) {
                                    int L = ci[k].len, g = __gcd(L, m);
                                    vector<int8_t> X(m, -1), Y(m, -1);
                                    for (int j = 0; j < L; j++) {
                                        int y = ci[k].st[j];
                                        for (int c = 0; c < m; c++) {
                                            int8_t val = Z[l][(size_t)y * m + c]; if (val < 0) continue;
                                            X[((c - (L - j)) % m + m) % m] = max(X[((c - (L - j)) % m + m) % m], val);
                                        }
                                    }
                                    for (int c = 0; c < m; c++) if (X[c] >= 0)
                                        for (int t = 0; t < m / g; t++) Y[(c + t * g) % m] = max(Y[(c + t * g) % m], X[c]);
                                    for (int j = 0; j < L; j++) for (int c = 0; c < m; c++) Z[l][(size_t)ci[k].st[j] * m + ((c - j) % m + m) % m] = Y[c];
                                }
                                for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                                    int y = ord[ii];
                                    if (kon_m[y] >> p & 1) for (int c = 0; c < m; c++) if (Z[l][(size_t)y * m + c] >= 0)
                                        bF = max(bF, (int)Z[l][(size_t)y * m + c] + 1);
                                    bool any_z = false; for (int c = 0; c < m; c++) if (Z[l][(size_t)y * m + c] >= 0) { any_z = true; break; }
                                    if (!any_z) continue;
                                    for (int o = 0; o < 8; o++) {
                                        int w = go[y][o]; if (w < 0) continue;
                                        int q = cost(o); if (!q && comp[w] == k) continue;
                                        int l2 = l + q; if (l2 > lmax) continue;
                                        int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_scc(p2, comp[w])) continue;
                                        for (int c = 0; c < m; c++) {
                                            int8_t val = Z[l][(size_t)y * m + c]; if (val < 0) continue;
                                            int nv = (int)val + ((o >> 2) && c == 0 ? 1 : 0);
                                            assert(nv < 125);
                                            int8_t& dst = Z[l2][(size_t)w * m + (c + m - 1) % m];
                                            if (nv > dst) dst = (int8_t)nv;
                                        }
                                    }
                                }
                            }
                            vector<int8_t>().swap(Z[l]);
                        }
                    }
                } else {
                    vector<vector<int16_t>> Z(lm + 1);
                    for (int s0 = 0; s0 <= min(5, sm); s0++) {
                        int lmax = min(lm, sm - s0);
                        for (int l = 0; l <= lmax; l++) Z[l].assign((size_t)n * m, -1);
                        for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                            int p = pair_to_bit[l * 6 + s0];
                            if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_scc(p, comp[t[0]])) {
                                for (int c = 0; c < m; c++) {
                                    int per = 0; for (int x = 0; x <= b_; x++) if (((x - (b_ + 1)) % m + m) % m == c) per++;
                                    int16_t& dst = Z[l][(size_t)t[0] * m + c];
                                    dst = max<int16_t>(dst, (int16_t)min(per, t[3]));
                                }
                            }
                        }
                        for (int l = 0; l <= lmax; l++) {
                            int p = pair_to_bit[l * 6 + s0];
                            for (int k = nc - 1; k >= 0; k--) {
                                if (!ok_scc(p, k)) continue;
                                if (ci[k].kind >= 1) {
                                    int L = ci[k].len, g = __gcd(L, m);
                                    vector<int16_t> X(m, -1), Y(m, -1);
                                    for (int j = 0; j < L; j++) {
                                        int y = ci[k].st[j];
                                        for (int c = 0; c < m; c++) {
                                            int16_t val = Z[l][(size_t)y * m + c]; if (val < 0) continue;
                                            X[((c - (L - j)) % m + m) % m] = max(X[((c - (L - j)) % m + m) % m], val);
                                        }
                                    }
                                    for (int c = 0; c < m; c++) if (X[c] >= 0)
                                        for (int t = 0; t < m / g; t++) Y[(c + t * g) % m] = max(Y[(c + t * g) % m], X[c]);
                                    if (ci[k].kind == 2 && has_any_solid && (gL[p][k] < 26 || gR[p][k] < 26)) {
                                        int lim = 20 + 4 * min(gL[p][k] < 26 ? (int)gL[p][k] : 99, gR[p][k] < 26 ? (int)gR[p][k] : 99);
                                        int16_t addF = (int16_t)((lim + m - 1) / m);
                                        for (int c = 0; c < m; c++) if (Y[c] >= 0) Y[c] += addF;
                                    }
                                    for (int j = 0; j < L; j++) for (int c = 0; c < m; c++) Z[l][(size_t)ci[k].st[j] * m + ((c - j) % m + m) % m] = Y[c];
                                }
                                for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                                    int y = ord[ii];
                                    if (kon_m[y] >> p & 1) for (int c = 0; c < m; c++) if (Z[l][(size_t)y * m + c] >= 0)
                                        bF = max(bF, (int)Z[l][(size_t)y * m + c] + 1);
                                    bool any_z = false; for (int c = 0; c < m; c++) if (Z[l][(size_t)y * m + c] >= 0) { any_z = true; break; }
                                    if (!any_z) continue;
                                    for (int o = 0; o < 8; o++) {
                                        int w = go[y][o]; if (w < 0) continue;
                                        int q = cost(o); if (!q && comp[w] == k) continue;
                                        int l2 = l + q; if (l2 > lmax) continue;
                                        int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_scc(p2, comp[w])) continue;
                                        for (int c = 0; c < m; c++) {
                                            int16_t val = Z[l][(size_t)y * m + c]; if (val < 0) continue;
                                            int16_t& dst = Z[l2][(size_t)w * m + (c + m - 1) % m];
                                            dst = max<int16_t>(dst, val + ((o >> 2) && c == 0 ? 1 : 0));
                                        }
                                    }
                                }
                            }
                            vector<int16_t>().swap(Z[l]);
                        }
                    }
                }
                R.oF1 = bF; R.oD1 = -1; R.oS1 = -1;
            } else {
                int b_out[3] = {0, 0, 0};
                vector<vector<array<int16_t, 3>>> Z(lm + 1);
                for (int s0 = 0; s0 <= min(5, sm); s0++) {
                    int lmax = min(lm, sm - s0);
                    for (int l = 0; l <= lmax; l++) Z[l].assign((size_t)n * m, {-1,-1,-1});
                    for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                        int p = pair_to_bit[l * 6 + s0];
                        if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_scc(p, comp[t[0]])) {
                            for (int c = 0; c < m; c++) {
                                int per = 0; for (int x = 0; x <= b_; x++) if (((x - (b_ + 1)) % m + m) % m == c) per++;
                                int16_t vF = (int16_t)min(per, t[3]), vDS = (int16_t)min(per, t[3] + lm);
                                auto& dst = Z[l][(size_t)t[0] * m + c];
                                dst[0] = max(dst[0], vF); dst[1] = max(dst[1], vDS); dst[2] = max(dst[2], vDS);
                            }
                        }
                    }
                    for (int l = 0; l <= lmax; l++) {
                        int p = pair_to_bit[l * 6 + s0];
                        for (int k = nc - 1; k >= 0; k--) {
                            if (!ok_scc(p, k)) continue;
                            if (ci[k].kind >= 1) {
                                int L = ci[k].len, g = __gcd(L, m);
                                vector<array<int16_t, 3>> X(m, {-1,-1,-1}), Y(m, {-1,-1,-1});
                                for (int j = 0; j < L; j++) {
                                    int y = ci[k].st[j];
                                    for (int c = 0; c < m; c++) {
                                        auto val = Z[l][(size_t)y * m + c]; if (val[0] < 0) continue;
                                        int c0 = ((c - (L - j)) % m + m) % m;
                                        for (int z = 0; z < 3; z++) X[c0][z] = max(X[c0][z], val[z]);
                                    }
                                }
                                for (int c = 0; c < m; c++) if (X[c][0] >= 0)
                                    for (int t = 0; t < m / g; t++)
                                        for (int z = 0; z < 3; z++) Y[(c + t * g) % m][z] = max(Y[(c + t * g) % m][z], X[c][z]);
                                if (ci[k].kind == 2 && has_any_solid && (gL[p][k] < 26 || gR[p][k] < 26)) {
                                    int lim = 20 + 4 * min(gL[p][k] < 26 ? (int)gL[p][k] : 99, gR[p][k] < 26 ? (int)gR[p][k] : 99);
                                    int16_t addF = (int16_t)((lim + m - 1) / m);
                                    int16_t addDS = (m % 2 == 1) ? (int16_t)((lim + 2 * m - 1) / (2 * m)) : addF;
                                    for (int c = 0; c < m; c++) if (Y[c][0] >= 0) { Y[c][0] += addF; Y[c][1] += addDS; Y[c][2] += addDS; }
                                }
                                for (int j = 0; j < L; j++) for (int c = 0; c < m; c++) Z[l][(size_t)ci[k].st[j] * m + ((c - j) % m + m) % m] = Y[c];
                            }
                            for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                                int y = ord[ii];
                                if (kon_m[y] >> p & 1) for (int c = 0; c < m; c++) if (Z[l][(size_t)y * m + c][0] >= 0)
                                    for (int z = 0; z < 3; z++) b_out[z] = max(b_out[z], (int)Z[l][(size_t)y * m + c][z] + 1);
                                bool any_z = false; for (int c = 0; c < m; c++) if (Z[l][(size_t)y * m + c][0] >= 0) { any_z = true; break; }
                                if (!any_z) continue;
                                for (int o = 0; o < 8; o++) {
                                    int w = go[y][o]; if (w < 0) continue;
                                    int q = cost(o); if (!q && comp[w] == k) continue;
                                    int l2 = l + q; if (l2 > lmax) continue;
                                    int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_scc(p2, comp[w])) continue;
                                    for (int c = 0; c < m; c++) {
                                        auto val = Z[l][(size_t)y * m + c]; if (val[0] < 0) continue;
                                        auto& dst = Z[l2][(size_t)w * m + (c + m - 1) % m];
                                        dst[0] = max<int16_t>(dst[0], val[0] + ((o >> 2) && c == 0 ? 1 : 0));
                                        dst[1] = max<int16_t>(dst[1], val[1] + ((o & 1) && c == 0 ? 1 : 0));
                                        dst[2] = max<int16_t>(dst[2], val[2] + (((o >> 1) & 1) && c == 0 ? 1 : 0));
                                    }
                                }
                            }
                        }
                        vector<array<int16_t, 3>>().swap(Z[l]);
                    }
                }
                R.oF1 = b_out[0]; R.oD1 = b_out[1]; R.oS1 = b_out[2];
            }
            return R;
        };

        // Exact max total outside free columns O_tot(F_allow, sol_flag) for alpha-coupling!
        map<pair<int, int>, int> otot_cache;
        auto get_otot = [&](int F_allow, int sol_flag) -> int {
            auto it = otot_cache.find({F_allow, sol_flag});
            if (it != otot_cache.end()) return it->second;
            auto ok_s = [&](int p, int k) -> bool {
                if (ci[k].kind >= 3 && !(F_allow >> (ci[k].kind - 3) & 1)) return false;
                if (sol_flag == 0 && is_mid_sol(p, k)) return false;
                return true;
            };
            int btot = 0;
            vector<vector<int>> Dt(lm + 1);
            for (int s0 = 0; s0 <= min(5, sm); s0++) {
                int lmax = min(lm, sm - s0);
                for (int l = 0; l <= lmax; l++) Dt[l].assign(nc, -1);
                for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                    int p = pair_to_bit[l * 6 + s0];
                    if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_s(p, comp[t[0]]))
                        Dt[l][comp[t[0]]] = max(Dt[l][comp[t[0]]], t[3]);
                }
                for (int l = 0; l <= lmax; l++) {
                    int p = pair_to_bit[l * 6 + s0];
                    for (int k = nc - 1; k >= 0; k--) {
                        if (Dt[l][k] < 0 || !ok_s(p, k)) continue;
                        if (ci[k].kind == 2 && has_any_solid && !is_mid_sol(p, k)) {
                            int lim = 20 + 4 * min(gL[p][k] < 26 ? (int)gL[p][k] : 99, gR[p][k] < 26 ? (int)gR[p][k] : 99);
                            Dt[l][k] += lim;
                        }
                        for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                            int y = ord[ii];
                            if (kon_m[y] >> p & 1) btot = max(btot, Dt[l][k] + 1);
                            for (int o = 0; o < 8; o++) {
                                int w = go[y][o]; if (w < 0) continue;
                                int q = cost(o); if (!q && comp[w] == k) continue;
                                int l2 = l + q; if (l2 > lmax) continue;
                                int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_s(p2, comp[w])) continue;
                                Dt[l2][comp[w]] = max(Dt[l2][comp[w]], Dt[l][k] + (o >> 2));
                            }
                        }
                    }
                }
            }
            return otot_cache[{F_allow, sol_flag}] = btot;
        };

        auto eval_bucket = [&](int F_allow, int sol_flag, int ep_flag, bool exact_aux, double& out_val, string& detail) -> bool {
            int aux_F = exact_aux ? F_allow : 7;
            auto ok_scc = [&](int p, int k) -> bool {
                if (ci[k].kind >= 3 && !(F_allow >> (ci[k].kind - 3) & 1)) return false;
                if (sol_flag == 0 && is_mid_sol(p, k)) return false;
                return true;
            };
            auto calc_par_bounds = [&](double& out_par, double& dev_par_sum) {
                double best_op = 0, best_dv = 0;
                vector<vector<array<double, 2>>> Dp(lm + 1), Dv(lm + 1);
                for (int s0 = 0; s0 <= min(5, sm); s0++) {
                    int lmax = min(lm, sm - s0);
                    for (int l = 0; l <= lmax; l++) { Dp[l].assign(n, {-1,-1}); Dv[l].assign(n, {-1,-1}); }
                    for (auto& t : na) for (int l = 0; l <= lmax; l++) {
                        int p = pair_to_bit[l * 6 + s0];
                        if ((t[1] >> p & 1) && (dop_m[t[0]] >> p & 1) && ok_scc(p, comp[t[0]])) {
                            double iv = min(b_ + 1, t[3] + lm); Dp[l][t[0]] = {iv, iv}; Dv[l][t[0]] = {0, 0};
                        }
                    }
                    for (int l = 0; l <= lmax; l++) {
                        int p = pair_to_bit[l * 6 + s0];
                        for (int k = nc - 1; k >= 0; k--) {
                            if (!ok_scc(p, k)) continue;
                            if (ci[k].kind >= 1) {
                                int L = ci[k].len; double X[2] = {-1,-1}, V[2] = {-1,-1};
                                for (int j = 0; j < L; j++) for (int q = 0; q < 2; q++) {
                                    int q0 = (q + L - j) & 1;
                                    X[q0] = max(X[q0], Dp[l][ci[k].st[j]][q]);
                                    V[q0] = max(V[q0], Dv[l][ci[k].st[j]][q]);
                                }
                                if (L & 1) { X[0] = X[1] = max(X[0], X[1]); V[0] = V[1] = max(V[0], V[1]); }
                                if (ci[k].kind == 2) {
                                    for (int q0 = 0; q0 < 2; q0++) if (X[q0] >= 0) {
                                        int dp = (ci[k].sol_d_par == 1) ? q0 : (1 - q0);
                                        if (dp == 1) {
                                            if (is_mid_sol(p, k)) { X[q0] = -1; V[q0] = -1; }
                                            else if (has_any_solid) {
                                                int lim = 20 + 4 * min(gL[p][k] < 26 ? (int)gL[p][k] : 99, gR[p][k] < 26 ? (int)gR[p][k] : 99);
                                                X[q0] += lim;
                                            }
                                        }
                                    }
                                } else if (ci[k].kind >= 3) {
                                    int mi = ci[k].kind - 3;
                                    if (mi == even_idx) {
                                        for (int q0 = 0; q0 < 2; q0++) if (X[q0] >= 0) {
                                            bool bad = false;
                                            for (int j = 0; j < L; j++) {
                                                int pj = (q0 + j) & 1;
                                                if (((ci[k].o[j] & 1) && pj == 1) || (((ci[k].o[j] >> 1) & 1) && pj == 0)) bad = true;
                                            }
                                            if (bad && ep_flag <= 1) { X[q0] = -1; V[q0] = -1; }
                                        }
                                    } else for (int q0 = 0; q0 < 2; q0++) if (V[q0] >= 0) V[q0] += ci[k].dev_par;
                                }
                                for (int j = 0; j < L; j++) for (int q0 = 0; q0 < 2; q0++) {
                                    Dp[l][ci[k].st[j]][(q0 + j) & 1] = X[q0]; Dv[l][ci[k].st[j]][(q0 + j) & 1] = V[q0];
                                }
                            }
                            for (int ii = beg[k]; ii < beg[k + 1]; ii++) {
                                int y = ord[ii];
                                if (kon_m[y] >> p & 1) for (int q = 0; q < 2; q++) if (Dp[l][y][q] >= 0) {
                                    best_op = max(best_op, Dp[l][y][q] + 1.0); best_dv = max(best_dv, Dv[l][y][q]);
                                }
                                if (Dp[l][y][0] < 0 && Dp[l][y][1] < 0) continue;
                                for (int o = 0; o < 8; o++) {
                                    int w = go[y][o]; if (w < 0) continue;
                                    int q = cost(o); if (!q && comp[w] == k) continue;
                                    int l2 = l + q; if (l2 > lmax) continue;
                                    int p2 = pair_to_bit[l2 * 6 + s0]; if (!(dop_m[w] >> p2 & 1) || !ok_scc(p2, comp[w])) continue;
                                    for (int pq = 0; pq < 2; pq++) if (Dp[l][y][pq] >= 0) {
                                        double hit = ((o & 1) && pq == 1) + (((o >> 1) & 1) && pq == 0);
                                        Dp[l2][w][1 - pq] = max(Dp[l2][w][1 - pq], Dp[l][y][pq] + hit);
                                        Dv[l2][w][1 - pq] = max(Dv[l2][w][1 - pq], Dv[l][y][pq]);
                                    }
                                }
                            }
                        }
                    }
                }
                out_par = best_op + lm; dev_par_sum = best_dv;
            };

            double Cm[3] = {0, 0, 0}; bool m_bounded[3] = {true, true, true};
            double out_par = 0, dev_par_sum = 0; bool par_done = false;
            auto get_par = [&]() { if (!par_done) { calc_par_bounds(out_par, dev_par_sum); par_done = true; } };

            for (int mi = 0; mi < 3; mi++) if (F_allow >> mi & 1) {
                if (sol_flag == 1 && mi == even_idx) continue;
                int m = mods[mi]; uint32_t mm = (1u << m) - 1u;
                if (all_fin_ac[sol_flag][mi][F_allow].empty()) {
                    fprintf(stderr, "ERROR: empty class set (fin_ac) for F=%d sol=%d ep=%d m=%d!\n", F_allow, sol_flag, ep_flag, m);
                    exit(1);
                }
                bool only_F = mod_only_F[sol_flag][mi];
                bool need_ds = false;
                if (!only_F) {
                    for (uint64_t pk : all_fin_ac[sol_flag][mi][F_allow]) {
                        uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                        if ((mm & ~(UD | US)) == 0) need_ds = true;
                    }
                    if (exact_aux && m <= 12) need_ds = true;
                }
                const AuxRes& R = get_aux(aux_F, sol_flag, mi, need_ds);
                double worst_c = 0.0;
                for (uint64_t pk : all_fin_ac[sol_flag][mi][F_allow]) {
                    if (pk == 0) {
                        fprintf(stderr, "ERROR: zero class mask in fin_ac for F=%d sol=%d ep=%d m=%d!\n", F_allow, sol_flag, ep_flag, m);
                        exit(1);
                    }
                    double best_this = 1e18;
                    if (only_F) {
                        uint32_t UF = (uint32_t)(pk & mm), VF = mm & ~UF;
                        int vF = __builtin_popcount(VF), uF = m - vF;
                        if (vF >= 1) {
                            double Dm = min(vF * R.d1, R.dt + uF * R.d1) + ((double)vF / m) * R.dt;
                            double Om = vF * R.oF1;
                            best_this = min(best_this, ((double)m / vF) * (uF * (2.0 + 2.0 / m) + Dm + Om));
                        }
                    } else {
                        uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                        uint32_t VD = mm & ~UD, VS = mm & ~US, VF = VD & VS;
                        int vF = __builtin_popcount(VF), uF = m - vF;
                        int vD = __builtin_popcount(VD), vS = __builtin_popcount(VS), vtot = vD + vS;
                        if (vF >= 1) {
                            double Dm = min(vF * R.d1, R.dt + uF * R.d1) + ((double)vF / m) * R.dt;
                            double Om = vF * R.oF1;
                            best_this = min(best_this, ((double)m / vF) * (uF * (2.0 + 2.0 / m) + Dm + Om));
                        }
                        if (need_ds && vtot >= 1 && (vD == vS || all_D_eq_S)) {
                            double E = best_oshibka(m, VD, VS);
                            double DevD = min(vD * R.dD1, R.dDt + (m - vD) * R.dD1);
                            double DevS = min(vS * R.dS1, R.dSt + (m - vS) * R.dS1);
                            double Dev = DevD + DevS + ((double)vtot / (2.0 * m)) * R.dt;
                            double Out = vD * R.oD1 + vS * R.oS1 + lm;
                            if (mi == even_idx && sol_flag == 0 && ep_flag <= 1) {
                                uint32_t odd_m = 0, ev_m = 0;
                                for (int r = 0; r < m; r++) (r & 1 ? odd_m : ev_m) |= 1u << r;
                                if ((VD == odd_m && VS == ev_m) || (VD == ev_m && VS == odd_m)) {
                                    get_par(); best_this = min(best_this, 38.0 + 2.0 * (dev_par_sum + out_par));
                                }
                            }
                            best_this = min(best_this, 4.0 + (2.0 * m / vtot) * (E + Dev + Out));
                        }
                    }
                    worst_c = max(worst_c, best_this);
                }
                if (worst_c > 1e17) { m_bounded[mi] = false; Cm[mi] = 1e9; }
                else Cm[mi] = worst_c;
            }

            if (sol_flag == 0) {
                if (F_allow == 0) {
                    out_val = (double)get_otot(0, 0);
                    char buf[128]; snprintf(buf, sizeof(buf), "F=000 sol=0: |A| <= %.1f vs %d", out_val, 2 * K0);
                    detail = buf; return out_val < 2.0 * K0;
                }
                if (!m_bounded[0] || !m_bounded[1] || !m_bounded[2]) { out_val = 1e9; detail = "UNBOUNDED"; return false; }
                // Exact alpha-coupled bound over alpha = |A_out| in [0, O_tot]:
                // |A| = alpha + sum_{m in F} |A_m| <= alpha + sum_{m in F} max_{pk} H_m(pk, alpha).
                int O_tot = get_otot(aux_F, 0);
                vector<double> Hm[3];
                for (int mi = 0; mi < 3; mi++) if (F_allow >> mi & 1) {
                    Hm[mi].assign(O_tot + 1, 0.0);
                    int m = mods[mi]; uint32_t mm = (1u << m) - 1u;
                    if (all_fin_ac[0][mi][F_allow].empty()) {
                        fprintf(stderr, "ERROR: empty class set (fin_ac) for sol=0 coupled F=%d ep=%d m=%d!\n", F_allow, ep_flag, m);
                        exit(1);
                    }
                    bool only_F = mod_only_F[0][mi];
                    bool need_ds = false;
                    if (!only_F) {
                        for (uint64_t pk : all_fin_ac[0][mi][F_allow]) {
                            uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                            if ((mm & ~(UD | US)) == 0) need_ds = true;
                        }
                        if (exact_aux && m <= 12) need_ds = true;
                    }
                    const AuxRes& R = get_aux(aux_F, 0, mi, need_ds);
                    for (uint64_t pk : all_fin_ac[0][mi][F_allow]) {
                        // Precompute per-pk constants for Option 1 (VF), Option 2 (VD,VS), Option 3 (parity)
                        bool has1 = false, has2 = false, has3 = false;
                        double B1 = 0, slope1 = 0, cap1 = 0;
                        double B2 = 0, slope2 = 0, cap2 = 0;
                        double C3 = 1e18;
                        if (only_F) {
                            uint32_t UF = (uint32_t)(pk & mm), VF = mm & ~UF;
                            int vF = __builtin_popcount(VF), uF = m - vF;
                            if (vF >= 1) {
                                has1 = true;
                                double Dm = min(vF * R.d1, R.dt + uF * R.d1) + ((double)vF / m) * R.dt;
                                slope1 = (double)m / vF;
                                B1 = slope1 * (uF * (2.0 + 2.0 / m) + Dm);
                                cap1 = m * R.oF1;
                            }
                        } else {
                            uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                            uint32_t VD = mm & ~UD, VS = mm & ~US, VF = VD & VS;
                            int vF = __builtin_popcount(VF), uF = m - vF;
                            int vD = __builtin_popcount(VD), vS = __builtin_popcount(VS), vtot = vD + vS;
                            if (vF >= 1) {
                                has1 = true;
                                double Dm = min(vF * R.d1, R.dt + uF * R.d1) + ((double)vF / m) * R.dt;
                                slope1 = (double)m / vF;
                                B1 = slope1 * (uF * (2.0 + 2.0 / m) + Dm);
                                cap1 = m * R.oF1;
                            }
                            if (need_ds && vtot >= 1 && (vD == vS || all_D_eq_S)) {
                                has2 = true;
                                double E = best_oshibka(m, VD, VS);
                                double DevD = min(vD * R.dD1, R.dDt + (m - vD) * R.dD1);
                                double DevS = min(vS * R.dS1, R.dSt + (m - vS) * R.dS1);
                                double Dev = DevD + DevS + ((double)vtot / (2.0 * m)) * R.dt;
                                slope2 = 2.0 * m / vtot;
                                B2 = 4.0 + slope2 * (E + Dev);
                                cap2 = slope2 * (vD * R.oD1 + vS * R.oS1 + lm);
                                if (mi == even_idx && ep_flag <= 1) {
                                    uint32_t odd_m = 0, ev_m = 0;
                                    for (int r = 0; r < m; r++) (r & 1 ? odd_m : ev_m) |= 1u << r;
                                    if ((VD == odd_m && VS == ev_m) || (VD == ev_m && VS == odd_m)) {
                                        get_par(); has3 = true; C3 = 38.0 + 2.0 * (dev_par_sum + out_par);
                                    }
                                }
                            }
                        }
                        for (int al = 0; al <= O_tot; al++) {
                            double v = 1e18;
                            if (has1) v = min(v, B1 + min(slope1 * al, cap1) - al);
                            if (has2) v = min(v, B2 + min(slope2 * (al + lm), cap2) - al);
                            if (has3) v = min(v, C3 - al);
                            if (v > Hm[mi][al]) Hm[mi][al] = v;
                        }
                    }
                }
                double tot_uncoupled = 0; for (int mi = 0; mi < 3; mi++) if (F_allow >> mi & 1) tot_uncoupled += Cm[mi];
                double tot_coupled = 0; int best_al = 0; double best_H[3] = {0, 0, 0};
                for (int al = 0; al <= O_tot; al++) {
                    double cur = al;
                    for (int mi = 0; mi < 3; mi++) if (F_allow >> mi & 1) cur += Hm[mi][al];
                    if (cur > tot_coupled) {
                        tot_coupled = cur; best_al = al;
                        for (int mi = 0; mi < 3; mi++) best_H[mi] = (F_allow >> mi & 1) ? Hm[mi][al] : 0.0;
                    }
                }
                double tot = min(tot_uncoupled, tot_coupled);
                out_val = tot;
                char buf[256];
                if (tot_coupled <= tot_uncoupled)
                    snprintf(buf, sizeof(buf), "F=%d%d%d sol=0 ep=%d: |A| <= %.1f (al=%d/%d, H=%.0f,%.0f,%.0f) vs %d",
                             F_allow&1, (F_allow>>1)&1, (F_allow>>2)&1, ep_flag, tot, best_al, O_tot, best_H[0], best_H[1], best_H[2], 2 * K0);
                else
                    snprintf(buf, sizeof(buf), "F=%d%d%d sol=0 ep=%d: |A| <= %.1f (C=%.0f,%.0f,%.0f) vs %d",
                             F_allow&1, (F_allow>>1)&1, (F_allow>>2)&1, ep_flag, tot, Cm[0], Cm[1], Cm[2], 2 * K0);
                detail = buf; return tot < 2.0 * K0;
            } else {
                // Exact alpha-coupled bound for sol_flag == 1 too!
                // For every odd m in F_allow, |A_m| <= Hm[m][al] (middle solid cycle has period 2, uniform mod odd m!).
                int O_tot = get_otot(aux_F, 1);
                vector<double> sum_odd_H(O_tot + 1, 0.0);
                double sum_odd_C = 0;
                for (int mi = 0; mi < 3; mi++) if ((F_allow >> mi & 1) && mi != even_idx) {
                    if (!m_bounded[mi]) { out_val = 1e9; detail = "sol=1 odd unbounded"; return false; }
                    sum_odd_C += Cm[mi];
                    vector<double> Hm_i(O_tot + 1, 0.0);
                    int m = mods[mi]; uint32_t mm = (1u << m) - 1u;
                    if (all_fin_ac[1][mi][F_allow].empty()) {
                        fprintf(stderr, "ERROR: empty class set (fin_ac) for sol=1 coupled F=%d ep=%d m=%d!\n", F_allow, ep_flag, m);
                        exit(1);
                    }
                    bool only_F = mod_only_F[1][mi];
                    bool need_ds = false;
                    if (!only_F) {
                        for (uint64_t pk : all_fin_ac[1][mi][F_allow]) {
                            uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                            if ((mm & ~(UD | US)) == 0) need_ds = true;
                        }
                        if (exact_aux && m <= 12) need_ds = true;
                    }
                    const AuxRes& R = get_aux(aux_F, 1, mi, need_ds);
                    for (uint64_t pk : all_fin_ac[1][mi][F_allow]) {
                        bool has1 = false, has2 = false;
                        double B1 = 0, slope1 = 0, cap1 = 0, B2 = 0, slope2 = 0, cap2 = 0;
                        if (only_F) {
                            uint32_t UF = (uint32_t)(pk & mm), VF = mm & ~UF;
                            int vF = __builtin_popcount(VF), uF = m - vF;
                            if (vF >= 1) {
                                has1 = true;
                                double Dm = min(vF * R.d1, R.dt + uF * R.d1) + ((double)vF / m) * R.dt;
                                slope1 = (double)m / vF; B1 = slope1 * (uF * (2.0 + 2.0 / m) + Dm); cap1 = m * R.oF1;
                            }
                        } else {
                            uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                            uint32_t VD = mm & ~UD, VS = mm & ~US, VF = VD & VS;
                            int vF = __builtin_popcount(VF), uF = m - vF;
                            int vD = __builtin_popcount(VD), vS = __builtin_popcount(VS), vtot = vD + vS;
                            if (vF >= 1) {
                                has1 = true;
                                double Dm = min(vF * R.d1, R.dt + uF * R.d1) + ((double)vF / m) * R.dt;
                                slope1 = (double)m / vF; B1 = slope1 * (uF * (2.0 + 2.0 / m) + Dm); cap1 = m * R.oF1;
                            }
                            if (need_ds && vtot >= 1 && (vD == vS || all_D_eq_S)) {
                                has2 = true;
                                double E = best_oshibka(m, VD, VS);
                                double DevD = min(vD * R.dD1, R.dDt + (m - vD) * R.dD1);
                                double DevS = min(vS * R.dS1, R.dSt + (m - vS) * R.dS1);
                                double Dev = DevD + DevS + ((double)vtot / (2.0 * m)) * R.dt;
                                slope2 = 2.0 * m / vtot; B2 = 4.0 + slope2 * (E + Dev);
                                cap2 = slope2 * (vD * R.oD1 + vS * R.oS1 + lm);
                            }
                        }
                        for (int al = 0; al <= O_tot; al++) {
                            double v = 1e18;
                            if (has1) v = min(v, B1 + min(slope1 * al, cap1) - al);
                            if (has2) v = min(v, B2 + min(slope2 * (al + lm), cap2) - al);
                            if (v > Hm_i[al]) Hm_i[al] = v;
                        }
                    }
                    for (int al = 0; al <= O_tot; al++) sum_odd_H[al] += Hm_i[al];
                }
                if (!(F_allow >> even_idx & 1)) {
                    get_par();
                    double ub_unc = 0.5 * sum_odd_C + dev_par_sum + out_par;
                    double ub_cpl = 0.0;
                    for (int al = 0; al <= O_tot; al++)
                        ub_cpl = max(ub_cpl, 0.5 * sum_odd_H[al] + dev_par_sum + min(out_par, (double)(al + lm)));
                    double ub = min(ub_unc, ub_cpl), lb = (double)(K0 - 17);
                    out_val = ub / lb;
                    char buf[256]; snprintf(buf, sizeof(buf), "F=%d%d%d sol=1 ep=%d: D_odd+S_even <= %.1f vs %.1f",
                                            F_allow&1, (F_allow>>1)&1, (F_allow>>2)&1, ep_flag, ub, lb);
                    detail = buf; return ub < lb;
                } else {
                    const AuxRes& R = get_aux(aux_F, sol_flag, even_idx, true);
                    int m = m_even; uint32_t mm = (1u << m) - 1u, odd_m = 0, ev_m = 0;
                    if (all_fin_ac[1][even_idx][F_allow].empty()) {
                        fprintf(stderr, "ERROR: empty class set (fin_ac) for sol=1 even m=%d (F=%d ep=%d)!\n", m, F_allow, ep_flag);
                        exit(1);
                    }
                    for (int r = 0; r < m; r++) (r & 1 ? odd_m : ev_m) |= 1u << r;
                    double worst_rat = 0.0; string wdet; bool ok_all = true;
                    for (uint64_t pk : all_fin_ac[1][even_idx][F_allow]) {
                        if (pk == 0) {
                            fprintf(stderr, "ERROR: zero class mask in fin_ac for sol=1 even m=%d (F=%d ep=%d)!\n", m, F_allow, ep_flag);
                            exit(1);
                        }
                        uint32_t UD = (uint32_t)(pk & mm), US = (uint32_t)((pk >> m) & mm);
                        uint32_t VDp = (mm & ~UD) & odd_m, VSp = (mm & ~US) & ev_m;
                        int vD = __builtin_popcount(VDp), vS = __builtin_popcount(VSp), vtot = vD + vS;
                        if (vtot == 0 || (vD != vS && !all_D_eq_S)) { ok_all = false; worst_rat = 1e9; wdet = "sol=1 even covered!"; break; }
                        double E = best_oshibka(m, VDp, VSp), lb = (double)vtot * K0 / m - E;
                        double DevD = min(vD * R.dD1, R.dDt + (m - vD) * R.dD1);
                        double DevS = min(vS * R.dS1, R.dSt + (m - vS) * R.dS1);
                        double Dev = DevD + DevS + ((double)vtot / (2.0 * m)) * R.dt;
                        double Out = vD * R.oD1 + vS * R.oS1 + lm;
                        double ub_unc = ((double)vtot / (2.0 * m)) * sum_odd_C + Dev + Out;
                        if (VDp == odd_m && VSp == ev_m) { get_par(); ub_unc = min(ub_unc, 0.5 * sum_odd_C + dev_par_sum + out_par); }
                        double ub_cpl = 0.0;
                        for (int al = 0; al <= O_tot; al++) {
                            double cur = ((double)vtot / (2.0 * m)) * sum_odd_H[al] + Dev + min(Out, (double)(al + lm));
                            if (VDp == odd_m && VSp == ev_m)
                                cur = min(cur, 0.5 * sum_odd_H[al] + dev_par_sum + min(out_par, (double)(al + lm)));
                            if (cur > ub_cpl) ub_cpl = cur;
                        }
                        double ub = min(ub_unc, ub_cpl);
                        double rat = (lb > 0) ? ub / lb : 1e9;
                        if (rat > worst_rat) {
                            worst_rat = rat;
                            char buf[256]; snprintf(buf, sizeof(buf), "F=%d%d%d sol=1 ep=%d (vD'=%d,vS'=%d,E=%.1f): %.1f vs %.1f",
                                                    F_allow&1, (F_allow>>1)&1, (F_allow>>2)&1, ep_flag, vD, vS, E, ub, lb);
                            wdet = buf;
                        }
                        if (!(ub < lb)) ok_all = false;
                    }
                    out_val = worst_rat; detail = wdet; return ok_all;
                }
            }
        };

        if (uniq_buckets.empty()) {
            fprintf(stderr, "ERROR: {0,%d,%d} (%d,%d): empty bucket list (uniq_buckets is empty)!\n", a_, b_, lm, sm);
            return 1;
        }
        bool all_closed = true; double worst_ratio = 0.0; string worst_detail;
        for (auto [F, sol, ep] : uniq_buckets) {
            double val; string det;
            bool ok = eval_bucket(F, sol, ep, false, val, det);
            if (!ok) ok = eval_bucket(F, sol, ep, true, val, det);
            double rat = (sol == 0) ? (val / (2.0 * K0)) : val;
            if (VERBOSE || !ok) printf("    %s -> %s\n", det.c_str(), ok ? "OK" : "FAIL");
            if (rat > worst_ratio) { worst_ratio = rat; worst_detail = det; }
            if (!ok) all_closed = false;
        }
        printf("{0,%d,%d} (%d,%d) [fwd %zu (%.1fs), zhivyh %d, baketov %zu, graf %.1fs, vsego %.1fs]: %s (max ratio %.3f | %s)\n",
               a_, b_, lm, sm, n_fwd, t_fwd, n, uniq_buckets.size(), t_graph, (clock() - t0) / 1e6,
               all_closed ? "ZAKRYTO (vse k >= 587)!" : "ne zakryto",
               worst_ratio, worst_detail.c_str());
        fflush(stdout);
    }
    return 0;
}

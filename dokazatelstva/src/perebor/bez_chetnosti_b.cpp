// Ускоренный верифицированный перебор нарушителей условия чётности на доске Q_{4k+1}.
// Поддерживает n = 4k+1 до 29 на uint64_t и 33..61 на unsigned __int128.
// Каждый новый отсев управляется флагом среды (по умолчанию 1) для раздельной проверки:
//   INT0=0/1  — интерполяция степени 0 (C_{a,b}(|X|-1)=0 при g=0, плюс 1-шаговый запрет повтора)
//   ZSL=0/1   — распространение при нулевом запасе потерь (rem<=1) + симметрия чётного квадрата (Davies)
//   PEEL=0/1  — полная обрезка 1..2 слоёв на каждом узле (по умолч. 0, заменена на быстрый IPEEL)
//   IPEEL=0/1 — выборочные потери на внутренних слоях при малом запасе + ZSL на внутреннем слое
//   QPROP=0/1 — проверка и распространение допустимых клеток для ферзей на всех 4 семействах линий
//   INT12=0/1 — тождества интерполяции степени 1 (интервальная проверка при g=0,1) и степени 2 (при g<=2)
//   PAR2=0/1  — чётностно-точный закон параллелограмма + сумм + распространение границ параллелограмма
//   SYM=0/1   — разбор симметрий D_4 в корне (транспонирование при B=C)
//   SYM2=0/1  — динамический разбор симметрий D_4 (x-flip, y-flip, 6-путное D_4) на внутренних кольцах EX
//   ORD=0/1   — выбор ветвления от наиболее тесного прямоугольника и MRV
//   SPAN2=0/1 — неквадратная рамка: если ширина рамки свободных линий больше высоты, диагональ не задевает обе боковые стороны сразу (главный отсев, SPAN=1: он же без усилений)
//   ORD2=0/1  — порядок ветвления по остатку запаса; HYBRID=0/1 — строки и столбцы в 64 битах при n>=33; FAST_PROP=0/1 — дешёвые отсевы раньше дорогих (на ответ не влияют)
//   ORD3=1/2/0 — прямоугольники чётностей решаются по одному: самый тесный, потом с общими диагоналями (1) или с общей осью (2), потом остальные; 0 прежний порядок
//   MOD4, QPROP2, INT_EXT, PEEL_EX (по умолч. 0) — верные, но выигрыша не дали
// Доказательства всех отсевов: otsevy.md в корне репозитория.
// Доп. режимы:
//   VERIFY_UZORY=файл — прогнать prop() с текущими флагами по узорам (удостовериться: 0 ложных отсевов)
//   VERIFY_PL=файл    — прогнать prop() по всем расстановкам из файла (0 ложных отсевов)
//   NP=1              — без закона параллелограмма, печатать наборы линий (разбор: src/stroenie/stroenie.py)
//   SIMM=1/2/3        — только симметричные наборы линий: все симметрии, два отражения, поворот на 180 (0: выключено)
//   LOG=файл          — журнал по частям; START/END — диапазон частей; SEC — лимит секунд
// Запуск: bez_chetnosti_b n режим потоков [глубина]   режим 0: все расстановки; 1: только нарушители условия чётности (n >= 17)
// Сборка: g++ -O3 -march=native -std=c++17 src/perebor/bez_chetnosti_b.cpp -o bez_chetnosti_b -lpthread

#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std;

using u64 = uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;
using ll = long long;

static inline int env_int(const char* name, int def) {
    const char* v = getenv(name);
    return v ? atoi(v) : def;
}
static inline double env_dbl(const char* name, double def) {
    const char* v = getenv(name);
    return v ? atof(v) : def;
}

static int F_INT0 = 1, F_ZSL = 1, F_PEEL = 0, F_IPEEL = 1, F_QPROP = 1, F_INT12 = 1, F_PAR2 = 1, F_SYM = 1, F_SYM2 = 1, F_ORD = 1;
static int F_EX = 1, F_KR = 1, F_NP = 0, F_NM = 0;
static int F_HYBRID = 1, F_FAST_PROP = 1, F_SPAN = 0, F_SPAN2 = 1, F_MOD4 = 0, F_QPROP2 = 0, F_INT_EXT = 0, F_ORD2 = 1, F_PEEL_EX = 0;
static int F_GEN_BASE = 0;
static int F_SIMM = 0;
static int F_ORD3 = 1;

// Bit helpers for uint64_t and unsigned __int128
static inline u64 rev64(u64 x) {
    x = ((x & 0x5555555555555555ull) << 1) | ((x >> 1) & 0x5555555555555555ull);
    x = ((x & 0x3333333333333333ull) << 2) | ((x >> 2) & 0x3333333333333333ull);
    x = ((x & 0x0F0F0F0F0F0F0F0Full) << 4) | ((x >> 4) & 0x0F0F0F0F0F0F0F0Full);
    x = ((x & 0x00FF00FF00FF00FFull) << 8) | ((x >> 8) & 0x00FF00FF00FF00FFull);
    x = ((x & 0x0000FFFF0000FFFFull) << 16) | ((x >> 16) & 0x0000FFFF0000FFFFull);
    return (x << 32) | (x >> 32);
}

static inline int pc_m(u64 x) { return __builtin_popcountll(x); }
static inline int tz_m(u64 x) { return __builtin_ctzll(x); }
static inline int msb_m(u64 x) { return 63 - __builtin_clzll(x); }
static inline u64 rev_n_m(u64 x, int n) { return rev64(x) >> (64 - n); }

static inline int pc_m(u128 x) {
    return __builtin_popcountll((u64)x) + __builtin_popcountll((u64)(x >> 64));
}
static inline int tz_m(u128 x) {
    u64 lo = (u64)x;
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((u64)(x >> 64));
}
static inline int msb_m(u128 x) {
    u64 hi = (u64)(x >> 64);
    return hi ? 64 + (63 - __builtin_clzll(hi)) : 63 - __builtin_clzll((u64)x);
}
static inline u128 rev_n_m(u128 x, int n) {
    u64 lo = (u64)x, hi = (u64)(x >> 64);
    u128 r = ((u128)rev64(lo) << 64) | (u128)rev64(hi);
    return r >> (128 - n);
}

static inline u64 make_even_mask(u64) { return 0x5555555555555555ull; }
static inline u128 make_even_mask(u128) {
    return ((u128)0x5555555555555555ull << 64) | (u128)0x5555555555555555ull;
}

// Exact precomputed C_{a,b}(k) = [t^k] (1-t)^a (1+t)^b using i128 (exact for a+b <= 120)
static constexpr int MAXC = 72;
static i128 CTAB[MAXC][MAXC][2 * MAXC];
static bool CZERO[MAXC][MAXC][2 * MAXC];
static bool ctab_ready = false;

static void init_ctab(int max_ab) {
    if (ctab_ready) return;
    int lim = min(max_ab, MAXC - 1);
    for (int a = 0; a <= lim; a++)
        for (int b = 0; b <= lim; b++)
            for (int j = 0; j <= a + b; j++) CTAB[a][b][j] = 0;
    CTAB[0][0][0] = 1;
    for (int b = 1; b <= lim; b++) {
        CTAB[0][b][0] = 1;
        for (int j = 1; j <= b; j++) CTAB[0][b][j] = CTAB[0][b - 1][j] + CTAB[0][b - 1][j - 1];
    }
    for (int a = 1; a <= lim; a++) {
        for (int b = 0; b <= lim; b++) {
            CTAB[a][b][0] = CTAB[a - 1][b][0];
            for (int j = 1; j <= a + b; j++) {
                CTAB[a][b][j] = CTAB[a - 1][b][j] - CTAB[a - 1][b][j - 1];
            }
        }
    }
    for (int a = 0; a <= lim; a++)
        for (int b = 0; b <= lim; b++)
            for (int j = 0; j < 2 * MAXC; j++)
                CZERO[a][b][j] = (j > a + b) ? true : (CTAB[a][b][j] == 0);
    ctab_ready = true;
}

static inline i128 get_C(int a, int b, int j) {
    if (a < 0 || b < 0 || j < 0 || j > a + b) return 0;
    return CTAB[a][b][j];
}
static inline bool is_C_zero(int a, int b, int j) {
    if (a < 0 || b < 0 || j < 0 || j > a + b) return true;
    return CZERO[a][b][j];
}

template <typename AMask, typename Mask>
struct Solver {
    int n, k, m, md;
    int NL[4];
    Mask P[2], AL[4], ALP[4][2], M4[4];
    AMask AL0, Pa[2], M4a[4];
    int sq[4][128];
    int crd[4][128]; // centered coordinates: x-2k, y-2k, -(d_bc-4k) [LD y-x], s-4k
    int crd_bc[4][128]; // bez_chetnosti coordinates: x-2k, y-2k, d_bc-4k [x-y], s-4k

    struct St {
        Mask o[4], f[4];
    };
    struct Case {
        int c[4][2], pb[2][2], nn[2][2];
        int ap[2], bq[2]; // min free sizes when 0 col/row repeats
        bool pv[2][2];
        int w;
        bool sym_xy; // B == C
    };

    vector<Case> cs;
    mutex mx;
    atomic<ll> all{0}, viol{0}, nodes{0}, leaves{0};
    atomic<ll> c_nodes[64], c_leaves[64];
    vector<string> found;

    static inline Mask bit(int i) { return (Mask)1 << i; }
    static inline AMask abit(int i) { return (AMask)1 << i; }
    static inline AMask sh_a(const Mask* z, int f, int y, int n_) {
        return f == 2 ? (AMask)(z[2] >> (n_ - 1 - y)) : (AMask)(z[3] >> y);
    }
    static inline Mask sh(const Mask* z, int f, int y, int n_) {
        return f == 2 ? (z[2] >> (n_ - 1 - y)) : (z[3] >> y);
    }

    // Precompute bitmasks for loss() on bounding box [x1, x2] x [y1, y2]
    struct BoxMasks {
        int x1, x2, y1, y2;
        AMask A, B, A_int, B_int, revB, revB_int;
        Mask dm1, dm2, dm3, dm4;
        Mask sm1, sm2, sm3, sm4;
        int L;
    };

    // O(1) branchless bitboard loss() supporting separate D and S masks (for M=1, M=2, M=4)
    inline int fast_loss_box_2(const St& s, AMask A, AMask B, Mask pd_d, Mask pd_s, BoxMasks* out = nullptr) const {
        if (!A || !B) return -1;
        int x1 = tz_m(A), x2 = msb_m(A), y1 = tz_m(B), y2 = msb_m(B);
        if (x1 == x2 || y1 == y2) return -1;
        AMask sf0 = (AMask)s.f[0], sf1 = (AMask)s.f[1];
        if (!((sf0 >> x1) & 1) || !((sf0 >> x2) & 1) ||
            !((sf1 >> y1) & 1) || !((sf1 >> y2) & 1)) return -1;

        AMask A_int = A & ~(abit(x1) | abit(x2));
        AMask B_int = B & ~(abit(y1) | abit(y2));
        AMask revB = rev_n_m(B, n);
        AMask revB_int = rev_n_m(B_int, n);

        Mask D = s.o[2] & pd_d;
        Mask S = s.o[3] & pd_s;

        Mask dm1 = (Mask)revB << x1;
        Mask dm2 = (Mask)revB << x2;
        Mask dm3 = (Mask)A_int << (n - 1 - y1);
        Mask dm4 = (Mask)A_int << (n - 1 - y2);

        Mask sm1 = (Mask)B << x1;
        Mask sm2 = (Mask)B << x2;
        Mask sm3 = (Mask)A_int << y1;
        Mask sm4 = (Mask)A_int << y2;

        int L = 2 * pc_m(D) - (pc_m(D & dm1) + pc_m(D & dm2) + pc_m(D & dm3) + pc_m(D & dm4));
        L += 2 * pc_m(S) - (pc_m(S & sm1) + pc_m(S & sm2) + pc_m(S & sm3) + pc_m(S & sm4));

        // Double-covered cells on the 4 edges of A x B
        L += pc_m(A & (AMask)(D >> (n - 1 - y1)) & (AMask)(S >> y1));
        L += pc_m(A & (AMask)(D >> (n - 1 - y2)) & (AMask)(S >> y2));
        L += pc_m(revB_int & (AMask)(D >> x1) & rev_n_m((AMask)(S >> x1) & AL0, n));
        L += pc_m(revB_int & (AMask)(D >> x2) & rev_n_m((AMask)(S >> x2) & AL0, n));

        if (out) {
            out->x1 = x1; out->x2 = x2; out->y1 = y1; out->y2 = y2;
            out->A = A; out->B = B; out->A_int = A_int; out->B_int = B_int;
            out->revB = revB; out->revB_int = revB_int;
            out->dm1 = dm1; out->dm2 = dm2; out->dm3 = dm3; out->dm4 = dm4;
            out->sm1 = sm1; out->sm2 = sm2; out->sm3 = sm3; out->sm4 = sm4;
            out->L = L;
        }
        return L;
    }

    inline int fast_loss_box(const St& s, AMask A, AMask B, Mask pd, BoxMasks* out = nullptr) const {
        return fast_loss_box_2(s, A, B, pd, pd, out);
    }

    // Inner-layer onion peeling: returns max(outer_L, peeled_L - 2*r_peeled)
    inline int peeled_loss(const St& s, AMask pa, AMask pb, Mask pd, BoxMasks* outer_box) const {
        AMask A = AL0 & pa & ~(AMask)s.o[0];
        AMask B = AL0 & pb & ~(AMask)s.o[1];
        int bestL = fast_loss_box(s, A, B, pd, outer_box);
        if (bestL < 0) return -1;
        if (!F_PEEL) return bestL;

        // Peel 1 side at a time (up to 2 steps inward) if the new extreme is known free!
        int x1 = outer_box->x1, x2 = outer_box->x2, y1 = outer_box->y1, y2 = outer_box->y2;
        AMask A_l = A & ~abit(x1);
        AMask A_r = A & ~abit(x2);
        AMask B_b = B & ~abit(y1);
        AMask B_t = B & ~abit(y2);

        int l1;
        if ((l1 = fast_loss_box(s, A_l, B, pd)) >= 0) bestL = max(bestL, l1 - 2);
        if ((l1 = fast_loss_box(s, A_r, B, pd)) >= 0) bestL = max(bestL, l1 - 2);
        if ((l1 = fast_loss_box(s, A, B_b, pd)) >= 0) bestL = max(bestL, l1 - 2);
        if ((l1 = fast_loss_box(s, A, B_t, pd)) >= 0) bestL = max(bestL, l1 - 2);

        // Simultaneous 1-layer peel on all 4 sides (and opposite pairs)
        AMask A_lr = A_l & ~abit(x2);
        AMask B_bt = B_b & ~abit(y2);
        if (A_lr && (l1 = fast_loss_box(s, A_lr, B, pd)) >= 0) bestL = max(bestL, l1 - 4);
        if (B_bt && (l1 = fast_loss_box(s, A, B_bt, pd)) >= 0) bestL = max(bestL, l1 - 4);
        if (A_lr && B_bt && (l1 = fast_loss_box(s, A_lr, B_bt, pd)) >= 0) {
            bestL = max(bestL, l1 - 8);
            // Layer 2 peel if still >= 2 known-free lines
            AMask A2 = A_lr & ~(abit(tz_m(A_lr)) | abit(msb_m(A_lr)));
            AMask B2 = B_bt & ~(abit(tz_m(B_bt)) | abit(msb_m(B_bt)));
            if (A2 && B2 && (l1 = fast_loss_box(s, A2, B2, pd)) >= 0)
                bestL = max(bestL, l1 - 16);
        }
        return bestL;
    }

    // Zero-slack boundary propagation (rem = max_2g - outer_L <= 1), supporting separate pd_d / pd_s
    inline bool apply_zsl_2(St& s, const BoxMasks& bm, Mask pd_d, Mask pd_s, int rem, bool& ch) const {
        if (rem > 1) return true;
        Mask unD = AL[2] & pd_d & ~s.o[2] & ~s.f[2];
        Mask unS = AL[3] & pd_s & ~s.o[3] & ~s.f[3];

        Mask dm_any = bm.dm1 | bm.dm2 | bm.dm3 | bm.dm4;
        Mask sm_any = bm.sm1 | bm.sm2 | bm.sm3 | bm.sm4;
        Mask dm_two = (bm.dm1 & (bm.dm2 | bm.dm3 | bm.dm4)) |
                      (bm.dm2 & (bm.dm3 | bm.dm4)) | (bm.dm3 & bm.dm4);
        Mask sm_two = (bm.sm1 & (bm.sm2 | bm.sm3 | bm.sm4)) |
                      (bm.sm2 & (bm.sm3 | bm.sm4)) | (bm.sm3 & bm.sm4);

        Mask D = s.o[2] & pd_d;
        Mask S = s.o[3] & pd_s;
        int x1 = bm.x1, x2 = bm.x2, y1 = bm.y1, y2 = bm.y2;

        // Known-free boundary cells on bm.A x bm.B already covered by D or S (each adds +1 double-cover cost)
        AMask Af = (AMask)s.f[0] & bm.A;
        AMask Bf_int = (AMask)s.f[1] & bm.B_int;
        AMask revBf_int = rev_n_m(Bf_int, n);

        Mask bS1 = (Mask)(Af & (AMask)(D >> (n - 1 - y1))) << y1;
        Mask bS2 = (Mask)(Af & (AMask)(D >> (n - 1 - y2))) << y2;
        Mask bS3 = (Mask)rev_n_m(revBf_int & (AMask)(D >> x1), n) << x1;
        Mask bS4 = (Mask)rev_n_m(revBf_int & (AMask)(D >> x2), n) << x2;
        Mask banS_any = bS1 | bS2 | bS3 | bS4;

        Mask bD1 = (Mask)(Af & (AMask)(S >> y1)) << (n - 1 - y1);
        Mask bD2 = (Mask)(Af & (AMask)(S >> y2)) << (n - 1 - y2);
        Mask bD3 = (Mask)(revBf_int & rev_n_m((AMask)(S >> x1) & AL0, n)) << x1;
        Mask bD4 = (Mask)(revBf_int & rev_n_m((AMask)(S >> x2) & AL0, n)) << x2;
        Mask banD_any = bD1 | bD2 | bD3 | bD4;

        if (rem == 1) {
            Mask banD_two = (bD1 & (bD2 | bD3 | bD4)) | (bD2 & (bD3 | bD4)) | (bD3 & bD4);
            Mask banS_two = (bS1 & (bS2 | bS3 | bS4)) | (bS2 & (bS3 | bS4)) | (bS3 & bS4);
            Mask fD = unD & (~dm_any | (~dm_two & banD_any) | banD_two);
            Mask fS = unS & (~sm_any | (~sm_two & banS_any) | banS_two);
            if (fD) { s.f[2] |= fD; ch = true; }
            if (fS) { s.f[3] |= fS; ch = true; }
            return true;
        }

        // rem == 0: ban any unknown diagonal with cost >= 1 (~two | ban_any)
        Mask fD = unD & (~dm_two | banD_any);
        Mask fS = unS & (~sm_two | banS_any);
        if (fD) { s.f[2] |= fD; ch = true; }
        if (fS) { s.f[3] |= fS; ch = true; }

        // Occupied diagonals must keep their boundary hits in A x B => force unknown hit cols/rows FREE
        AMask hitA = bm.A_int & ((AMask)(D >> (n - 1 - y1)) | (AMask)(D >> (n - 1 - y2)) |
                                 (AMask)(S >> y1) | (AMask)(S >> y2));
        AMask new_f0 = hitA & ~(AMask)s.f[0];
        if (new_f0) { s.f[0] |= (Mask)new_f0; ch = true; }

        AMask hit_revB = bm.revB_int & ((AMask)(D >> x1) | (AMask)(D >> x2) |
                         rev_n_m((AMask)(S >> x1) & AL0, n) | rev_n_m((AMask)(S >> x2) & AL0, n));
        AMask new_f1 = rev_n_m(hit_revB, n) & ~(AMask)s.f[1];
        if (new_f1) { s.f[1] |= (Mask)new_f1; ch = true; }
        return true;
    }

    inline bool apply_zsl(St& s, const BoxMasks& bm, AMask /*pa*/, AMask /*pb*/, Mask pd, int rem, bool& ch) const {
        return apply_zsl_2(s, bm, pd, pd, rem, ch);
    }

    // Helper for SPAN on any two columns xa < xb with xb - xa > wy (no shared diagonal on B)
    inline bool apply_span_v(St& s, int xa, int xb, AMask B, AMask B_int, AMask revB, AMask revB_int,
                             Mask pd, int cap, bool& ch) const {
        if (cap < 0) return false;
        Mask D = s.o[2] & pd, S = s.o[3] & pd;
        Mask d_vert = ((Mask)revB << xa) | ((Mask)revB << xb);
        Mask s_vert = ((Mask)B << xa) | ((Mask)B << xb);
        int miss = pc_m(D & ~d_vert) + pc_m(S & ~s_vert);
        int dc = pc_m(revB & (AMask)(D >> xa) & rev_n_m((AMask)(S >> xa) & AL0, n))
               + pc_m(revB & (AMask)(D >> xb) & rev_n_m((AMask)(S >> xb) & AL0, n));
        int rem = cap - (miss + dc);
        if (rem < 0) return false;
        if (rem == 0) {
            Mask unD = AL[2] & pd & ~s.o[2] & ~s.f[2];
            Mask unS = AL[3] & pd & ~s.o[3] & ~s.f[3];
            AMask Bf = (AMask)s.f[1] & B;
            AMask revBf = rev_n_m(Bf, n);
            Mask banS = ((Mask)rev_n_m(revBf & (AMask)(D >> xa), n) << xa)
                      | ((Mask)rev_n_m(revBf & (AMask)(D >> xb), n) << xb);
            Mask banD = ((Mask)(revBf & rev_n_m((AMask)(S >> xa) & AL0, n)) << xa)
                      | ((Mask)(revBf & rev_n_m((AMask)(S >> xb) & AL0, n)) << xb);
            Mask fD = unD & (~d_vert | banD);
            Mask fS = unS & (~s_vert | banS);
            if (fD) { s.f[2] |= fD; ch = true; }
            if (fS) { s.f[3] |= fS; ch = true; }
            AMask hit_revB = revB_int & ((AMask)(D >> xa) | (AMask)(D >> xb) |
                             rev_n_m((AMask)(S >> xa) & AL0, n) | rev_n_m((AMask)(S >> xb) & AL0, n));
            AMask new_f1 = rev_n_m(hit_revB, n) & ~(AMask)s.f[1];
            if (new_f1) { s.f[1] |= (Mask)new_f1; ch = true; }
        }
        return true;
    }

    // Helper for SPAN on any two rows ya < yb with yb - ya > wx (no shared diagonal on A)
    inline bool apply_span_h(St& s, int ya, int yb, AMask A, AMask A_int,
                             Mask pd, int cap, bool& ch) const {
        if (cap < 0) return false;
        Mask D = s.o[2] & pd, S = s.o[3] & pd;
        Mask d_hor = ((Mask)A << (n - 1 - ya)) | ((Mask)A << (n - 1 - yb));
        Mask s_hor = ((Mask)A << ya) | ((Mask)A << yb);
        int miss = pc_m(D & ~d_hor) + pc_m(S & ~s_hor);
        int dc = pc_m(A & (AMask)(D >> (n - 1 - ya)) & (AMask)(S >> ya))
               + pc_m(A & (AMask)(D >> (n - 1 - yb)) & (AMask)(S >> yb));
        int rem = cap - (miss + dc);
        if (rem < 0) return false;
        if (rem == 0) {
            Mask unD = AL[2] & pd & ~s.o[2] & ~s.f[2];
            Mask unS = AL[3] & pd & ~s.o[3] & ~s.f[3];
            AMask Af = (AMask)s.f[0] & A;
            Mask banS = ((Mask)(Af & (AMask)(D >> (n - 1 - ya))) << ya)
                      | ((Mask)(Af & (AMask)(D >> (n - 1 - yb))) << yb);
            Mask banD = ((Mask)(Af & (AMask)(S >> ya)) << (n - 1 - ya))
                      | ((Mask)(Af & (AMask)(S >> yb)) << (n - 1 - yb));
            Mask fD = unD & (~d_hor | banD);
            Mask fS = unS & (~s_hor | banS);
            if (fD) { s.f[2] |= fD; ch = true; }
            if (fS) { s.f[3] |= fS; ch = true; }
            AMask hitA = A_int & ((AMask)(D >> (n - 1 - ya)) | (AMask)(D >> (n - 1 - yb)) |
                         (AMask)(S >> ya) | (AMask)(S >> yb));
            AMask new_f0 = hitA & ~(AMask)s.f[0];
            if (new_f0) { s.f[0] |= (Mask)new_f0; ch = true; }
        }
        return true;
    }

    // Davies strip bound when cap == 0 and wx > wy (or wy > wx)
    inline bool apply_strip_bound(St& s, int f_axis, int p1, int p2, int w_other,
                                  AMask interior, int other_sz, bool& ch) const {
        // Columns/rows strictly in (p1, p2 - w_other) or (p1 + w_other, p2) share identical diagonal label set with p1 or p2!
        int limL = p2 - w_other;
        int limR = p1 + w_other;
        AMask L_strip = (limL > p1) ? (interior & (abit(limL) - 1)) : (AMask)0;
        AMask R_strip = (limR < p2) ? (interior & ~(abit(limR + 1) - 1)) : (AMask)0;
        AMask sf = (AMask)s.f[f_axis], so = (AMask)s.o[f_axis];
        if (other_sz & 1) {
            // Odd other_sz: NO other free line can share label set => all strip lines MUST be occupied!
            AMask both = L_strip | R_strip;
            if (both & sf) return false;
            AMask new_o = both & ~so;
            if (new_o) { s.o[f_axis] |= (Mask)new_o; ch = true; }
        } else {
            // Even other_sz: at most 1 additional free line in each strip!
            AMask lf = L_strip & sf;
            int nlf = pc_m(lf);
            if (nlf >= 2) return false;
            if (nlf == 1) {
                AMask new_o = (L_strip & ~lf) & ~so;
                if (new_o) { s.o[f_axis] |= (Mask)new_o; ch = true; }
            }
            AMask rf = R_strip & sf;
            int nrf = pc_m(rf);
            if (nrf >= 2) return false;
            if (nrf == 1) {
                AMask new_o = (R_strip & ~rf) & ~so;
                if (new_o) { s.o[f_axis] |= (Mask)new_o; ch = true; }
            }
        }
        return true;
    }

    // Nonsquare frame span bound (SPAN=1) + Davies strip / multi-pair / 1-side peeled SPAN (SPAN2=1)
    inline bool apply_span(St& s, const BoxMasks& bm, Mask pd,
                           int a_max, int b_max, int x_min, int y_min, bool& ch) const {
        int wx = bm.x2 - bm.x1, wy = bm.y2 - bm.y1;
        AMask sf0 = (AMask)s.f[0], sf1 = (AMask)s.f[1];
        if (wx > wy) {
            int cap = (a_max + b_max) - 2 * y_min;
            if (!apply_span_v(s, bm.x1, bm.x2, bm.B, bm.B_int, bm.revB, bm.revB_int, pd, cap, ch)) return false;
            if (F_SPAN2) {
                if (cap == 0) {
                    if (!apply_strip_bound(s, 0, bm.x1, bm.x2, wy, bm.A_int, y_min, ch)) return false;
                    if (ch) return true;
                }
                // Extra known-free interior columns in L_strip / R_strip (no +2 penalty!)
                AMask lf = bm.A_int & sf0 & (abit(bm.x2 - wy) - 1);
                if (lf) {
                    int xp = tz_m(lf);
                    if (!apply_span_v(s, xp, bm.x2, bm.B, bm.B_int, bm.revB, bm.revB_int, pd, cap, ch)) return false;
                }
                AMask rf = bm.A_int & sf0 & ~(abit(bm.x1 + wy + 1) - 1);
                if (rf) {
                    int xp = msb_m(rf);
                    if (!apply_span_v(s, bm.x1, xp, bm.B, bm.B_int, bm.revB, bm.revB_int, pd, cap, ch)) return false;
                }
            }
        } else if (wy > wx) {
            int cap = (a_max + b_max) - 2 * x_min;
            if (!apply_span_h(s, bm.y1, bm.y2, bm.A, bm.A_int, pd, cap, ch)) return false;
            if (F_SPAN2) {
                if (cap == 0) {
                    if (!apply_strip_bound(s, 1, bm.y1, bm.y2, wx, bm.B_int, x_min, ch)) return false;
                    if (ch) return true;
                }
                AMask bf = bm.B_int & sf1 & (abit(bm.y2 - wx) - 1);
                if (bf) {
                    int yp = tz_m(bf);
                    if (!apply_span_h(s, yp, bm.y2, bm.A, bm.A_int, pd, cap, ch)) return false;
                }
                AMask tf = bm.B_int & sf1 & ~(abit(bm.y1 + wx + 1) - 1);
                if (tf) {
                    int yp = msb_m(tf);
                    if (!apply_span_h(s, bm.y1, yp, bm.A, bm.A_int, pd, cap, ch)) return false;
                }
            }
        } else if (F_SPAN2) {
            // wx == wy (square outer box!): peeling 1 known-free line from any side makes it strictly non-square!
            int capH1 = (a_max + b_max) - 2 * (x_min - 1);
            if (capH1 <= 2) {
                AMask Al = bm.A & ~abit(bm.x1);
                if (Al) {
                    int x1p = tz_m(Al);
                    if (x1p < bm.x2 && ((sf0 >> x1p) & 1)) {
                        AMask Al_int = Al & ~(abit(x1p) | abit(bm.x2));
                        if (!apply_span_h(s, bm.y1, bm.y2, Al, Al_int, pd, capH1, ch)) return false;
                        if (capH1 == 0) {
                            if (!apply_strip_bound(s, 1, bm.y1, bm.y2, bm.x2 - x1p, bm.B_int, x_min - 1, ch)) return false;
                            if (ch) return true;
                        }
                    }
                }
                AMask Ar = bm.A & ~abit(bm.x2);
                if (Ar) {
                    int x2p = msb_m(Ar);
                    if (bm.x1 < x2p && ((sf0 >> x2p) & 1)) {
                        AMask Ar_int = Ar & ~(abit(bm.x1) | abit(x2p));
                        if (!apply_span_h(s, bm.y1, bm.y2, Ar, Ar_int, pd, capH1, ch)) return false;
                        if (capH1 == 0) {
                            if (!apply_strip_bound(s, 1, bm.y1, bm.y2, x2p - bm.x1, bm.B_int, x_min - 1, ch)) return false;
                            if (ch) return true;
                        }
                    }
                }
            }
            int capV1 = (a_max + b_max) - 2 * (y_min - 1);
            if (capV1 <= 2) {
                AMask Bb = bm.B & ~abit(bm.y1);
                if (Bb) {
                    int y1p = tz_m(Bb);
                    if (y1p < bm.y2 && ((sf1 >> y1p) & 1)) {
                        AMask Bb_int = Bb & ~(abit(y1p) | abit(bm.y2));
                        if (!apply_span_v(s, bm.x1, bm.x2, Bb, Bb_int, rev_n_m(Bb, n), rev_n_m(Bb_int, n), pd, capV1, ch)) return false;
                        if (capV1 == 0) {
                            if (!apply_strip_bound(s, 0, bm.x1, bm.x2, bm.y2 - y1p, bm.A_int, y_min - 1, ch)) return false;
                            if (ch) return true;
                        }
                    }
                }
                AMask Bt = bm.B & ~abit(bm.y2);
                if (Bt) {
                    int y2p = msb_m(Bt);
                    if (bm.y1 < y2p && ((sf1 >> y2p) & 1)) {
                        AMask Bt_int = Bt & ~(abit(bm.y1) | abit(y2p));
                        if (!apply_span_v(s, bm.x1, bm.x2, Bt, Bt_int, rev_n_m(Bt, n), rev_n_m(Bt_int, n), pd, capV1, ch)) return false;
                        if (capV1 == 0) {
                            if (!apply_strip_bound(s, 0, bm.x1, bm.x2, y2p - bm.y1, bm.A_int, y_min - 1, ch)) return false;
                            if (ch) return true;
                        }
                    }
                }
            }
        }
        return true;
    }

    // Mod-4 perimeter & edge-loss bounds + mod-4 ZSL (MOD4=1)
    inline bool apply_mod4(St& s, const Case& c, const int ps[2][2], bool& ch) const {
        AMask sf0 = (AMask)s.f[0], sf1 = (AMask)s.f[1];
        AMask no0 = AL0 & ~(AMask)s.o[0], no1 = AL0 & ~(AMask)s.o[1];
        int fa[4], fb[4], ca[4], cb[4], avd[4], avs[4];
        AMask A4[4], B4[4];
        for (int i = 0; i < 4; i++) {
            fa[i] = pc_m(sf0 & M4a[i]);
            fb[i] = pc_m(sf1 & M4a[i]);
            A4[i] = no0 & M4a[i];
            B4[i] = no1 & M4a[i];
            ca[i] = pc_m(A4[i]);
            cb[i] = pc_m(B4[i]);
            avd[i] = pc_m(AL[2] & M4[i] & ~s.f[2]);
            avs[i] = pc_m(AL[3] & M4[i] & ~s.f[3]);
        }
        for (int p = 0; p < 2; p++) {
            for (int q = 0; q < 2; q++) {
                if (!c.pv[p][q]) continue;
                int gmax = c.pb[p][q] - ps[p][q];
                int I[2] = {p, p + 2}, J[2] = {q, q + 2};
                int L4[2][2] = {{0, 0}, {0, 0}};
                BoxMasks bm4[2][2];
                bool has4[2][2] = {{false, false}, {false, false}};
                for (int a = 0; a < 2; a++) {
                    for (int b = 0; b < 2; b++) {
                        int ii = I[a], jj = J[b];
                        if (fa[ii] == 0 || fb[jj] == 0) continue;
                        int rd = (ii - jj) & 3, rs = (ii + jj) & 3;
                        int r = fast_loss_box_2(s, A4[ii], B4[jj], M4[rd], M4[rs], &bm4[a][b]);
                        if (r >= 0) { L4[a][b] = r; has4[a][b] = true; }
                        if (2 * fa[ii] + 2 * fb[jj] - 4 + L4[a][b] > 2 * (avd[rd] + avs[rs])) return false;
                    }
                }
                int lim2 = 2 * gmax + 4;
                if (fa[I[0]] && fb[J[0]] && fb[J[1]] && 2 * fa[I[0]] - 2 * ca[I[1]] + L4[0][0] + L4[0][1] > lim2) return false;
                if (fa[I[1]] && fb[J[0]] && fb[J[1]] && 2 * fa[I[1]] - 2 * ca[I[0]] + L4[1][0] + L4[1][1] > lim2) return false;
                if (fb[J[0]] && fa[I[0]] && fa[I[1]] && 2 * fb[J[0]] - 2 * cb[J[1]] + L4[0][0] + L4[1][0] > lim2) return false;
                if (fb[J[1]] && fa[I[0]] && fa[I[1]] && 2 * fb[J[1]] - 2 * cb[J[0]] + L4[0][1] + L4[1][1] > lim2) return false;
                if (fa[I[0]] && fa[I[1]] && fb[J[0]] && fb[J[1]]) {
                    int rem4 = 4 * gmax + 8 - (L4[0][0] + L4[1][1] + L4[0][1] + L4[1][0]);
                    if (rem4 < 0) return false;
                    if (F_ZSL && rem4 <= 1) {
                        for (int a = 0; a < 2; a++)
                            for (int b = 0; b < 2; b++)
                                if (has4[a][b]) {
                                    int ii = I[a], jj = J[b];
                                    if (!apply_zsl_2(s, bm4[a][b], M4[(ii - jj) & 3], M4[(ii + jj) & 3], rem4, ch))
                                        return false;
                                }
                    }
                }
            }
        }
        return true;
    }

    // Selective inner-layer peel + ZSL on inner layers (only runs when outer rem <= 4 (or 6 if PEEL_EX) and next extreme is known free!)
    inline bool apply_ipeel(St& s, const BoxMasks& bm, AMask pa, AMask pb, Mask pd, int max_2g, int& best_ls, bool& ch) const {
        int thr = F_PEEL_EX ? 6 : 4;
        if (!F_IPEEL || max_2g - bm.L > thr) return true;
        AMask A = bm.A, B = bm.B;
        int x1 = bm.x1, x2 = bm.x2, y1 = bm.y1, y2 = bm.y2;
        auto try_box = [&](AMask A2, AMask B2, int r_peel) -> bool {
            BoxMasks ib;
            int L2 = fast_loss_box(s, A2, B2, pd, &ib);
            if (L2 < 0) return true;
            int eff = L2 - 2 * r_peel;
            if (eff > max_2g) return false;
            int l_half = (eff + 1) / 2;
            if (l_half > best_ls) best_ls = l_half;
            int rem2 = max_2g + 2 * r_peel - L2;
            if (F_ZSL && rem2 <= 1) {
                if (!apply_zsl(s, ib, pa, pb, pd, rem2, ch)) return false;
            }
            return true;
        };
        AMask Al = A & ~abit(x1), Ar = A & ~abit(x2);
        AMask Bb = B & ~abit(y1), Bt = B & ~abit(y2);
        AMask sf0 = (AMask)s.f[0], sf1 = (AMask)s.f[1];
        if (Al && ((sf0 >> tz_m(Al)) & 1) && !try_box(Al, B, 1)) return false;
        if (Ar && ((sf0 >> msb_m(Ar)) & 1) && !try_box(Ar, B, 1)) return false;
        if (Bb && ((sf1 >> tz_m(Bb)) & 1) && !try_box(A, Bb, 1)) return false;
        if (Bt && ((sf1 >> msb_m(Bt)) & 1) && !try_box(A, Bt, 1)) return false;
        AMask Alr = Al & ~abit(x2), Bbt = Bb & ~abit(y2);
        if (Alr && Bbt && ((sf0 >> tz_m(Alr)) & 1) && ((sf0 >> msb_m(Alr)) & 1) &&
            ((sf1 >> tz_m(Bbt)) & 1) && ((sf1 >> msb_m(Bbt)) & 1)) {
            if (!try_box(Alr, Bbt, 4)) return false;
        }
        return true;
    }

    // Davies Sharp Even-Square Reflection Symmetry (valid for ALL odd g0 >= 1 when g = 0, |D|=|S|=g0 odd, |X|=|Y|=g0+1 even)
    inline bool apply_sharp_square(St& s, const BoxMasks& bm, Mask pa, Mask /*pb*/, Mask pd,
                                   int a_sz, int b_sz, int x_sz, int y_sz, bool& ch) const {
        if (a_sz != b_sz || (a_sz & 1) == 0 || x_sz != a_sz + 1 || y_sz != a_sz + 1) return true;
        int x1 = bm.x1, x2 = bm.x2, y1 = bm.y1, y2 = bm.y2;
        if (x2 - x1 != y2 - y1) return false;
        int xsum = x1 + x2, ysum = y1 + y2;
        // Davies's sharp even-square lemma holds over R (both integer and half-integer centers x0, y0).
        // Since x2 - x1 == y2 - y1, d0 = x0 - y0 + (n - 1) = x1 - y1 + (n - 1) and s0 = x0 + y0 = x1 + y2 are exact integers.
        int d0 = x1 - y1 + (n - 1);
        int s0 = x1 + y2;
        if (d0 < 0 || d0 >= NL[2] || s0 < 0 || s0 >= NL[3]) return false;

        // Center diagonals d0, s0 MUST be occupied (since g0 is odd and D, S are symmetric)
        if ((s.f[2] >> d0) & 1) return false;
        if ((s.f[3] >> s0) & 1) return false;
        if (!((s.o[2] >> d0) & 1)) { s.o[2] |= bit(d0); ch = true; }
        if (!((s.o[3] >> s0) & 1)) { s.o[3] |= bit(s0); ch = true; }

        // Propagate X reflection about x0 and X <-> Y translation (y = x - x1 + y1) inside [x1, x2]
        // Note: all x < x1 or x > x2 in pa are already occupied in s.o[0]!
        int dx = y1 - x1;
        for (int x = x1; x <= x2; x++) {
            if (!((pa >> x) & 1)) continue;
            int xr = xsum - x;
            int y = x + dx;
            int yr = ysum - y;
            bool is_f = ((s.f[0] >> x) & 1) || ((s.f[0] >> xr) & 1) || ((s.f[1] >> y) & 1) || ((s.f[1] >> yr) & 1);
            bool is_o = ((s.o[0] >> x) & 1) || ((s.o[0] >> xr) & 1) || ((s.o[1] >> y) & 1) || ((s.o[1] >> yr) & 1);
            if (is_f && is_o) return false;
            if (is_f) {
                Mask m0 = bit(x) | bit(xr), m1 = bit(y) | bit(yr);
                if ((s.f[0] & m0) != m0) { s.f[0] |= m0; ch = true; }
                if ((s.f[1] & m1) != m1) { s.f[1] |= m1; ch = true; }
            } else if (is_o) {
                Mask m0 = bit(x) | bit(xr), m1 = bit(y) | bit(yr);
                if ((s.o[0] & m0) != m0) { s.o[0] |= m0; ch = true; }
                if ((s.o[1] & m1) != m1) { s.o[1] |= m1; ch = true; }
            }
        }
        // Propagate D reflection about d0 and D <-> S translation (s = d - d0 + s0)
        // Note: D is strictly inside (x1 - y2 + n - 1, x2 - y1 + n - 1), half-width W = x2 - x1 = y2 - y1!
        int W = x2 - x1;
        for (int del = 1; del < W; del++) {
            int d1 = d0 - del, d2 = d0 + del;
            if (d1 < 0 || d2 >= NL[2] || !((pd >> d1) & 1)) continue;
            int s1 = s0 - del, s2 = s0 + del;
            if (s1 < 0 || s2 >= NL[3]) {
                // If s1 or s2 is out of board, none of d1, d2, s1, s2 can be occupied!
                if (((s.o[2] >> d1) & 1) || ((s.o[2] >> d2) & 1)) return false;
                Mask md2 = bit(d1) | bit(d2);
                if ((s.f[2] & md2) != md2) { s.f[2] |= md2; ch = true; }
                continue;
            }
            bool is_o = ((s.o[2] >> d1) & 1) || ((s.o[2] >> d2) & 1) || ((s.o[3] >> s1) & 1) || ((s.o[3] >> s2) & 1);
            bool is_f = ((s.f[2] >> d1) & 1) || ((s.f[2] >> d2) & 1) || ((s.f[3] >> s1) & 1) || ((s.f[3] >> s2) & 1);
            if (is_o && is_f) return false;
            if (is_o) {
                Mask m2 = bit(d1) | bit(d2), m3 = bit(s1) | bit(s2);
                if ((s.o[2] & m2) != m2) { s.o[2] |= m2; ch = true; }
                if ((s.o[3] & m3) != m3) { s.o[3] |= m3; ch = true; }
            } else if (is_f) {
                Mask m2 = bit(d1) | bit(d2), m3 = bit(s1) | bit(s2);
                if ((s.f[2] & m2) != m2) { s.f[2] |= m2; ch = true; }
                if ((s.f[3] & m3) != m3) { s.f[3] |= m3; ch = true; }
            }
        }
        return true;
    }

    // Exact interval [lo, hi] for p1(W) = sum_{w in W} crd[f][w], where W has exact size sz,
    // must contain `fixed`, and remaining `need = sz - pc(fixed)` elements come from `cand`!
    inline bool p1_bounds(int f, Mask fixed, Mask cand, int sz, ll& lo, ll& hi) const {
        int nf = pc_m(fixed), nc = pc_m(cand);
        int need = sz - nf;
        if (need < 0 || need > nc) return false;
        ll base = 0;
        for (Mask z = fixed; z; z &= z - 1) base += crd[f][tz_m(z)];
        if (need == 0) { lo = hi = base; return true; }
        // Note: for f = 0, 1, 3, crd[f][i] is strictly INCREASING in i!
        // For f = 2 (LD y-x = -(i - 4k)), crd[2][i] is strictly DECREASING in i!
        ll sum_low_idx = 0, sum_high_idx = 0;
        Mask z = cand;
        for (int t = 0; t < need; t++) {
            int i = tz_m(z); z &= z - 1;
            sum_low_idx += crd[f][i];
        }
        z = cand;
        for (int t = 0; t < need; t++) {
            int i = msb_m(z); z &= ~bit(i);
            sum_high_idx += crd[f][i];
        }
        if (f != 2) {
            lo = base + sum_low_idx;
            hi = base + sum_high_idx;
        } else {
            lo = base + sum_high_idx;
            hi = base + sum_low_idx;
        }
        return true;
    }

    // Check single linear equation cD*p1(D) + cS*p1(S) + cX*p1(X) + cY*p1(Y) = 0 with intervals
    static inline bool lin_eq_feasible(i128 cD, i128 cS, i128 cX, i128 cY,
                                       ll loD, ll hiD, ll loS, ll hiS,
                                       ll loX, ll hiX, ll loY, ll hiY) {
        if (cD == 0 && cS == 0 && cX == 0 && cY == 0) return true;
        i128 lo = 0, hi = 0;
        auto add = [&](i128 c, ll a, ll b) {
            if (c > 0) { lo += c * a; hi += c * b; }
            else if (c < 0) { lo += c * b; hi += c * a; }
        };
        add(cD, loD, hiD); add(cS, loS, hiS); add(cX, loX, hiX); add(cY, loY, hiY);
        return lo <= 0 && 0 <= hi;
    }

    // Check exact Lee-Davies degree-1 (interval) and degree-2 (when all 4 sets determined) for a specific tuple (a, b, xsz, ysz)
    inline bool check_interp_tuple(const St& s, Mask pa, Mask pb, Mask pd,
                                   int a, int b, int xsz, int ysz) const {
        int g = a + b + 2 - xsz - ysz;
        if (g < 0) return false;
        if (g == 0 && !is_C_zero(a, b, xsz - 1)) return false;
        if (!F_INT12 || g > 2) return true;

        Mask fx = s.f[0] & pa, cx = AL[0] & pa & ~s.o[0] & ~s.f[0];
        Mask fy = s.f[1] & pb, cy = AL[1] & pb & ~s.o[1] & ~s.f[1];
        Mask fd = s.o[2] & pd, cd = AL[2] & pd & ~s.o[2] & ~s.f[2];
        Mask fs = s.o[3] & pd, cs_m = AL[3] & pd & ~s.o[3] & ~s.f[3];

        ll loX, hiX, loY, hiY, loD, hiD, loS, hiS;
        if (!p1_bounds(0, fx, cx, xsz, loX, hiX)) return false;
        if (!p1_bounds(1, fy, cy, ysz, loY, hiY)) return false;
        if (!p1_bounds(2, fd, cd, a, loD, hiD)) return false;
        if (!p1_bounds(3, fs, cs_m, b, loS, hiS)) return false;

        // Degree 1 checks: r = g + i + j = 1
        if (g == 0) {
            // (i, j) = (1, 0): k0 = xsz - 2
            if (!lin_eq_feasible(-get_C(a - 1, b, xsz - 2), -get_C(a, b - 1, xsz - 2),
                                 get_C(a, b, xsz - 1), get_C(a, b, xsz - 2),
                                 loD, hiD, loS, hiS, loX, hiX, loY, hiY)) return false;
            // (i, j) = (0, 1): k0 = xsz - 1
            if (!lin_eq_feasible(-get_C(a - 1, b, xsz - 1), -get_C(a, b - 1, xsz - 1),
                                 get_C(a, b, xsz), get_C(a, b, xsz - 1),
                                 loD, hiD, loS, hiS, loX, hiX, loY, hiY)) return false;
        } else if (g == 1) {
            // (i, j) = (0, 0): k0 = xsz - 1
            if (!lin_eq_feasible(-get_C(a - 1, b, xsz - 1), -get_C(a, b - 1, xsz - 1),
                                 get_C(a, b, xsz), get_C(a, b, xsz - 1),
                                 loD, hiD, loS, hiS, loX, hiX, loY, hiY)) return false;
        }

        // Exact Degree 2 check whenever all 4 sets of this rectangle are completely fixed!
        if (loX == hiX && loY == hiY && loD == hiD && loS == hiS &&
            pc_m(fx) == xsz && pc_m(fy) == ysz && pc_m(fd) == a && pc_m(fs) == b) {
            auto get_p2 = [&](int f, Mask W) -> i128 {
                i128 r = 0;
                for (Mask z = W; z; z &= z - 1) r += sq[f][tz_m(z)];
                return r;
            };
            i128 p1X = loX, p1Y = loY, p1D = loD, p1S = loS;
            i128 p2X = get_p2(0, fx), p2Y = get_p2(1, fy), p2D = get_p2(2, fd), p2S = get_p2(3, fs);
            auto check_deg2 = [&](int ii) -> bool {
                int k0 = xsz - 1 - ii;
                i128 val = (p1D * p1D - p2D) * get_C(a - 2, b, k0)
                         + (p1S * p1S - p2S) * get_C(a, b - 2, k0)
                         + (p1X * p1X + p2X) * get_C(a, b, k0 + 2)
                         + (p1Y * p1Y + p2Y) * get_C(a, b, k0)
                         + 2 * p1D * p1S * get_C(a - 1, b - 1, k0)
                         - 2 * p1D * p1X * get_C(a - 1, b, k0 + 1)
                         - 2 * p1D * p1Y * get_C(a - 1, b, k0)
                         - 2 * p1S * p1X * get_C(a, b - 1, k0 + 1)
                         - 2 * p1S * p1Y * get_C(a, b - 1, k0)
                         + 2 * p1X * p1Y * get_C(a, b, k0 + 1);
                return val == 0;
            };
            if (g == 0) {
                if (!check_deg2(0) || !check_deg2(1) || !check_deg2(2)) return false;
            } else if (g == 1) {
                if (!check_deg2(0) || !check_deg2(1)) return false;
            } else if (g == 2) {
                if (!check_deg2(0)) return false;
            }
        }
        return true;
    }

    // Core propagation function
    bool prop(St& s, const Case& c) const {
        for (;;) {
            if (F_SIMM) { // только симметричные наборы: 1 все симметрии квадрата, 2 отражения по x и по y, 3 поворот на 180
                for (int w = 0; w < 2; w++) {
                    Mask* z = w ? s.f : s.o;
                    for (int f = 0; f < 4; f++) z[f] |= rev_n_m(z[f], NL[f]);
                    if (F_SIMM <= 2) z[2] = z[3] = (z[2] | z[3]);
                    if (F_SIMM == 1) z[0] = z[1] = (z[0] | z[1]);
                }
            }
            bool ch = false;
            int L[4][2], av[4][2], oc[4][2], tot = 0;

            // 1. Cheap exact line-count bounds
            for (int f = 0; f < 4; f++) {
                if (s.o[f] & s.f[f]) return false;
                for (int p = 0; p < 2; p++) {
                    Mask A = ALP[f][p];
                    oc[f][p] = pc_m(s.o[f] & A);
                    av[f][p] = pc_m(A & ~s.f[f]);
                    if (oc[f][p] > c.c[f][p]) return false;
                    L[f][p] = max(0, c.c[f][p] - av[f][p]);
                    tot += L[f][p];
                }
            }
            if (tot > 4) return false;

            // Quick parity-rectangle repeat check BEFORE loss
            int ps[2][2];
            for (int p = 0; p < 2; p++) {
                for (int q = 0; q < 2; q++) {
                    int r = p ^ q;
                    ps[p][q] = L[0][p] + L[1][q] + L[2][r] + L[3][r];
                    if (c.pv[p][q] && ps[p][q] > c.pb[p][q]) return false;
                }
            }

            // 2. Unit propagation on cells FIRST (cheapest, cascades fast!)
            AMask fc = 0, fr = 0;
            Mask fd = 0, fs = 0;
            AMask so0 = (AMask)s.o[0], so1 = (AMask)s.o[1], sf0 = (AMask)s.f[0], sf1 = (AMask)s.f[1];
            for (int y = 0; y < n; y++) {
                if ((so1 >> y) & 1) continue;
                AMask U = AL0 & ~(so0 | sh_a(s.o, 2, y, n) | sh_a(s.o, 3, y, n));
                if (!U) continue;
                AMask a = sf0, b = ((sf1 >> y) & 1) ? AL0 : (AMask)0;
                AMask d = sh_a(s.f, 2, y, n), e = sh_a(s.f, 3, y, n);
                if (U & a & b & d & e) return false;
                fc |= U & b & d & e & ~a;
                if (U & a & d & e & ~b) fr |= abit(y);
                fd |= (Mask)(U & a & b & e & ~d) << (n - 1 - y);
                fs |= (Mask)(U & a & b & d & ~e) << y;
            }
            if (fc | fr | fd | fs) {
                s.o[0] |= (Mask)fc; s.o[1] |= (Mask)fr; s.o[2] |= fd; s.o[3] |= fs;
                continue;
            }

            auto run_qprop = [&]() -> bool {
                AMask q_any_c = 0, q_two_c = 0;
                Mask q_any_d = 0, q_two_d = 0;
                Mask q_any_s = 0, q_two_s = 0;
                AMask row_qm[64];
                int qcnt[2][2] = {{0, 0}, {0, 0}};
                AMask pmask_row[2];
                pmask_row[0] = (c.nn[0][0] ? Pa[0] : (AMask)0) | (c.nn[1][0] ? Pa[1] : (AMask)0);
                pmask_row[1] = (c.nn[0][1] ? Pa[0] : (AMask)0) | (c.nn[1][1] ? Pa[1] : (AMask)0);

                AMask qso0 = (AMask)s.o[0], qso1 = (AMask)s.o[1], qsf0 = (AMask)s.f[0], qsf1 = (AMask)s.f[1];
                AMask nf_row = AL0 & ~qsf1;
                for (int y = 0; y < n; y++) {
                    if (!((nf_row >> y) & 1)) { row_qm[y] = 0; continue; }
                    AMask qm = AL0 & pmask_row[y & 1] & ~(qsf0 | sh_a(s.f, 2, y, n) | sh_a(s.f, 3, y, n));
                    row_qm[y] = qm;
                    if (!qm) {
                        if ((qso1 >> y) & 1) return false;
                        s.f[1] |= bit(y); ch = true;
                        continue;
                    }
                    if (((qso1 >> y) & 1) && (qm & (qm - 1)) == 0) {
                        int x = tz_m(qm);
                        Mask m0 = bit(x), m2 = bit(x - y + n - 1), m3 = bit(x + y);
                        if (((s.o[0] & m0) == 0) || ((s.o[2] & m2) == 0) || ((s.o[3] & m3) == 0)) {
                            s.o[0] |= m0; s.o[2] |= m2; s.o[3] |= m3; ch = true;
                        }
                    }
                    q_two_c |= q_any_c & qm; q_any_c |= qm;
                    Mask dm = (Mask)qm << (n - 1 - y);
                    q_two_d |= q_any_d & dm; q_any_d |= dm;
                    Mask sm = (Mask)qm << y;
                    q_two_s |= q_any_s & sm; q_any_s |= sm;
                    qcnt[0][y & 1] += pc_m(qm & Pa[0]);
                    qcnt[1][y & 1] += pc_m(qm & Pa[1]);
                }
                if (qcnt[0][0] < c.nn[0][0] || qcnt[0][1] < c.nn[0][1] ||
                    qcnt[1][0] < c.nn[1][0] || qcnt[1][1] < c.nn[1][1]) return false;
                if (((AMask)s.o[0] & ~q_any_c) | (s.o[2] & ~q_any_d) | (s.o[3] & ~q_any_s)) return false;

                AMask nf0 = AL0 & ~(AMask)s.f[0] & ~q_any_c;
                Mask nf2 = AL[2] & ~s.f[2] & ~q_any_d;
                Mask nf3 = AL[3] & ~s.f[3] & ~q_any_s;
                if (nf0 | nf2 | nf3) { s.f[0] |= (Mask)nf0; s.f[2] |= nf2; s.f[3] |= nf3; ch = true; }

                // QPROP2: if qcnt[p][q] == c.nn[p][q] > 0, EVERY valid cell in (p,q) must hold a queen!
                if (F_QPROP2) {
                    for (int p = 0; p < 2; p++)
                        for (int q = 0; q < 2; q++)
                            if (c.nn[p][q] > 0 && qcnt[p][q] == c.nn[p][q]) {
                                for (int y = q; y < n; y += 2) {
                                    AMask z = row_qm[y] & Pa[p];
                                    for (; z; z &= z - 1) {
                                        int x = tz_m(z);
                                        Mask m0 = bit(x), m1 = bit(y), m2 = bit(x - y + n - 1), m3 = bit(x + y);
                                        if (!((s.o[0] & m0) && (s.o[1] & m1) && (s.o[2] & m2) && (s.o[3] & m3))) {
                                            s.o[0] |= m0; s.o[1] |= m1; s.o[2] |= m2; s.o[3] |= m3; ch = true;
                                        }
                                    }
                                }
                            }
                }

                // Unique valid queen square on any occupied col/diff/sum forces all 4 lines of that square OCCUPIED
                AMask u0 = (AMask)s.o[0] & q_any_c & ~q_two_c;
                Mask u2 = s.o[2] & q_any_d & ~q_two_d;
                Mask u3 = s.o[3] & q_any_s & ~q_two_s;
                if (u0 | u2 | u3) {
                    for (int y = 0; y < n; y++) {
                        AMask qm = row_qm[y];
                        if (!qm) continue;
                        AMask hit = qm & (u0 | (AMask)(u2 >> (n - 1 - y)) | (AMask)(u3 >> y));
                        for (AMask z = hit; z; z &= z - 1) {
                            int x = tz_m(z);
                            Mask m0 = bit(x), m1 = bit(y), m2 = bit(x - y + n - 1), m3 = bit(x + y);
                            if (!((s.o[0] & m0) && (s.o[1] & m1) && (s.o[2] & m2) && (s.o[3] & m3))) {
                                s.o[0] |= m0; s.o[1] |= m1; s.o[2] |= m2; s.o[3] |= m3; ch = true;
                            }
                        }
                    }
                }
                return true;
            };

            // 2b. QPROP before KR only when FAST_PROP==0
            if (F_QPROP && !F_NP && !F_FAST_PROP) {
                if (!run_qprop()) return false;
                if (ch) continue;
            }

            // 3. Fast O(1) bitboard loss() + optional onion peeling (PEEL)
            int ls[2][2] = {{0, 0}, {0, 0}}, l0_raw = 0, l0 = 0;
            BoxMasks bm0, bm[2][2];
            bool has_bm0 = false, has_bm[2][2] = {{false, false}, {false, false}};
            if (F_KR) {
                int raw = peeled_loss(s, AL0, AL0, AL[2], &bm0);
                if (raw >= 0) { has_bm0 = true; l0_raw = raw; }
                if (l0_raw + 2 * tot > 8) return false;
                l0 = (l0_raw + 1) / 2;
                for (int p = 0; p < 2; p++) {
                    for (int q = 0; q < 2; q++) {
                        if (!c.pv[p][q]) continue;
                        int r = p ^ q;
                        int rl = peeled_loss(s, Pa[p], Pa[q], P[r], &bm[p][q]);
                        if (rl >= 0) {
                            has_bm[p][q] = true;
                            ls[p][q] = (rl + 1) / 2;
                            if (ps[p][q] + ls[p][q] > c.pb[p][q]) return false;
                        }
                    }
                }
            }

            // 4. Line-quota propagation + INT0 (degree-0 interpolation + 1-step repeat ban!)
            int bcap[4][2];
            for (int f = 0; f < 4; f++) {
                for (int p = 0; p < 2; p++) {
                    int b = 4 - l0 - (tot - L[f][p]);
                    for (int e = 0; e < 2; e++) {
                        int P1, Q1;
                        if (f == 0) { P1 = p; Q1 = e; }
                        else if (f == 1) { P1 = e; Q1 = p; }
                        else { P1 = e; Q1 = e ^ p; }
                        if (c.pv[P1][Q1])
                            b = min(b, c.pb[P1][Q1] - ls[P1][Q1] - (ps[P1][Q1] - L[f][p]));
                    }
                    // INT0 1-step lookahead: if hitting max repeats b forces g_{P1,Q1}=0 with C!=0, decrement b!
                    if (F_INT0 && b == L[f][p] + 1) {
                        bool ban_step = false;
                        for (int e = 0; e < 2 && !ban_step; e++) {
                            int P1, Q1;
                            if (f == 0) { P1 = p; Q1 = e; }
                            else if (f == 1) { P1 = e; Q1 = p; }
                            else { P1 = e; Q1 = e ^ p; }
                            if (c.pv[P1][Q1] && ps[P1][Q1] + 1 == c.pb[P1][Q1]) {
                                int R1 = P1 ^ Q1;
                                int a_sz = c.c[2][R1] - L[2][R1] - (f == 2 ? 1 : 0);
                                int b_sz = c.c[3][R1] - L[3][R1] - (f == 3 ? 1 : 0);
                                int x_sz = c.ap[P1] + L[0][P1] + (f == 0 ? 1 : 0);
                                if (!is_C_zero(a_sz, b_sz, x_sz - 1)) ban_step = true;
                            }
                        }
                        if (!ban_step && F_INT_EXT && tot == 3) {
                            int a_all = m - L[2][0] - L[2][1] - (f == 2 ? 1 : 0);
                            int b_all = m - L[3][0] - L[3][1] - (f == 3 ? 1 : 0);
                            int x_all = 2 * k + L[0][0] + L[0][1] + (f == 0 ? 1 : 0);
                            if (!is_C_zero(a_all, b_all, x_all - 1)) ban_step = true;
                        }
                        if (ban_step) b--;
                    }
                    bcap[f][p] = b;
                    int mn = c.c[f][p] - b;
                    if (av[f][p] < mn) return false;
                    Mask un = ALP[f][p] & ~s.f[f] & ~s.o[f];
                    if (md == 1 && f < 2) {
                        int N = p ? 2 * k : 2 * k + 1;
                        if (oc[f][p] == N) return false;
                        if (oc[f][p] == N - 1 && un) { s.f[f] |= un; ch = true; continue; }
                    }
                    if (!un) continue;
                    if (oc[f][p] == c.c[f][p]) { s.f[f] |= un; ch = true; }
                    else if (av[f][p] == mn) { s.o[f] |= un; ch = true; }
                }
            }
            if (ch) continue;

            // 5. INT0 dynamic g=0 check on parity rectangles + full board M=1
            if (F_INT0) {
                for (int p = 0; p < 2; p++) {
                    for (int q = 0; q < 2; q++) {
                        if (!c.pv[p][q] || ps[p][q] != c.pb[p][q]) continue;
                        int r = p ^ q;
                        int a_sz = c.c[2][r] - L[2][r];
                        int b_sz = c.c[3][r] - L[3][r];
                        int x_sz = c.ap[p] + L[0][p];
                        if (!is_C_zero(a_sz, b_sz, x_sz - 1)) return false;
                    }
                }
                if (tot == 4) {
                    int a_all = m - L[2][0] - L[2][1];
                    int b_all = m - L[3][0] - L[3][1];
                    int x_all = 2 * k + L[0][0] + L[0][1];
                    if (!is_C_zero(a_all, b_all, x_all - 1)) return false;
                }
            }

            // 6. ZSL + IPEEL + SPAN + Davies sharp square + MOD4
            if ((F_ZSL || F_IPEEL || F_SPAN || F_SPAN2) && F_KR) {
                if (has_bm0) {
                    int max2g0 = 2 * (4 - tot);
                    int rem0 = max2g0 - bm0.L;
                    if (rem0 < 0) return false;
                    if (F_ZSL && rem0 <= 1) {
                        if (!apply_zsl(s, bm0, AL0, AL0, AL[2], rem0, ch)) return false;
                    }
                    if (F_SPAN || F_SPAN2) {
                        int a_all = m - L[2][0] - L[2][1];
                        int b_all = m - L[3][0] - L[3][1];
                        int x_all = 2 * k + L[0][0] + L[0][1];
                        int y_all = 2 * k + L[1][0] + L[1][1];
                        if (!apply_span(s, bm0, AL[2], a_all, b_all, x_all, y_all, ch)) return false;
                        if (ch) continue;
                    }
                    if (F_IPEEL) {
                        if (!apply_ipeel(s, bm0, AL0, AL0, AL[2], max2g0, l0, ch)) return false;
                    }
                    if (F_ZSL && tot == 4) {
                        int a_all = m - L[2][0] - L[2][1];
                        int b_all = m - L[3][0] - L[3][1];
                        int x_all = 2 * k + L[0][0] + L[0][1];
                        int y_all = 2 * k + L[1][0] + L[1][1];
                        if (!apply_sharp_square(s, bm0, AL[0], AL[1], AL[2], a_all, b_all, x_all, y_all, ch))
                            return false;
                        if (ch) continue;
                    }
                }
                for (int p = 0; p < 2 && !ch; p++) {
                    for (int q = 0; q < 2 && !ch; q++) {
                        if (!c.pv[p][q] || !has_bm[p][q]) continue;
                        int r = p ^ q;
                        int max2g = 2 * (c.pb[p][q] - ps[p][q]);
                        int rem = max2g - bm[p][q].L;
                        if (rem < 0) return false;
                        if (F_ZSL && rem <= 1) {
                            if (!apply_zsl(s, bm[p][q], Pa[p], Pa[q], P[r], rem, ch)) return false;
                        }
                        if (F_SPAN || F_SPAN2) {
                            int a_sz = c.c[2][r] - L[2][r];
                            int b_sz = c.c[3][r] - L[3][r];
                            int x_sz = c.ap[p] + L[0][p];
                            int y_sz = c.bq[q] + L[1][q];
                            if (!apply_span(s, bm[p][q], P[r], a_sz, b_sz, x_sz, y_sz, ch)) return false;
                            if (ch) break;
                        }
                        if (F_IPEEL) {
                            if (!apply_ipeel(s, bm[p][q], Pa[p], Pa[q], P[r], max2g, ls[p][q], ch)) return false;
                        }
                        if (F_ZSL && ps[p][q] == c.pb[p][q]) {
                            int a_sz = c.c[2][r] - L[2][r];
                            int b_sz = c.c[3][r] - L[3][r];
                            int x_sz = c.ap[p] + L[0][p];
                            int y_sz = c.bq[q] + L[1][q];
                            if (!apply_sharp_square(s, bm[p][q], P[p], P[q], P[r], a_sz, b_sz, x_sz, y_sz, ch))
                                return false;
                        }
                    }
                }
                if (ch) continue;
            }
            if (F_MOD4 && F_KR) {
                if (!apply_mod4(s, c, ps, ch)) return false;
                if (ch) continue;
            }

            // 6b. QPROP after cheap O(1) propagators when FAST_PROP==1
            if (F_QPROP && !F_NP && F_FAST_PROP) {
                if (!run_qprop()) return false;
                if (ch) continue;
            }

            // 7. INT12: exact degree-1 interval check (g=0,1) and degree-2 exact check (g=0,1,2)
            if (F_INT12) {
                for (int p = 0; p < 2; p++) {
                    for (int q = 0; q < 2; q++) {
                        if (!c.pv[p][q]) continue;
                        int slack = c.pb[p][q] - ps[p][q];
                        int r = p ^ q;
                        int a0 = c.c[2][r] - L[2][r];
                        int b0 = c.c[3][r] - L[3][r];
                        int x0 = c.ap[p] + L[0][p];
                        int y0 = c.bq[q] + L[1][q];
                        if (slack == 0) {
                            if (!check_interp_tuple(s, P[p], P[q], P[r], a0, b0, x0, y0)) return false;
                        } else if (slack == 1) {
                            bool any_ok = check_interp_tuple(s, P[p], P[q], P[r], a0, b0, x0, y0);
                            if (!any_ok && bcap[0][p] >= L[0][p] + 1)
                                any_ok = check_interp_tuple(s, P[p], P[q], P[r], a0, b0, x0 + 1, y0);
                            if (!any_ok && bcap[1][q] >= L[1][q] + 1)
                                any_ok = check_interp_tuple(s, P[p], P[q], P[r], a0, b0, x0, y0 + 1);
                            if (!any_ok && bcap[2][r] >= L[2][r] + 1)
                                any_ok = check_interp_tuple(s, P[p], P[q], P[r], a0 - 1, b0, x0, y0);
                            if (!any_ok && bcap[3][r] >= L[3][r] + 1)
                                any_ok = check_interp_tuple(s, P[p], P[q], P[r], a0, b0 - 1, x0, y0);
                            if (!any_ok) return false;
                        } else if (slack == 2) {
                            Mask ux = ALP[0][p] & ~s.o[0] & ~s.f[0];
                            Mask uy = ALP[1][q] & ~s.o[1] & ~s.f[1];
                            Mask ud = ALP[2][r] & ~s.o[2] & ~s.f[2];
                            Mask us = ALP[3][r] & ~s.o[3] & ~s.f[3];
                            if (!(ux | uy | ud | us)) {
                                int a_ex = oc[2][r], b_ex = oc[3][r];
                                int x_ex = pc_m(s.f[0] & P[p]), y_ex = pc_m(s.f[1] & P[q]);
                                if (!check_interp_tuple(s, P[p], P[q], P[r], a_ex, b_ex, x_ex, y_ex))
                                    return false;
                            }
                        }
                    }
                }
                // Full board M=1 check when tot == 4 (g_all == 0) or (INT_EXT && tot == 3)
                if (tot == 4) {
                    int a_all = m - L[2][0] - L[2][1];
                    int b_all = m - L[3][0] - L[3][1];
                    int x_all = 2 * k + L[0][0] + L[0][1];
                    int y_all = 2 * k + L[1][0] + L[1][1];
                    if (!check_interp_tuple(s, AL[0], AL[1], AL[2], a_all, b_all, x_all, y_all))
                        return false;
                } else if (F_INT_EXT && tot == 3) {
                    int a_all = m - L[2][0] - L[2][1];
                    int b_all = m - L[3][0] - L[3][1];
                    int x_all = 2 * k + L[0][0] + L[0][1];
                    int y_all = 2 * k + L[1][0] + L[1][1];
                    bool any_ok = check_interp_tuple(s, AL[0], AL[1], AL[2], a_all, b_all, x_all, y_all);
                    if (!any_ok && (bcap[0][0] >= L[0][0] + 1 || bcap[0][1] >= L[0][1] + 1))
                        any_ok = check_interp_tuple(s, AL[0], AL[1], AL[2], a_all, b_all, x_all + 1, y_all);
                    if (!any_ok && (bcap[1][0] >= L[1][0] + 1 || bcap[1][1] >= L[1][1] + 1))
                        any_ok = check_interp_tuple(s, AL[0], AL[1], AL[2], a_all, b_all, x_all, y_all + 1);
                    if (!any_ok && (bcap[2][0] >= L[2][0] + 1 || bcap[2][1] >= L[2][1] + 1))
                        any_ok = check_interp_tuple(s, AL[0], AL[1], AL[2], a_all - 1, b_all, x_all, y_all);
                    if (!any_ok && (bcap[3][0] >= L[3][0] + 1 || bcap[3][1] >= L[3][1] + 1))
                        any_ok = check_interp_tuple(s, AL[0], AL[1], AL[2], a_all, b_all - 1, x_all, y_all);
                    if (!any_ok) return false;
                }
            }

            // 8. Parallelogram law + First-moment sum laws (PAR2 parity-aware OR original)
            if (!F_NP) {
                if (F_PAR2) {
                    ll raz = 0;
                    int fre = 4 - l0 - tot;
                    if (fre < 0) return false;

                    int mgain[8][4], mg_cnt[8];
                    int grp_q[4][2], grp_r0[4][2], grp_cap[4][2], grp_last[4][2], grp_next[4][2];
                    Mask grp_un[4][2];
                    bool has_next[4][2];

                    for (int f = 0; f < 4; f++) {
                        int h = NL[f] / 2;
                        for (int p = 0; p < 2; p++) {
                            int gi = f * 2 + p;
                            mg_cnt[gi] = 0;
                            Mask nf = ALP[f][p] & ~s.f[f];
                            if (c.c[f][p] > 0 && !nf) return false;
                            Mask occ = s.o[f] & ALP[f][p];
                            Mask un = nf & ~occ;
                            grp_un[f][p] = un;
                            int t = c.c[f][p] - oc[f][p];
                            int r0 = L[f][p]; // == max(0, t - nu)
                            int q = t - r0;
                            int cap = min(q, max(0, bcap[f][p] - r0));
                            grp_q[f][p] = q;
                            grp_r0[f][p] = r0;
                            grp_cap[f][p] = cap;
                            has_next[f][p] = false;
                            grp_last[f][p] = 0;
                            grp_next[f][p] = 0;

                            ll a = 0;
                            for (Mask z = occ; z; z &= z - 1) a += sq[f][tz_m(z)];
                            if (t == 0) {
                                raz += (f < 2 ? 2 * a : -a);
                                continue;
                            }
                            if (f < 2) {
                                // Maximize sum of squares: scan from outside (0 and n-1) inward in AMask!
                                AMask nf_a = (AMask)nf, un_a = (AMask)un;
                                int lo_i = tz_m(nf_a), hi_i = msb_m(nf_a);
                                int M = max(sq[f][lo_i], sq[f][hi_i]);
                                a += (ll)r0 * M;
                                int chosen_all[64], cn = 0;
                                AMask z = un_a;
                                while (z && cn < q) {
                                    int l = tz_m(z), r = msb_m(z);
                                    int sl = sq[f][l], sr = sq[f][r];
                                    if (sl >= sr) { chosen_all[cn++] = sl; a += sl; z &= ~abit(l); }
                                    else { chosen_all[cn++] = sr; a += sr; z &= ~abit(r); }
                                }
                                if (z) {
                                    int l = tz_m(z), r = msb_m(z);
                                    grp_next[f][p] = max(sq[f][l], sq[f][r]);
                                    has_next[f][p] = true;
                                }
                                grp_last[f][p] = cn ? chosen_all[cn - 1] : M;
                                raz += 2 * a;
                                for (int j = 0; j < cap; j++) {
                                    mgain[gi][mg_cnt[gi]++] = 2 * (M - chosen_all[cn - 1 - j]);
                                }
                            } else {
                                // Minimize sum of squares: scan from center h outward!
                                // Split nf / un into left (<= h) and right (> h) for O(q) bit-scans!
                                Mask low_mask = (bit(h + 1) - 1);
                                Mask nfL = nf & low_mask, nfR = nf & ~low_mask;
                                int M = 1000000000;
                                if (nfL) M = min(M, sq[f][msb_m(nfL)]);
                                if (nfR) M = min(M, sq[f][tz_m(nfR)]);
                                a += (ll)r0 * M;
                                Mask uL = un & low_mask, uR = un & ~low_mask;
                                int chosen_all[64], cn = 0;
                                while ((uL | uR) && cn < q) {
                                    int sL = uL ? sq[f][msb_m(uL)] : 1000000000;
                                    int sR = uR ? sq[f][tz_m(uR)] : 1000000000;
                                    if (sL <= sR) {
                                        int idx = msb_m(uL);
                                        chosen_all[cn++] = sL; a += sL; uL &= ~bit(idx);
                                    } else {
                                        int idx = tz_m(uR);
                                        chosen_all[cn++] = sR; a += sR; uR &= ~bit(idx);
                                    }
                                }
                                if (uL | uR) {
                                    int sL = uL ? sq[f][msb_m(uL)] : 1000000000;
                                    int sR = uR ? sq[f][tz_m(uR)] : 1000000000;
                                    grp_next[f][p] = min(sL, sR);
                                    has_next[f][p] = true;
                                }
                                grp_last[f][p] = cn ? chosen_all[cn - 1] : M;
                                raz -= a;
                                for (int j = 0; j < cap; j++) {
                                    mgain[gi][mg_cnt[gi]++] = chosen_all[cn - 1 - j] - M;
                                }
                            }
                        }
                    }

                    // Compute exact maximum extra gain from <= fre repeats respecting all 4 rectangle budgets!
                    int rem_r[2][2];
                    for (int p = 0; p < 2; p++)
                        for (int q = 0; q < 2; q++)
                            rem_r[p][q] = c.pv[p][q] ? (c.pb[p][q] - ps[p][q] - ls[p][q]) : 100;

                    ll best_extra = 0;
                    if (fre > 0) {
                        // Fast sound upper bound: top `fre` marginal gains across all 8 groups, tracking which group each came from
                        int top[4] = {0, 0, 0, 0}, top_gi[4] = {-1, -1, -1, -1};
                        for (int gi = 0; gi < 8; gi++) {
                            for (int j = 0; j < mg_cnt[gi]; j++) {
                                int v = mgain[gi][j];
                                if (v > top[fre - 1]) {
                                    int pos = fre - 1;
                                    while (pos > 0 && v > top[pos - 1]) {
                                        top[pos] = top[pos - 1]; top_gi[pos] = top_gi[pos - 1]; pos--;
                                    }
                                    top[pos] = v; top_gi[pos] = gi;
                                }
                            }
                        }
                        int u00 = 0, u01 = 0, u10 = 0, u11 = 0;
                        for (int j = 0; j < fre; j++) {
                            best_extra += top[j];
                            int gi = top_gi[j];
                            if (gi >= 0) {
                                int f = gi >> 1, p = gi & 1;
                                if (f == 0) { if (p == 0) { u00++; u01++; } else { u10++; u11++; } }
                                else if (f == 1) { if (p == 0) { u00++; u10++; } else { u01++; u11++; } }
                                else { if (p == 0) { u00++; u11++; } else { u01++; u10++; } }
                            }
                        }
                        if (raz + best_extra < 0) return false;
                        // Only run exact coupled search if greedy actually violated a rectangle budget!
                        bool violated = (u00 > rem_r[0][0]) || (u01 > rem_r[0][1]) || (u10 > rem_r[1][0]) || (u11 > rem_r[1][1]);
                        if (violated && (raz < 0 || raz + best_extra < 150)) {
                            // Exact small DP/search over 8 groups with sum <= fre <= 4 and rem_r[2][2]
                            ll ex_best = 0;
                            auto dfs_ex = [&](auto&& self, int gi, int left, ll cur, int r00, int r01, int r10, int r11) -> void {
                                if (cur > ex_best) ex_best = cur;
                                if (gi == 8 || left == 0) return;
                                // 0 repeats in gi
                                self(self, gi + 1, left, cur, r00, r01, r10, r11);
                                int f = gi >> 1, p = gi & 1;
                                int mx_e = min(left, mg_cnt[gi]);
                                if (f == 0) mx_e = min(mx_e, p == 0 ? min(r00, r01) : min(r10, r11));
                                else if (f == 1) mx_e = min(mx_e, p == 0 ? min(r00, r10) : min(r01, r11));
                                else mx_e = min(mx_e, p == 0 ? min(r00, r11) : min(r01, r10));
                                ll add = 0;
                                for (int e = 1; e <= mx_e; e++) {
                                    add += mgain[gi][e - 1];
                                    int n00 = r00, n01 = r01, n10 = r10, n11 = r11;
                                    if (f == 0) { if (p == 0) { n00 -= e; n01 -= e; } else { n10 -= e; n11 -= e; } }
                                    else if (f == 1) { if (p == 0) { n00 -= e; n10 -= e; } else { n01 -= e; n11 -= e; } }
                                    else { if (p == 0) { n00 -= e; n11 -= e; } else { n01 -= e; n10 -= e; } }
                                    self(self, gi + 1, left - e, cur + add, n00, n01, n10, n11);
                                }
                            };
                            dfs_ex(dfs_ex, 0, fre, 0, rem_r[0][0], rem_r[0][1], rem_r[1][0], rem_r[1][1]);
                            best_extra = ex_best;
                        }
                    }
                    ll slack_par = raz + best_extra;
                    if (slack_par < 0) return false;

                    // Parallelogram bound propagation: skip when slack_par >= (4k)^2 (FAST_PROP)
                    ll max_drop_lim = (ll)(NL[2] / 2) * (NL[2] / 2);
                    if (!F_FAST_PROP || slack_par < max_drop_lim) {
                    for (int f = 0; f < 4; f++) {
                        for (int p = 0; p < 2; p++) {
                            Mask un = grp_un[f][p];
                            if (!un || grp_r0[f][p] > 0) continue;
                            int q = grp_q[f][p], cap = grp_cap[f][p];
                            // Rule 1: forbid unchosen u from being occupied when q > cap (so u cannot force fewer repeats)
                            if (q > cap && has_next[f][p]) {
                                int last = grp_last[f][p];
                                if (f < 2) {
                                    // Unchosen lines have sq[f][u] <= grp_next <= last; drop >= 2*(last - sq[f][u])
                                    if (2LL * (last - 0) > slack_par) {
                                        for (Mask z = un; z; z &= z - 1) {
                                            int i = tz_m(z);
                                            if (sq[f][i] < last && 2LL * (last - sq[f][i]) > slack_par) {
                                                s.f[f] |= bit(i); ch = true;
                                            }
                                        }
                                    }
                                } else {
                                    int max_sq = (NL[f] / 2) * (NL[f] / 2);
                                    if ((ll)(max_sq - last) > slack_par) {
                                        for (Mask z = un; z; z &= z - 1) {
                                            int i = tz_m(z);
                                            if (sq[f][i] > last && (ll)(sq[f][i] - last) > slack_par) {
                                                s.f[f] |= bit(i); ch = true;
                                            }
                                        }
                                    }
                                }
                            }
                            // Rule 2: when cap == 0 and has_next, making a chosen u FREE drops raz by exact gap to grp_next
                            if (cap == 0 && has_next[f][p]) {
                                int nxt = grp_next[f][p];
                                if (f < 2) {
                                    for (Mask z = un; z; z &= z - 1) {
                                        int i = tz_m(z);
                                        if (sq[f][i] > nxt && 2LL * (sq[f][i] - nxt) > slack_par) {
                                            s.o[f] |= bit(i); ch = true;
                                        }
                                    }
                                } else {
                                    for (Mask z = un; z; z &= z - 1) {
                                        int i = tz_m(z);
                                        if (sq[f][i] < nxt && (ll)(nxt - sq[f][i]) > slack_par) {
                                            s.o[f] |= bit(i); ch = true;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    } // end slack_par < max_drop_lim
                    if (ch) continue;
                } else {
                    // Original bez_chetnosti.cpp parallelogram check (for A/B testing)
                    ll raz = 0; int gain = 0, used = 0;
                    for (int f = 0; f < 4; f++) {
                        int t = m - pc_m(s.o[f]); ll a = 0;
                        for (Mask z = s.o[f]; z; z &= z - 1) a += sq[f][tz_m(z)];
                        int h = NL[f] / 2; Mask nf = AL[f] & ~s.f[f], un = nf & ~s.o[f];
                        if (!nf) return false;
                        int nu = pc_m(un), r = max(0, t - nu); used += r; t -= r;
                        if (f < 2) {
                            int i = h; while (!(((nf >> (h + i)) | (nf >> (h - i))) & 1)) i--;
                            int M = i * i, last = M; a += (ll)r * M;
                            for (i = h; i >= 0 && t; i--) {
                                if ((un >> (h + i)) & 1) { a += i * i; t--; last = i * i; }
                                if (i && t && ((un >> (h - i)) & 1)) { a += i * i; t--; last = i * i; }
                            }
                            raz += 2 * a; gain = max(gain, 2 * (M - last));
                        } else {
                            int i = 0; while (!(((nf >> (h + i)) | (nf >> (h - i))) & 1)) i++;
                            int M = i * i, last = M; a += (ll)r * M;
                            for (i = 0; i <= h && t; i++) {
                                if ((un >> (h + i)) & 1) { a += i * i; t--; last = i * i; }
                                if (i && t && ((un >> (h - i)) & 1)) { a += i * i; t--; last = i * i; }
                            }
                            raz -= a; gain = max(gain, last - M);
                        }
                    }
                    if (4 - l0 - tot < 0) return false;
                    int fre = 4 - l0 - used;
                    if (fre < 0) return false;
                    if (raz + (ll)fre * gain < 0) return false;
                }
            }

            // 9. First-moment sum laws: sum(x) - sum(y) = sum(d_bc), sum(x) + sum(y) = sum(s)
            if (!F_NM) {
                ll lo[4] = {0, 0, 0, 0}, hi[4] = {0, 0, 0, 0};
                if (F_PAR2) {
                    // Parity-aware sum bounds using exact c.c[f][p] and bcap[f][p]
                    for (int f = 0; f < 4; f++) {
                        int h = NL[f] / 2;
                        for (int p = 0; p < 2; p++) {
                            Mask nf = ALP[f][p] & ~s.f[f];
                            if (c.c[f][p] > 0 && !nf) return false;
                            Mask occ = s.o[f] & ALP[f][p];
                            Mask un = nf & ~occ;
                            int t = c.c[f][p] - oc[f][p];
                            ll a = 0;
                            for (Mask z = occ; z; z &= z - 1) a += (ll)tz_m(z) - h;
                            if (t == 0) { lo[f] += a; hi[f] += a; continue; }
                            int mn = tz_m(nf) - h, mx1 = msb_m(nf) - h;
                            int r_max = min(t, bcap[f][p]);
                            int r_min = L[f][p];
                            // Note: using r_max copies of mn (resp. mx1) and (t - r_max) smallest (resp. largest) of un
                            // is ALWAYS <= (resp. >=) any valid choice with r in [r_min, r_max]!
                            int q = t - r_max;
                            ll l_fp = a + (ll)r_max * mn, h_fp = a + (ll)r_max * mx1;
                            Mask z = un;
                            for (int i = 0; i < q; i++) { int id = tz_m(z); l_fp += id - h; z &= z - 1; }
                            z = un;
                            for (int i = 0; i < q; i++) { int id = msb_m(z); h_fp += id - h; z &= ~bit(id); }
                            lo[f] += l_fp; hi[f] += h_fp;
                            (void)r_min;
                        }
                    }
                } else {
                    for (int f = 0; f < 4; f++) {
                        int h = NL[f] / 2, t = m - pc_m(s.o[f]); ll a = 0;
                        for (Mask z = s.o[f]; z; z &= z - 1) a += (ll)tz_m(z) - h;
                        Mask nf = AL[f] & ~s.f[f], un = nf & ~s.o[f];
                        if (!nf) return false;
                        int mn = tz_m(nf) - h, mx1 = msb_m(nf) - h;
                        int r = max(min(4, t), t - pc_m(un)), q = t - r;
                        lo[f] = a + (ll)r * mn; hi[f] = a + (ll)r * mx1;
                        Mask z = un; for (int i = 0; i < q; i++) { lo[f] += tz_m(z) - h; z &= z - 1; }
                        z = un; for (int i = 0; i < q; i++) { int b = msb_m(z); hi[f] += b - h; z &= ~bit(b); }
                    }
                }
                if (lo[0] - hi[1] > hi[2] || hi[0] - lo[1] < lo[2] ||
                    lo[0] + lo[1] > hi[3] || hi[0] + hi[1] < lo[3]) return false;
            }

            return true;
        }
    }

    // ORD3: прямоугольники решаются по одному. Возвращает первый незаконченный (0..3 = 2p+q) или -1; kr=true, если его крайние линии ещё не известны.
    int tekushij(const St& s, const Case& c, bool& kr) const {
        int por[4]; int b = 0;
        for (int i = 1; i < 4; i++) if (c.pb[i >> 1][i & 1] < c.pb[b >> 1][b & 1]) b = i;
        por[0] = b; por[1] = 3 - b; por[2] = b ^ 1; por[3] = b ^ 2;
        if (F_ORD3 == 2) { por[1] = b ^ 1; por[2] = b ^ 2; por[3] = 3 - b; }
        if (c.pb[por[3] >> 1][por[3] & 1] < c.pb[por[2] >> 1][por[2] & 1]) swap(por[2], por[3]);
        for (int t = 0; t < 4; t++) {
            int p = por[t] >> 1, q = por[t] & 1;
            bool est = false;
            for (int y = q; y < n && !est; y += 2) {
                if (((AMask)s.o[1] >> y) & 1) continue;
                if (AL0 & Pa[p] & ~((AMask)s.o[0] | sh_a(s.o, 2, y, n) | sh_a(s.o, 3, y, n))) est = true;
            }
            if (!est) continue;
            kr = false;
            for (int f = 0; f < 2; f++) {
                AMask zz = AL0 & Pa[f ? q : p] & ~(AMask)s.o[f];
                if (!zz) continue;
                if (!(((AMask)s.f[f] >> tz_m(zz)) & 1) || !(((AMask)s.f[f] >> msb_m(zz)) & 1)) { kr = true; return por[t]; }
            }
            return por[t];
        }
        return -1;
    }
    bool pick(const St& s, const Case& c, int& X, int& Y) const {
        AMask so0 = (AMask)s.o[0], so1 = (AMask)s.o[1], sf0 = (AMask)s.f[0], sf1 = (AMask)s.f[1];
        if (!F_ORD) {
            int best = -1;
            for (int y = 0; y < n; y++) {
                if ((so1 >> y) & 1) continue;
                AMask U = AL0 & ~(so0 | sh_a(s.o, 2, y, n) | sh_a(s.o, 3, y, n));
                if (!U) continue;
                AMask a = sf0, b = ((sf1 >> y) & 1) ? AL0 : (AMask)0;
                AMask d = sh_a(s.f, 2, y, n), e = sh_a(s.f, 3, y, n);
                for (AMask z = U; z; z &= z - 1) {
                    int x = tz_m(z);
                    int q = ((a >> x) & 1) + ((b >> x) & 1) + ((d >> x) & 1) + ((e >> x) & 1);
                    int A = abs(x - 2 * k), B = abs(y - 2 * k);
                    int v = q * 10000 + max(A, B) * 64 + min(A, B);
                    if (v > best) { best = v; X = x; Y = y; }
                }
            }
            return best >= 0;
        }
        // ORD=1 (and ORD2=1 dynamic loss-aware slack): prioritize binary branches (q==2) AND tightest parity rectangle!
        int L[4][2];
        for (int f = 0; f < 4; f++)
            for (int p = 0; p < 2; p++)
                L[f][p] = max(0, c.c[f][p] - pc_m(ALP[f][p] & ~s.f[f]));
        int rslack[2][2];
        for (int p = 0; p < 2; p++)
            for (int q = 0; q < 2; q++) {
                int r = p ^ q;
                if (!c.pv[p][q]) { rslack[p][q] = F_ORD2 ? 30 : 15; continue; }
                int sl = max(0, c.pb[p][q] - (L[0][p] + L[1][q] + L[2][r] + L[3][r]));
                if (F_ORD2) {
                    int rem = 2 * sl;
                    if (F_KR) {
                        int rl = fast_loss_box(s, AL0 & Pa[p] & ~so0, AL0 & Pa[q] & ~so1, P[r]);
                        if (rl > 0) rem = max(0, rem - rl);
                    }
                    rslack[p][q] = min(30, rem);
                } else {
                    rslack[p][q] = sl;
                }
            }

        int best = -1;
        bool kr0; int tek = F_ORD3 ? tekushij(s, c, kr0) : -1;
        int sl_base = F_ORD2 ? 30 : 15;
        for (int y = 0; y < n; y++) {
            if ((so1 >> y) & 1) continue;
            AMask U = AL0 & ~(so0 | sh_a(s.o, 2, y, n) | sh_a(s.o, 3, y, n));
            if (!U) continue;
            AMask a = sf0, b = ((sf1 >> y) & 1) ? AL0 : (AMask)0;
            AMask d = sh_a(s.f, 2, y, n), e = sh_a(s.f, 3, y, n);
            int yq = y & 1;
            int B = abs(y - 2 * k);
            for (AMask z = U; z; z &= z - 1) {
                int x = tz_m(z);
                int q = ((a >> x) & 1) + ((b >> x) & 1) + ((d >> x) & 1) + ((e >> x) & 1);
                int sl = rslack[x & 1][yq];
                int A = abs(x - 2 * k);
                int v = q * 1000000 + (sl_base - sl) * 10000 + max(A, B) * 64 + min(A, B);
                if (tek >= 0 && ((x & 1) * 2 + yq) != tek) continue;
                if (v > best) { best = v; X = x; Y = y; }
            }
        }
        return best >= 0;
    }

    struct Pl {
        const Solver* S;
        St s; Case c; int w;
        Mask h[4], fb[64];
        int cn[4][2], r[2][2];
        vector<pair<int, int>> q;

        void rec() {
            int n = S->n, k = S->k;
            for (int y = 0; y < n; y++)
                for (int x = 0; x < n; x++) {
                    bool ok = false;
                    for (auto& z : q)
                        if (z.first == x || z.second == y ||
                            x - y == z.first - z.second || x + y == z.first + z.second) { ok = true; break; }
                    if (!ok) { fprintf(stderr, "ОШИБКА: не накрыто\n"); exit(1); }
                }
            set<int> a, b;
            for (auto& z : q) { a.insert(z.first); b.insert(z.second); }
            int fa[2] = {2 * k + 1, 2 * k}, fb2[2] = {2 * k + 1, 2 * k};
            for (int x : a) fa[x & 1]--;
            for (int y : b) fb2[y & 1]--;
            bool O = (!fa[0] || !fa[1]) && (!fb2[0] || !fb2[1]);
            const_cast<Solver*>(S)->all += w;
            if (!O) const_cast<Solver*>(S)->viol += w;
            string t = O ? "O" : "N";
            t += " " + to_string(w) + " |";
            for (auto& z : q) t += " " + to_string(z.first - 2 * k) + "," + to_string(z.second - 2 * k);
            lock_guard<mutex> g(const_cast<Solver*>(S)->mx);
            const_cast<Solver*>(S)->found.push_back(t);
        }

        void go(int left) {
            for (int f = 0; f < 4; f++)
                for (int p = 0; p < 2; p++)
                    if (pc_m(h[f] & S->P[p]) > cn[f][p]) return;
            if (!left) { rec(); return; }
            int n = S->n;
            vector<pair<int, int>> C;
            bool have = false;
            size_t bs = 1e9;
            auto okc = [&](int x, int y) {
                return !((s.f[0] >> x) & 1) && !((s.f[1] >> y) & 1) &&
                       !((s.f[2] >> (x - y + n - 1)) & 1) && !((s.f[3] >> (x + y)) & 1) &&
                       !((fb[y] >> x) & 1) && r[x & 1][y & 1] > 0;
            };
            for (int f = 0; f < 4; f++) {
                for (Mask z = h[f]; z; z &= z - 1) {
                    int l = tz_m(z);
                    vector<pair<int, int>> T;
                    for (int i = 0; i < n; i++) {
                        int x, y;
                        if (f == 0) { x = l; y = i; }
                        else if (f == 1) { x = i; y = l; }
                        else if (f == 2) { x = i; y = x + n - 1 - l; }
                        else { x = i; y = l - x; }
                        if (y < 0 || y >= n) continue;
                        if (okc(x, y)) T.push_back({x, y});
                    }
                    if (T.size() < bs) { bs = T.size(); C = T; have = true; }
                    if (!bs) return;
                }
            }
            if (!have)
                for (int y = 0; y < n; y++)
                    for (int x = 0; x < n; x++)
                        if (okc(x, y)) C.push_back({x, y});
            vector<pair<int, int>> done;
            for (auto& z : C) {
                int x = z.first, y = z.second;
                int l[4] = {x, y, x - y + n - 1, x + y};
                Mask sv[4];
                for (int f = 0; f < 4; f++) {
                    sv[f] = h[f];
                    h[f] &= ~bit(l[f]);
                    cn[f][l[f] & 1]--;
                }
                r[x & 1][y & 1]--;
                fb[y] |= bit(x);
                q.push_back(z);
                go(left - 1);
                q.pop_back();
                r[x & 1][y & 1]++;
                for (int f = 0; f < 4; f++) {
                    h[f] = sv[f];
                    cn[f][l[f] & 1]++;
                }
                done.push_back(z);
            }
            for (auto& z : done) fb[z.second] &= ~bit(z.first);
        }
    };

    struct Job { St s; int c, w; };

    void dfs(St s, int ci, int w, int dep, vector<Job>* out_jobs, ll& loc_n, ll& loc_l) {
        if ((++loc_n & 4095) == 0) {
            nodes.fetch_add(4096, memory_order_relaxed);
            c_nodes[ci].fetch_add(4096, memory_order_relaxed);
            loc_n -= 4096;
        }
        const Case& c = cs[ci];
        if (!prop(s, c)) return;
        int x, y;
        if (!pick(s, c, x, y)) {
            loc_l++;
            if (F_NP) {
                string t = "L";
                for (int f = 0; f < 4; f++) {
                    t += " ";
                    for (int i = 0; i < NL[f]; i++)
                        t += ((s.o[f] >> i) & 1) ? '#' : ((s.f[f] >> i) & 1) ? '.' : '?';
                }
                t += " " + to_string(w);
                lock_guard<mutex> g(mx);
                found.push_back(t);
                return;
            }
            Pl p;
            p.S = this; p.s = s; p.c = c; p.w = w;
            memset(p.fb, 0, sizeof p.fb);
            for (int f = 0; f < 4; f++) {
                p.h[f] = s.o[f];
                for (int e = 0; e < 2; e++) p.cn[f][e] = c.c[f][e];
            }
            memcpy(p.r, c.nn, sizeof p.r);
            p.go(m);
            return;
        }
        if (dep == 0) {
            out_jobs->push_back({s, ci, w});
            return;
        }
        if (F_EX) {
            int bf = -1, bl = 0, bv = -1;
            bool kr3 = false; int tek3 = F_ORD3 ? tekushij(s, c, kr3) : -1;
            if (!F_ORD3 || kr3) {
            int dyn_rem[2][2] = {{30, 30}, {30, 30}};
            if (F_ORD2) {
                int Lx[4][2];
                for (int f = 0; f < 4; f++)
                    for (int p = 0; p < 2; p++)
                        Lx[f][p] = max(0, c.c[f][p] - pc_m(ALP[f][p] & ~s.f[f]));
                for (int p = 0; p < 2; p++)
                    for (int q = 0; q < 2; q++) {
                        if (!c.pv[p][q]) continue;
                        int r = p ^ q;
                        int rem = 2 * max(0, c.pb[p][q] - (Lx[0][p] + Lx[1][q] + Lx[2][r] + Lx[3][r]));
                        if (F_KR) {
                            int rl = fast_loss_box(s, AL0 & Pa[p] & ~(AMask)s.o[0], AL0 & Pa[q] & ~(AMask)s.o[1], P[r]);
                            if (rl > 0) rem = max(0, rem - rl);
                        }
                        dyn_rem[p][q] = min(30, rem);
                    }
            }
            for (int f = 0; f < 2; f++) {
                AMask sof = (AMask)s.o[f], sff = (AMask)s.f[f];
                for (int p = 0; p < 2; p++) {
                    if (F_ORD3 && (f == 0 ? tek3 >> 1 : tek3 & 1) != p) continue;
                    AMask z = AL0 & Pa[p] & ~sof;
                    if (!z) continue;
                    int a = tz_m(z), b = msb_m(z);
                    int bonus = 0;
                    if (F_ORD2) {
                        int min_r = 30;
                        for (int e = 0; e < 2; e++) {
                            int P1 = (f == 0 ? p : e), Q1 = (f == 0 ? e : p);
                            if (c.pv[P1][Q1]) min_r = min(min_r, dyn_rem[P1][Q1]);
                        }
                        bonus = (30 - min_r) * 1000;
                    } else if (F_ORD) {
                        int min_pb = 99;
                        for (int e = 0; e < 2; e++) {
                            int P1 = (f == 0 ? p : e), Q1 = (f == 0 ? e : p);
                            if (c.pv[P1][Q1]) min_pb = min(min_pb, c.pb[P1][Q1]);
                        }
                        if (min_pb <= 1) bonus = (2 - min_pb) * 1000;
                    }
                    for (int i : {a, b}) {
                        if (!((sff >> i) & 1)) {
                            int sc = bonus + abs(i - 2 * k);
                            if (sc > bv) { bv = sc; bf = f; bl = i; }
                        }
                    }
                }
            }
            if (bf >= 0) {
                if (F_SYM2) {
                    int mr = n - 1 - bl;
                    if (bl != mr) {
                        AMask so0 = (AMask)s.o[0], sf0 = (AMask)s.f[0], so1 = (AMask)s.o[1], sf1 = (AMask)s.f[1];
                        bool sx = (so0 == rev_n_m(so0, n)) && (sf0 == rev_n_m(sf0, n)) &&
                                  (s.o[2] == rev_n_m(s.o[3], NL[2])) && (s.f[2] == rev_n_m(s.f[3], NL[2]));
                        bool sy = (so1 == rev_n_m(so1, n)) && (sf1 == rev_n_m(sf1, n)) &&
                                  (s.o[2] == s.o[3]) && (s.f[2] == s.f[3]);
                        // Full D_4 6-way canonical split when B==C and state is D_4-symmetric!
                        if (c.sym_xy && sx && sy && s.o[0] == s.o[1] && s.f[0] == s.f[1]) {
                            Mask b1 = bit(bl), b2 = bit(mr), b12 = b1 | b2;
                            // 6 canonical pairs (col_pair, row_pair): (oo,oo,1), (ff,ff,1), (of,of,4), (oo,ff,2), (oo,of,4), (ff,of,4)
                            St t = s; t.f[0] |= b12; t.f[1] |= b12; dfs(t, ci, w, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.o[0] |= b12; t.o[1] |= b12; dfs(t, ci, w, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.o[0] |= b1; t.f[0] |= b2; t.o[1] |= b1; t.f[1] |= b2; dfs(t, ci, w * 4, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.o[0] |= b12; t.f[1] |= b12; dfs(t, ci, w * 2, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.o[0] |= b12; t.o[1] |= b1; t.f[1] |= b2; dfs(t, ci, w * 4, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.f[0] |= b12; t.o[1] |= b1; t.f[1] |= b2; dfs(t, ci, w * 4, dep - 1, out_jobs, loc_n, loc_l);
                            return;
                        }
                        if ((bf == 0 && sx) || (bf == 1 && sy)) {
                            Mask b1 = bit(bl), b2 = bit(mr), b12 = b1 | b2;
                            St t = s; t.f[bf] |= b12; dfs(t, ci, w, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.o[bf] |= b12; dfs(t, ci, w, dep - 1, out_jobs, loc_n, loc_l);
                            t = s; t.o[bf] |= b1; t.f[bf] |= b2; dfs(t, ci, w * 2, dep - 1, out_jobs, loc_n, loc_l);
                            return;
                        }
                    }
                }
                St t = s;
                t.f[bf] |= bit(bl);
                dfs(t, ci, w, dep - 1, out_jobs, loc_n, loc_l);
                s.o[bf] |= bit(bl);
                dfs(s, ci, w, dep - 1, out_jobs, loc_n, loc_l);
                return;
            }
            }
        }
        int l[4] = {x, y, x - y + n - 1, x + y};
        int ord[4] = {0, 1, 2, 3};
        if (F_ORD) {
            // Order candidate lines by fewest remaining allowed occupied lines (tightest quota first)
            int rem_q[4];
            for (int f = 0; f < 4; f++) {
                int p = l[f] & 1;
                rem_q[f] = c.c[f][p] - pc_m(s.o[f] & ALP[f][p]);
            }
            sort(ord, ord + 4, [&](int a, int b) { return rem_q[a] < rem_q[b]; });
        }
        for (int idx = 0; idx < 4; idx++) {
            int f = ord[idx];
            Mask b = bit(l[f]);
            if (s.f[f] & b) continue;
            St t = s;
            t.o[f] |= b;
            dfs(t, ci, w, dep - 1, out_jobs, loc_n, loc_l);
            s.f[f] |= b;
        }
    }

    void init_board(int n_, int md_) {
        n = n_; md = md_;
        k = (n - 1) / 4; m = 2 * k + 1;
        NL[0] = NL[1] = n; NL[2] = NL[3] = 2 * n - 1;
        init_ctab(2 * k + 10);
        P[0] = make_even_mask((Mask)0);
        P[1] = ~P[0];
        for (int f = 0; f < 4; f++) {
            AL[f] = ((Mask)1 << NL[f]) - 1;
            ALP[f][0] = AL[f] & P[0];
            ALP[f][1] = AL[f] & P[1];
            int h = NL[f] / 2;
            for (int i = 0; i < NL[f]; i++) {
                sq[f][i] = (i - h) * (i - h);
                crd_bc[f][i] = i - h;
                crd[f][i] = (f == 2) ? -(i - h) : (i - h);
            }
        }
        AL0 = (AMask)AL[0];
        Pa[0] = (AMask)P[0];
        Pa[1] = (AMask)P[1];
        for (int r = 0; r < 4; r++) {
            M4[r] = 0;
            for (int i = r; i < NL[2]; i += 4) M4[r] |= bit(i);
            M4a[r] = (AMask)(M4[r] & AL[0]);
        }
        cs.clear();
        for (int A = 0; A <= m; A++)
            for (int B = 0; A + B <= m; B++)
                for (int C = 0; A + B + C <= m; C++) {
                    int D = m - A - B - C;
                    if (B < C) continue;
                    Case c;
                    c.nn[0][0] = A; c.nn[0][1] = B; c.nn[1][0] = C; c.nn[1][1] = D;
                    c.w = B > C ? 2 : 1;
                    c.sym_xy = (B == C);
                    c.c[0][0] = A + B; c.c[0][1] = C + D;
                    c.c[1][0] = A + C; c.c[1][1] = B + D;
                    for (int f = 2; f < 4; f++) { c.c[f][0] = A + D; c.c[f][1] = B + C; }
                    bool ok = true;
                    for (int p = 0; p < 2; p++) {
                        c.ap[p] = (p ? 2 * k : 2 * k + 1) - c.c[0][p];
                        c.bq[p] = (p ? 2 * k : 2 * k + 1) - c.c[1][p];
                    }
                    for (int p = 0; p < 2; p++)
                        for (int q = 0; q < 2; q++) {
                            c.pv[p][q] = (md == 1) || (c.ap[p] >= 1 && c.bq[q] >= 1);
                            c.pb[p][q] = 2 * c.c[2][p ^ q] + 2 - c.ap[p] - c.bq[q];
                            if (c.pv[p][q] && c.pb[p][q] < 0) ok = false;
                            // INT0 root filter: when pb[p][q] == 0, C_{cd, cd}(ap - 1) MUST be 0!
                            if (ok && F_INT0 && c.pv[p][q] && c.pb[p][q] == 0) {
                                int cd = c.c[2][p ^ q];
                                if (!is_C_zero(cd, cd, c.ap[p] - 1)) ok = false;
                            }
                        }
                    if (ok) cs.push_back(c);
                }
    }

    // Verification helper 1: test prop() on every pattern in an uzory text stream (stdin or file)
    int verify_uzory(const string& path) {
        ifstream in(path);
        if (!in) { fprintf(stderr, "Cannot open %s\n", path.c_str()); return 2; }
        string line;
        ll total = 0, complete = 0, rejected = 0;
        while (getline(in, line)) {
            if (line.empty() || line[0] != 'L') continue;
            istringstream iss(line);
            string tag, s0, s1, s2, s3;
            iss >> tag >> s0 >> s1 >> s2 >> s3;
            if ((int)s0.size() != n) continue;
            St s; memset(&s, 0, sizeof s);
            string ss[4] = {s0, s1, s2, s3};
            bool has_q = false;
            for (int f = 0; f < 4; f++) {
                for (int i = 0; i < NL[f]; i++) {
                    if (ss[f][i] == '#') s.o[f] |= bit(i);
                    else if (ss[f][i] == '.') s.f[f] |= bit(i);
                    else has_q = true;
                }
            }
            total++;
            if (!has_q) complete++;
            bool any_case = false;
            for (const auto& c : cs) {
                St t = s;
                if (prop(t, c)) { any_case = true; break; }
            }
            if (!any_case) {
                rejected++;
                if (rejected <= 5) fprintf(stderr, "FALSE REJECT uzory line %lld: %s\n", total, line.c_str());
            }
        }
        fprintf(stderr, "VERIFY_UZORY %s (n=%d): total=%lld (complete=%lld), false_reject=%lld\n",
                path.c_str(), n, total, complete, rejected);
        return rejected == 0 ? 0 : 1;
    }

    // Verification helper 2: test prop() on every placement in rasstanovki_N.txt
    int verify_placements(const string& path) {
        ifstream in(path);
        if (!in) { fprintf(stderr, "Cannot open %s\n", path.c_str()); return 2; }
        string line;
        ll total = 0, rejected = 0;
        while (getline(in, line)) {
            if (line.empty() || (line[0] != 'N' && line[0] != 'O')) continue;
            if (md == 1 && line[0] != 'N') continue;
            auto bar = line.find('|');
            if (bar == string::npos) continue;
            istringstream iss(line.substr(bar + 1));
            St s; memset(&s, 0, sizeof s);
            int cnt_q[2][2] = {{0, 0}, {0, 0}};
            string tok;
            while (iss >> tok) {
                auto comma = tok.find(',');
                int x = stoi(tok.substr(0, comma)) + 2 * k;
                int y = stoi(tok.substr(comma + 1)) + 2 * k;
                s.o[0] |= bit(x); s.o[1] |= bit(y);
                s.o[2] |= bit(x - y + n - 1); s.o[3] |= bit(x + y);
                cnt_q[x & 1][y & 1]++;
            }
            for (int f = 0; f < 4; f++) s.f[f] = AL[f] & ~s.o[f];
            // Normalize B >= C by transposing if needed
            if (cnt_q[0][1] < cnt_q[1][0]) {
                St s2; memset(&s2, 0, sizeof s2);
                s2.o[0] = s.o[1]; s2.f[0] = s.f[1];
                s2.o[1] = s.o[0]; s2.f[1] = s.f[0];
                s2.o[3] = s.o[3]; s2.f[3] = s.f[3];
                s2.o[2] = rev_n_m(s.o[2], NL[2]); s2.f[2] = rev_n_m(s.f[2], NL[2]);
                s = s2;
                swap(cnt_q[0][1], cnt_q[1][0]);
            }
            total++;
            bool ok = false;
            for (const auto& c : cs) {
                if (c.nn[0][0] == cnt_q[0][0] && c.nn[0][1] == cnt_q[0][1] &&
                    c.nn[1][0] == cnt_q[1][0] && c.nn[1][1] == cnt_q[1][1]) {
                    // Test BOTH full state AND several partial masks (keeping only random subsets of clues)!
                    St t = s;
                    if (!prop(t, c)) { ok = false; break; }
                    // Also test partial states (only cols+rows known, only extreme lines known)
                    St p1; memset(&p1, 0, sizeof p1);
                    p1.o[0] = s.o[0]; p1.f[0] = s.f[0]; p1.o[1] = s.o[1]; p1.f[1] = s.f[1];
                    if (!prop(p1, c)) { ok = false; break; }
                    St p2; memset(&p2, 0, sizeof p2);
                    for (int f = 0; f < 2; f++)
                        for (int par = 0; par < 2; par++) {
                            Mask A = s.f[f] & P[par];
                            if (A) {
                                int a1 = tz_m(A), a2 = msb_m(A);
                                p2.f[f] |= bit(a1) | bit(a2);
                                // Lines strictly outside [a1, a2] of same parity are occupied
                                Mask out = ALP[f][par] & ~(((bit(a2) << 1) - 1) & ~(bit(a1) - 1));
                                p2.o[f] |= out;
                            }
                        }
                    if (!prop(p2, c)) { ok = false; break; }
                    ok = true;
                    break;
                }
            }
            if (!ok) {
                rejected++;
                fprintf(stderr, "FALSE REJECT placement %lld: %s\n", total, line.c_str());
            }
        }
        fprintf(stderr, "VERIFY_PL %s (n=%d, md=%d): total=%lld, false_reject=%lld\n",
                path.c_str(), n, md, total, rejected);
        return rejected == 0 ? 0 : 1;
    }

    int run_search(int T, int dp) {
        // Generate root jobs (respecting D_4 symmetries)
        struct RootSeed { St s; int ci, w; };
        vector<RootSeed> seeds;
        for (int i = 0; i < (int)cs.size(); i++) {
            for (int A = 0; A < 3; A++) {
                for (int B = 0; B < 3; B++) {
                    // When B == C (sym_xy) and F_SYM: transpose swaps A <-> B!
                    if (F_SYM && cs[i].sym_xy && A > B) continue;
                    St s; memset(&s, 0, sizeof s);
                    int w = cs[i].w;
                    if (F_SYM && cs[i].sym_xy && A < B) w *= 2;
                    Mask l = bit(0), r = bit(n - 1);
                    if (A == 0) s.o[0] = l | r;
                    else if (A == 1) s.f[0] = l | r;
                    else { s.o[0] = l; s.f[0] = r; w *= 2; }
                    if (B == 0) s.o[1] = l | r;
                    else if (B == 1) s.f[1] = l | r;
                    else { s.o[1] = l; s.f[1] = r; w *= 2; }
                    seeds.push_back({s, i, w});
                }
            }
        }

        for (int i = 0; i < 64; i++) { c_nodes[i].store(0); c_leaves[i].store(0); }

        // If GEN_BASE=1, generate root job list J using baseline flags so J[0..vsego-1] is bit-for-bit identical!
        int sv_fp = F_FAST_PROP, sv_sp = F_SPAN, sv_sp2 = F_SPAN2, sv_m4 = F_MOD4, sv_qp2 = F_QPROP2, sv_ie = F_INT_EXT, sv_o2 = F_ORD2, sv_pe = F_PEEL_EX;
        if (F_GEN_BASE) {
            F_FAST_PROP = F_SPAN = F_SPAN2 = F_MOD4 = F_QPROP2 = F_INT_EXT = F_ORD2 = F_PEEL_EX = 0;
        }
        vector<Job> J;
        {
            atomic<size_t> ni{0};
            vector<thread> tg;
            vector<vector<Job>> R(seeds.size());
            for (int q = 0; q < T; q++) {
                tg.emplace_back([&] {
                    for (size_t j; (j = ni++) < seeds.size();) {
                        ll ln = 0, llv = 0;
                        dfs(seeds[j].s, seeds[j].ci, seeds[j].w, dp, &R[j], ln, llv);
                        nodes.fetch_add(ln, memory_order_relaxed);
                        c_nodes[seeds[j].ci].fetch_add(ln, memory_order_relaxed);
                        leaves.fetch_add(llv, memory_order_relaxed);
                        c_leaves[seeds[j].ci].fetch_add(llv, memory_order_relaxed);
                    }
                });
            }
            for (auto& t : tg) t.join();
            for (auto& r : R) J.insert(J.end(), r.begin(), r.end());
        }
        if (F_GEN_BASE) {
            F_FAST_PROP = sv_fp; F_SPAN = sv_sp; F_SPAN2 = sv_sp2; F_MOD4 = sv_m4; F_QPROP2 = sv_qp2;
            F_INT_EXT = sv_ie; F_ORD2 = sv_o2; F_PEEL_EX = sv_pe;
        }

        mt19937 g(1);
        shuffle(J.begin(), J.end(), g);
        size_t vsego = J.size();
        size_t start_idx = (size_t)max(0, env_int("START", 0));
        size_t end_idx = (size_t)min((int)vsego, env_int("END", (int)vsego));
        ll n0 = nodes.load();
        double SEC = env_dbl("SEC", 1e18);
        const char* log_path = getenv("LOG");
        FILE* lf = log_path ? fopen(log_path, "a") : nullptr;

        auto logmsg = [&](const string& msg) {
            fprintf(stderr, "%s", msg.c_str());
            if (lf) { fprintf(lf, "%s", msg.c_str()); fflush(lf); }
        };

        {
            char buf[400];
            snprintf(buf, sizeof buf,
                     "n=%d md=%d T=%d dp=%d exp[HYB=%d FP=%d SPAN=%d SPAN2=%d MOD4=%d QP2=%d INTEXT=%d ORD2=%d PEELEX=%d GENB=%d] случаев %zu, частей %zu (диапазон [%zu, %zu))\n",
                     n, md, T, dp, F_HYBRID, F_FAST_PROP, F_SPAN, F_SPAN2, F_MOD4, F_QPROP2, F_INT_EXT, F_ORD2, F_PEEL_EX, F_GEN_BASE,
                     cs.size(), vsego, start_idx, end_idx);
            logmsg(buf);
        }

        atomic<size_t> nx{start_idx};
        atomic<size_t> gotovo{0};
        size_t target = end_idx > start_idx ? end_idx - start_idx : 0;
        auto t0 = chrono::steady_clock::now();
        auto sec = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
        atomic<bool> fin{false};

        vector<thread> th;
        for (int i = 0; i < T; i++) {
            th.emplace_back([&] {
                for (size_t j; sec() < SEC && (j = nx++) < end_idx;) {
                    ll ln = 0, llv = 0;
                    dfs(J[j].s, J[j].c, J[j].w, 1000000, nullptr, ln, llv);
                    nodes.fetch_add(ln, memory_order_relaxed);
                    c_nodes[J[j].c].fetch_add(ln, memory_order_relaxed);
                    leaves.fetch_add(llv, memory_order_relaxed);
                    c_leaves[J[j].c].fetch_add(llv, memory_order_relaxed);
                    gotovo.fetch_add(1, memory_order_relaxed);
                }
            });
        }
        thread lg([&] {
            int tick = 0;
            while (!fin) {
                this_thread::sleep_for(chrono::milliseconds(200));
                if (++tick % 75 == 0) { // every 15s
                    char buf[256];
                    snprintf(buf, sizeof buf,
                             "%.1f с: частей %zu из %zu, узлов %lld, концов %lld, расстановок %lld, нарушителей %lld\n",
                             sec(), gotovo.load(), target, nodes.load(), leaves.load(), all.load(), viol.load());
                    logmsg(buf);
                }
            }
        });
        for (auto& t : th) t.join();
        fin = true;
        lg.join();

        sort(found.begin(), found.end());
        for (auto& z : found) puts(z.c_str());

        if (gotovo < target) {
            char buf[256];
            double el = sec();
            snprintf(buf, sizeof buf,
                     "ПРОБА: частей %zu из %zu за %.2f с; прогноз полного счёта: узлов %.3g, времени %.1f с\n",
                     gotovo.load(), target, el,
                     gotovo.load() ? (double)(nodes.load() - n0) * target / gotovo.load() : 0.0,
                     gotovo.load() ? el * target / gotovo.load() : 0.0);
            logmsg(buf);
        } else {
            char buf[256];
            snprintf(buf, sizeof buf,
                     "ГОТОВО [%zu, %zu): все %zu из %zu частей закрыты! n=%d режим %d: расстановок %lld, нарушителей %lld; записано %zu, узлов %lld, концов %lld, %.2f с\n",
                     start_idx, end_idx, gotovo.load(), target, n, md, all.load(), viol.load(),
                     found.size(), nodes.load(), leaves.load(), sec());
            logmsg(buf);
        }
        if (env_int("STAT", 0)) {
            for (size_t i = 0; i < cs.size(); i++) {
                const auto& c = cs[i];
                fprintf(stderr, "  case %2zu (%d,%d,%d,%d) pb=(%d,%d,%d,%d): nodes=%12lld leaves=%8lld\n",
                        i, c.nn[0][0], c.nn[0][1], c.nn[1][0], c.nn[1][1],
                        c.pb[0][0], c.pb[1][1], c.pb[0][1], c.pb[1][0],
                        c_nodes[i].load(), c_leaves[i].load());
            }
        }
        if (lf) fclose(lf);
        return 0;
    }
};

int main(int argc, char** argv) {
    if (argc < 4) {
        fprintf(stderr, "Usage: %s n mode threads [depth]\n", argv[0]);
        return 1;
    }
    int n = atoi(argv[1]);
    int md = atoi(argv[2]);
    int T = atoi(argv[3]);
    int dp = argc > 4 ? atoi(argv[4]) : 5;
    if (n % 4 != 1 || n < 5 || n > 61 || (md == 1 && n < 17)) {
        fprintf(stderr, "n = 4k+1 in [5, 61], mode 1 requires n >= 17\n");
        return 1;
    }
    F_INT0 = env_int("INT0", 1);
    F_ZSL = env_int("ZSL", 1);
    F_PEEL = env_int("PEEL", 0);
    F_IPEEL = env_int("IPEEL", 1);
    F_QPROP = env_int("QPROP", 1);
    F_INT12 = env_int("INT12", 1);
    F_PAR2 = env_int("PAR2", 1);
    F_SYM = env_int("SYM", 1);
    F_SYM2 = env_int("SYM2", 1);
    F_ORD = env_int("ORD", 1);
    F_EX = env_int("EX", 1);
    F_KR = env_int("KR", 1);
    F_NP = env_int("NP", 0);
    F_NM = env_int("NM", 0);
    F_HYBRID = env_int("HYBRID", 1);
    F_FAST_PROP = env_int("FAST_PROP", 1);
    F_SPAN = env_int("SPAN", 0);
    F_SPAN2 = env_int("SPAN2", 1);
    F_MOD4 = env_int("MOD4", 0);
    F_QPROP2 = env_int("QPROP2", 0);
    F_INT_EXT = env_int("INT_EXT", 0);
    F_ORD2 = env_int("ORD2", 1);
    F_PEEL_EX = env_int("PEEL_EX", 0);
    F_GEN_BASE = env_int("GEN_BASE", 0);
    F_SIMM = env_int("SIMM", 0);
    F_ORD3 = env_int("ORD3", 1);

    const char* vu = getenv("VERIFY_UZORY");
    const char* vp = getenv("VERIFY_PL");

    auto dispatch = [&](auto& sol) -> int {
        sol.init_board(n, md);
        if (vu) return sol.verify_uzory(vu);
        if (vp) return sol.verify_placements(vp);
        return sol.run_search(T, dp);
    };

    if (2 * n - 1 <= 63) {
        Solver<u64, u64> sol;
        return dispatch(sol);
    } else if (F_HYBRID) {
        Solver<u64, u128> sol;
        return dispatch(sol);
    } else {
        Solver<u128, u128> sol;
        return dispatch(sol);
    }
}

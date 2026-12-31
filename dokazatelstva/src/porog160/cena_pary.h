// Оценка пары строк Z (porog160.md, раздел 3). Формулы и код взяты из src/porog320/derevo.cpp: леммы 1-3 и H, граница расстояний 0,0107n.
// max_Z(k, R, p, q, d1, d2): наибольшее Z для строк с номерами p < q по расстояниям от d1 до d2 (d2 < 0: до бесконечности), R потери нижней строки.
// LP = 8 - sigma.
#define DAL 0.0107
#include <climits>
#include <array>
#include <set>
#include <map>
#include <tuple>
#include <bits/stdc++.h>
using namespace std;


int LP = 0;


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
double perel(const Otkl& o, double d, double p, bool C) { static const double PM = getenv("PM") ? atof(getenv("PM")) : 1; return PM * novW(d, p); } // PM: во сколько раз умножить перелив (проба)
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


// karta4.cpp: Improved GPU+CPU three-stage search based on karta3.cpp. Written by Gemini (26 December 2026).
// Key general improvements:
// 1. Compact <32 KB LDS layout (2 WG/CU on RDNA2 up to H=162) + compact active Stage-2 dispatch.
// 2. Soft `may` penalty (+1500) in Stage 1 only (keeps swap graph connected on tight/even splits; hard `may` in Stage 2).
// 3. Geometric midpoint split center 0.502*(min+max) and smooth adaptive pool width from base.spread.
// 4. Equilibrium Stage-2 multiplier scaling (gsc2=0.35), deeper budget (400k), spread priority queue, quartile-weighted allocation.
// 5. Live-adaptive Stage-2 policy & GPU batching + idle-CPU AVX2 Stage-2 helpers (up to 2 threads).
// 6. Exact Ostatok(r2) pre-check, in_end deduplication, and multi-temperature Stage-2b endings.
#define RG_KIND static thread_local
#define main peel_main
#include "chasti_peel.cpp"
#undef main
#include "ostatok.h"
#include "otsev.h"
#ifdef CUDA
#include "karta_cuda.h"
#else
#include "karta_shader.h"
#endif
#include <atomic>
#include <condition_variable>
#include <cstring>
#include <deque>
#include <memory>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_set>
#include <unistd.h>
#include <malloc.h>


struct Key128{ uint64_t a,b; bool operator==(const Key128&o)const{ return a==o.a&&b==o.b; } };
struct Key128H{ size_t operator()(const Key128&x)const{ return (size_t)(x.a^(x.b*0x9e3779b97f4a7c15ull)); } };
#ifdef __AVX2__
static inline __m256 fast_exp_avx2(__m256 x){
  x = _mm256_max_ps(_mm256_set1_ps(-87.f), _mm256_min_ps(_mm256_set1_ps(88.f), x));
  const __m256 log2e = _mm256_set1_ps(1.4426950408889634f);
  const __m256 ln2_hi = _mm256_set1_ps(0.693145751953125f);
  const __m256 ln2_lo = _mm256_set1_ps(1.428606765330187e-6f);
  const __m256 k = _mm256_round_ps(_mm256_mul_ps(x, log2e), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
  const __m256 r = _mm256_fnmadd_ps(k, ln2_lo, _mm256_fnmadd_ps(k, ln2_hi, x));
  __m256 p = _mm256_set1_ps(1.3888889e-3f);
  p = _mm256_fmadd_ps(p, r, _mm256_set1_ps(8.3333333e-3f));
  p = _mm256_fmadd_ps(p, r, _mm256_set1_ps(4.1666667e-2f));
  p = _mm256_fmadd_ps(p, r, _mm256_set1_ps(1.6666667e-1f));
  p = _mm256_fmadd_ps(p, r, _mm256_set1_ps(5.0000000e-1f));
  p = _mm256_fmadd_ps(p, r, _mm256_set1_ps(1.0f));
  p = _mm256_fmadd_ps(p, r, _mm256_set1_ps(1.0f));
  const __m256i ki = _mm256_slli_epi32(_mm256_add_epi32(_mm256_cvtps_epi32(k), _mm256_set1_epi32(127)), 23);
  return _mm256_mul_ps(p, _mm256_castsi256_ps(ki));
}
static inline __m256 fast_softplus_avx2(__m256 y){
  const __m256 zero = _mm256_setzero_ps();
  const __m256 absmask = _mm256_castsi256_ps(_mm256_set1_epi32(0x7fffffff));
  const __m256 ay = _mm256_and_ps(y, absmask);
  const __m256 u = fast_exp_avx2(_mm256_sub_ps(zero, _mm256_min_ps(ay, _mm256_set1_ps(20.f))));
  const __m256 w = _mm256_div_ps(u, _mm256_add_ps(_mm256_set1_ps(2.f), u));
  const __m256 w2 = _mm256_mul_ps(w, w);
  __m256 lp = _mm256_set1_ps(1.f/9.f);
  lp = _mm256_fmadd_ps(lp, w2, _mm256_set1_ps(1.f/7.f));
  lp = _mm256_fmadd_ps(lp, w2, _mm256_set1_ps(1.f/5.f));
  lp = _mm256_fmadd_ps(lp, w2, _mm256_set1_ps(1.f/3.f));
  lp = _mm256_fmadd_ps(lp, w2, _mm256_set1_ps(1.f));
  return _mm256_fmadd_ps(_mm256_add_ps(w, w), lp, _mm256_max_ps(y, zero));
}
static inline float hsum256_ps(__m256 v){
  __m128 u = _mm_add_ps(_mm256_castps256_ps128(v), _mm256_extractf128_ps(v, 1));
  u = _mm_hadd_ps(u, u); u = _mm_hadd_ps(u, u);
  return _mm_cvtss_f32(u);
}
#endif
static inline double fast_otsev_constant(const Otsev& O, const vector<float>& x){
  const float* X = x.data();
  const uint16_t *a = O.ei.data(), *b = O.ej.data(), *c = O.es.data(), *d = O.ed.data();
  const int E = O.E;
  double F = 0.0;
#ifdef __AVX2__
  __m256 acc = _mm256_setzero_ps();
  int e = 0;
  for(; e + 7 < E; e += 8){
    float tmp[8];
    for(int q=0;q<8;q++) tmp[q] = X[a[e+q]] + X[b[e+q]] + X[c[e+q]] + X[d[e+q]];
    acc = _mm256_add_ps(acc, fast_softplus_avx2(_mm256_loadu_ps(tmp)));
    if((e & 4095) == 0){ F += hsum256_ps(acc); acc = _mm256_setzero_ps(); }
  }
  F += hsum256_ps(acc);
  for(; e < E; e++){
    const float z = X[a[e]] + X[b[e]] + X[c[e]] + X[d[e]], t = min(z, 30.f);
    F += logf(1.f + expf(t)) + (z - t);
  }
#else
  for(int e = 0; e < E; e++){
    const float z = X[a[e]] + X[b[e]] + X[c[e]] + X[d[e]], t = min(z, 30.f);
    F += logf(1.f + expf(t)) + (z - t);
  }
#endif
  for(int i = 0; i < 2 * O.n; i++) F -= X[i];
  return F;
}
static inline void fast_otsev_precond(const Otsev& O, const float* q, float* o, Otsev::Work& w){
  const int n = O.n, M = O.M, E = O.E;
  w.r.assign(M + 8, 0.f); w.y.assign(M + 8, 0.f);
  float *r = w.r.data(), *y = w.y.data();
  const uint16_t *a = O.ei.data(), *b = O.ej.data(), *c = O.es.data(), *d = O.ed.data();
  const float *Di = O.Di.data(), *wt = O.wt.data();
  memcpy(r, q + n, M * sizeof(float));
  float t[4096];
  for(int i = 0; i < n; i++) t[i] = q[i] * Di[i];
  for(int e = 0; e < E; e++){
    const float v = wt[e] * t[a[e]];
    r[b[e]-n] -= v; r[c[e]-n] -= v; r[d[e]-n] -= v;
  }
  const uint16_t* tri = O.tri.data();
  const int* row = O.row.data();
#ifdef __AVX2__
  int i = 0;
  for(; i + 3 < M; i += 4){
    const uint16_t *h0 = tri + row[i], *h1 = tri + row[i+1], *h2 = tri + row[i+2], *h3 = tri + row[i+3];
    const int m0 = (i + 8) & ~7, m3 = (i + 3 + 8) & ~7;
    __m256 s0 = _mm256_setzero_ps(), s1 = s0, s2 = s0, s3 = s0;
    for(int j = 0; j < m0; j += 8){
      const __m256 rv = _mm256_loadu_ps(r + j);
      s0 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h0 + j))), rv, s0);
      s1 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h1 + j))), rv, s1);
      s2 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h2 + j))), rv, s2);
      s3 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h3 + j))), rv, s3);
    }
    if(m3 > m0){
      const __m256 rv = _mm256_loadu_ps(r + m0);
      if((((i+1)+8)&~7) > m0) s1 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h1 + m0))), rv, s1);
      if((((i+2)+8)&~7) > m0) s2 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h2 + m0))), rv, s2);
      s3 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h3 + m0))), rv, s3);
    }
    const __m256 t0 = _mm256_hadd_ps(s0, s1), t1 = _mm256_hadd_ps(s2, s3), t2 = _mm256_hadd_ps(t0, t1);
    const __m128 d4 = _mm_add_ps(_mm256_castps256_ps128(t2), _mm256_extractf128_ps(t2, 1));
    float vf[4]; _mm_storeu_ps(vf, d4);
    const __m256 v0 = _mm256_set1_ps(vf[0]), v1 = _mm256_set1_ps(vf[1]), v2 = _mm256_set1_ps(vf[2]), v3 = _mm256_set1_ps(vf[3]);
    for(int j = 0; j < m0; j += 8){
      __m256 yv = _mm256_loadu_ps(y + j);
      yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h0 + j))), v0, yv);
      yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h1 + j))), v1, yv);
      yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h2 + j))), v2, yv);
      yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h3 + j))), v3, yv);
      _mm256_storeu_ps(y + j, yv);
    }
    if(m3 > m0){
      __m256 yv = _mm256_loadu_ps(y + m0);
      if((((i+1)+8)&~7) > m0) yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h1 + m0))), v1, yv);
      if((((i+2)+8)&~7) > m0) yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h2 + m0))), v2, yv);
      yv = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h3 + m0))), v3, yv);
      _mm256_storeu_ps(y + m0, yv);
    }
  }
  for(; i < M; i++){
    const uint16_t* h = tri + row[i];
    __m256 s0 = _mm256_setzero_ps();
    const int m = i + 1;
    for(int j = 0; j < m; j += 8) s0 = _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h + j))), _mm256_loadu_ps(r + j), s0);
    const __m256 v = _mm256_set1_ps(hsum256_ps(s0));
    for(int j = 0; j < m; j += 8) _mm256_storeu_ps(y + j, _mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h + j))), v, _mm256_loadu_ps(y + j)));
  }
#else
  O.precond(q, o, w); return;
#endif
  memcpy(o + n, y, M * sizeof(float));
  for(int j = 0; j < n; j++) t[j] = q[j];
  for(int e = 0; e < E; e++) t[a[e]] -= wt[e] * (y[b[e]-n] + y[c[e]-n] + y[d[e]-n]);
  for(int j = 0; j < n; j++) o[j] = t[j] * Di[j];
}
struct WarmPt{ vector<float> x; double C; };
struct Split{ vector<float> ex; int ver=0; mutex rm; deque<vector<uint32_t>> ready; Otsev sieve;   // ready: starting pairs made in advance by the threads
  once_flag sieve_ready; mutex xpm; vector<double> xp_C; vector<float> xp_lm; int xp_stride=0; atomic<int> xcnt{0};
  mutex wm; vector<WarmPt> wpool; size_t wmade=0;
  mutex sm_seen; unordered_set<Key128,Key128H> seen_rest;
  Ostatok o; vector<int> Uh,Vh,Um,Vm,U2,V2; vector<float> g1; vector<vector<int>> nb; vector<int> want; vector<uint32_t> C; };
static inline double fast_sieve_run(Split& S, const vector<int>& rest, Otsev::Work& w, int maxit, double stop, double& outC){
  const Otsev& O = S.sieve;
  const int n = O.n, nm = O.nm, R = O.R, E = O.E;
  w.tar.assign(R, 1.f);
  for(int q = 0; q < nm; q++) w.tar[2*n + q] = (float)rest[O.ml[q]];
  const float* T = w.tar.data();
  auto bound = [&](const vector<float>& x, double C){
    const float *l = &x[2*n], *r = &T[2*n];
    float q = 0; for(int t = 0; t < nm; t++) q += l[t] * r[t];
    return C - q;
  };
  bool warm = false; w.x = O.x0; w.pure = false;
  {
    lock_guard<mutex> g(S.wm);
    double bv = bound(O.x0, O.C0); int bi = -1;
    for(size_t i = 0; i < S.wpool.size(); i++){
      const double v = bound(S.wpool[i].x, S.wpool[i].C);
      if(v < bv){ bv = v; bi = (int)i; if(v < stop) break; }
    }
    if(bi >= 0){ if(bv < stop){ w.pure = true; return bv; } w.x = S.wpool[bi].x; warm = true; }
  }
  for(auto* v : {&w.g, &w.ng, &w.nx, &w.d, &w.q}) v->resize(R);
  w.z.resize(E); w.dz.resize(E);
  if(!warm) for(int q = 0; q < nm; q++) if(!rest[O.ml[q]]) w.x[2*n + q] -= 4.f;
  w.s.clear(); w.yy.clear(); w.rho.clear();
  const uint16_t *a = O.ei.data(), *b = O.ej.data(), *c = O.es.data(), *d = O.ed.data();
  auto sums = [&](const vector<float>& x, vector<float>& z){
    const float* X = x.data(); float* o = z.data();
    for(int e = 0; e < E; e++) o[e] = X[a[e]] + X[b[e]] + X[c[e]] + X[d[e]];
  };
  auto lin = [&](const vector<float>& x){
    double F = 0; const float* X = x.data();
    for(int i = 0; i < R; i++) F += (double)X[i] * T[i];
    return F;
  };
  auto along = [&](float t){
    const float *z = w.z.data(), *v = w.dz.data();
    double F = 0.0;
#ifdef __AVX2__
    const __m256 vt = _mm256_set1_ps(t);
    __m256 acc0 = _mm256_setzero_ps(), acc1 = acc0;
    int e = 0;
    for(; e + 15 < E; e += 16){
      const __m256 y0 = _mm256_fnmadd_ps(vt, _mm256_loadu_ps(v + e), _mm256_loadu_ps(z + e));
      const __m256 y1 = _mm256_fnmadd_ps(vt, _mm256_loadu_ps(v + e + 8), _mm256_loadu_ps(z + e + 8));
      acc0 = _mm256_add_ps(acc0, fast_softplus_avx2(y0));
      acc1 = _mm256_add_ps(acc1, fast_softplus_avx2(y1));
      if((e & 2047) == 0){ F += hsum256_ps(_mm256_add_ps(acc0, acc1)); acc0 = acc1 = _mm256_setzero_ps(); }
    }
    F += hsum256_ps(_mm256_add_ps(acc0, acc1));
    for(; e < E; e++){ const float y = z[e] - t * v[e], u = min(y, 30.f); F += logf(1.f + expf(u)) + (y - u); }
#else
    for(int e = 0; e < E; e++){ const float y = z[e] - t * v[e], u = min(y, 30.f); F += logf(1.f + expf(u)) + (y - u); }
#endif
    return F;
  };
  auto grad = [&](vector<float>& g){
    float* G = g.data(); const float* z = w.z.data();
    static thread_local vector<float> p; p.resize(E + 16); float* P = p.data();
#ifdef __AVX2__
    const __m256 one = _mm256_set1_ps(1.f), zero = _mm256_setzero_ps(), vlo = _mm256_set1_ps(-80.f);
    int e = 0;
    for(; e + 7 < E; e += 8){
      const __m256 zv = _mm256_max_ps(_mm256_loadu_ps(z + e), vlo);
      const __m256 ev = fast_exp_avx2(_mm256_sub_ps(zero, zv));
      _mm256_storeu_ps(P + e, _mm256_div_ps(one, _mm256_add_ps(one, ev)));
    }
    for(; e < E; e++) P[e] = 1.f / (1.f + expf(-max(z[e], -80.f)));
#else
    for(int e = 0; e < E; e++) P[e] = 1.f / (1.f + expf(-max(z[e], -80.f)));
#endif
    for(int i = 0; i < R; i++) G[i] = -T[i];
    for(int e = 0; e < E; e++){ const float q = P[e]; G[a[e]] += q; G[b[e]] += q; G[c[e]] += q; G[d[e]] += q; }
  };
  fill(w.dz.begin(), w.dz.end(), 0.f);
  sums(w.x, w.z); double l = lin(w.x), f = along(0.f) - l; grad(w.g);
  float al[64]; maxit = min(maxit, 60);
  for(int it = 0; it < maxit && f >= stop; it++){
    w.q = w.g; const int K = (int)w.s.size();
    for(int i = K - 1; i >= 0; i--){
      const float *s = w.s[i].data(), *y = w.yy[i].data();
      float v = 0; for(int t = 0; t < R; t++) v += s[t] * w.q[t];
      v *= w.rho[i]; al[i] = v;
      for(int t = 0; t < R; t++) w.q[t] -= v * y[t];
    }
    fast_otsev_precond(O, w.q.data(), w.d.data(), w);
    for(int i = 0; i < K; i++){
      const float *s = w.s[i].data(), *y = w.yy[i].data();
      float v = 0; for(int t = 0; t < R; t++) v += y[t] * w.d[t];
      v = al[i] - v * w.rho[i];
      for(int t = 0; t < R; t++) w.d[t] += v * s[t];
    }
    double sl = 0; for(int t = 0; t < R; t++) sl += (double)w.d[t] * w.g[t];
    if(sl <= 1e-6) break;
    sums(w.d, w.dz); const double ld = lin(w.d);
    double st = 1, nf = 0; bool ok = false;
    for(int h = 0; h < 12 && !ok; h++){ nf = along((float)st) - l + st * ld; ok = nf <= f - 1e-4 * st * sl; if(!ok) st *= .4; }
    if(!ok) break;
    if(st == 1) for(int h = 0; h < 12 && nf >= stop; h++){ const double tf = along((float)(2*st)) - l + 2*st*ld; if(tf >= nf) break; nf = tf; st *= 2; }
    for(int t = 0; t < R; t++) w.nx[t] = w.x[t] - (float)st * w.d[t];
    if(nf < stop){
      w.x.swap(w.nx);
      outC = fast_otsev_constant(O, w.x) + 0.05;
      { lock_guard<mutex> g(S.wm); if(S.wpool.size() < 64) S.wpool.push_back({w.x, outC}); else S.wpool[S.wmade % 64] = {w.x, outC}; S.wmade++; }
      return nf;
    }
    const float sf = (float)st; for(int e = 0; e < E; e++) w.z[e] -= sf * w.dz[e];
    l -= st * ld; grad(w.ng);
    vector<float> s(R), y(R); float sy = 0;
    for(int t = 0; t < R; t++){ s[t] = w.nx[t] - w.x[t]; y[t] = w.ng[t] - w.g[t]; sy += s[t] * y[t]; }
    if(sy > 1e-8f){ w.s.push_back(move(s)); w.yy.push_back(move(y)); w.rho.push_back(1.f / sy); }
    w.x.swap(w.nx); w.g.swap(w.ng);
    if(f - nf < 1e-3){ f = nf; break; }
    f = nf;
  }
  return f;
}
struct Hit{ int c; long id; shared_ptr<Split> sp; vector<int> own; };
static FILE* DMP=nullptr; static std::mutex DMX;   // DUMP=file: every good leftover is written there for dostroyka.cpp
struct Job{
  Hit h; vector<int> rest; vector<vector<char>> may; vector<char> hard;
  vector<float> tau,kap,g; vector<vector<int>> nb; vector<int> want,own2; vector<uint32_t> C;
  double spread=1e9, lnN=0, score=0;
  long bud=400000;
  int slots=0, cpu_tries=0, max_cpu=2; atomic<bool> solved{false}, in_end{false};
};
struct Res{ int c; long id; int st; };
struct Chain{ shared_ptr<Split> sp; long id=-1; int dead=0,miss=0,pend=0; uint64_t split=0,quiet=0; bool renew=true; };
struct Slot{ shared_ptr<Job> job; long steps=0; };


int main(int ac,char**av){
  if(ac<3) return 2; if(getenv("DUMP")) DMP=fopen(getenv("DUMP"),"w");
  mallopt(M_MMAP_THRESHOLD,1<<30); mallopt(M_TRIM_THRESHOLD,1<<30);
  const uint64_t seed=strtoull(av[1],0,10); const double lim=atof(av[2]);
  auto arg=[&](int i,double d){ return ac>i?atof(av[i]):d; };
  auto envd=[](const char*k,double d){ const char*v=getenv(k); return v?atof(v):d; };
  auto envi=[](const char*k,long d){ const char*v=getenv(k); return v?atol(v):d; };

  const int NC=arg(3,24), ST=max(400,(int)arg(4,800)/400*400), NW=arg(5,4), NC2=arg(6,96), ST2=max(400,(int)arg(7,1600)/400*400);
  double T1=arg(8,0); const double T2=arg(9,.72), frac=arg(10,.32); const int SKIP=envi("SKIP",120);
  const int SBOR=envi("SBOR",0), SHARE=SBOR?max(1,(int)envi("SHARE",6)):1, READY=SBOR?max(SHARE,(int)envi("READY",2*SHARE)):0;   // SBOR=g: only collect good leftovers (for dostroyka, DUMP), with g groups of NC chains: the card runs one group while the processor looks after another
  const int MISS_LIM=envi("MISS",SBOR?80:40);
  const long BUD=envi("BUD",400000);
  const int REP_MIN=envi("REP",2), REP_MAX=envi("REPMAX",4);
  const int PEN1=envi("PEN1",1500);
  const double GSC1=envd("GSC1",0.70), GSC2=envd("GSC2",0.35);
  const double ETA1=envd("ETA1",0.03), ETA2=envd("ETA2",0.06);
  const double PM_ENV=envd("PM",0.0); // 0 = auto from base.spread
  const double CF_ENV=envd("CF",0.0); // 0 = geometric midpoint 0.502*(min+max)
  const double GCLAMP=envd("GCLAMP",12.0);
  const double SPMAX=envd("SPMAX",0.0);
  const int BAL4=envi("BAL4",0), SIEVE=envi("SIEVE",1);   // SIEVE=0: every leftover gets the full test
  const int PRIO=envi("PRIO",1);
  const double LNW=envd("LNW",0.0); // score = LNW*lnN - spread
  const int QALLOC=envi("QALLOC",1); // quartile-based GPU/CPU Stage-2 allocation on tight tasks
  const int CPU_ST2=envi("CPUST2", max(0, min(2, (NW - 4) / 3)));
  const int NCM_ENV=envi("NCM",0);
  const double KAPC=envd("KAPC",0.48), KAPH=envd("KAPH",1.65), STOPF=envd("STOPF",0.50);
  const int XPOOL=envi("XPOOL",1024), DEDUP=envi("DEDUP",1), FASTSIEVE=envi("FASTSIEVE",1);
  const int AIMFIX=envi("AIMFIX",1);
  if(envd("T1",0)>0) T1=envd("T1",0);
  const bool more=getenv("MORE"); const int VAR=envi("VAR",1);

  int r; if(scanf("%d",&r)!=1) return 2;
  vector<int> u(r),v(r); int LM=0;
  for(int&x:u){ if(scanf("%d",&x)!=1) return 2; LM=max(LM,x); }
  for(int&x:v){ if(scanf("%d",&x)!=1) return 2; LM=max(LM,x); }
  int na=0; if(scanf("%d",&na)!=1) return 2;
  const int k=r+na/2, N=max(LM,k), KK=k+1;
  vector<int> cap(N+1,0); for(int m=1;m<=k;m++) cap[m]=2;
  for(int i=0,x;i<na;i++){ if(scanf("%d",&x)!=1) return 2; cap[x]--; }
  vector<int> pu[2],pv[2];
  // the two classes of pairs: both labels even or both odd; for the doubled labels of tri.py (n=4k+3, all even) 0 mod 4 goes with 2 mod 4 and the other way round
  bool dbl=true; for(int x:u) dbl&=x%2==0; for(int x:v) dbl&=x%2==0; auto cu=[dbl](int x){ return dbl?(x>>1)&1:x&1; }; auto cw=[dbl](int y){ return dbl?((y>>1)&1)^1:y&1; };
  for(int x:u) pu[cu(x)].push_back(x);
  for(int x:v) pv[cw(x)].push_back(x);
  if(pu[0].size()!=pv[0].size()){ puts("BADPARITY"); return 2; }
  const int big=pu[1].size()>=pu[0].size(), sm=!big;
  vector<int> U1=pu[big], V1=pv[big];
  sort(U1.begin(),U1.end()); sort(V1.begin(),V1.end());
  if(T1<=0) T1=min(.50,max(.39,.55-(4*k+1-400)*.0006));
  if(const char*e=card_open()){ puts(e); return 3; }
#ifdef CUDA
  int HM=card_max_H(k);
#else
  int HM=255; while(HM*HM+16*HM+12*k+600>(long)card_memory()) HM--;     // row numbers are kept in a byte on the card, and the tables of a chain must fit its shared memory (64 KB on a Radeon 680M and an RTX 2080 Ti, 99 KB on an RTX 4090)
#endif
  const int hh=max((int)lrint(frac*U1.size()),(int)U1.size()-HM), H=(int)U1.size()-hh;  // so big boards (from about 1780) set a few more pairs aside
  if(H>HM||hh<8||k>1000){ puts("TOO BIG"); return 2; }
#ifdef CUDA
  const int NCM=SBOR?(NCM_ENV>0?NCM_ENV:card_opt_mult(H,k)):1;
#else
  const int NCM=SBOR?max(1,NCM_ENV):1;
#endif
  const int NC_SBOR=NC*NCM;

  auto t0=chrono::steady_clock::now();
  auto el=[&]{ return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); };

  Ostatok base; base.solve(k,u,v,cap,nullptr,[](int,int){return true;},1e-6,60,-1e9);

  const int QUICK=envi("QUICK",1); Otsev whole; vector<float> wtar;            // QUICK=0: every split by Newton's method
  if(QUICK){ vector<char> can(k+1,0); for(int m=1;m<=k;m++) can[m]=cap[m]>0; whole.init(k,u,v,can,base.lu,base.lv,base.lm); wtar.assign(whole.R,1.f); for(int q=0;q<whole.nm;q++) wtar[2*r+q]=cap[whole.ml[q]]; }

  // Geometric midpoint of U1 (avoids the asymmetric 0.805k cliff!)
  const int ce = CF_ENV > 0 ? (int)lrint(CF_ENV * k) : (int)lrint(0.502 * (U1.front() + U1.back()));
  // Adaptive pool multiplier: 2.00 on free tasks (base.spread <= 65), up to 2.08 on ultra-tight tasks (base.spread >= 95)
  const double PM = PM_ENV > 0 ? PM_ENV : (2.00 + min(0.08, max(0.0, (base.spread - 65.0) * 0.0026)));
  { auto by=[&](int a,int b){ return abs(a-ce)<abs(b-ce); };
    sort(U1.begin(),U1.end(),by); sort(V1.begin(),V1.end(),by); }

  auto instance=[&](const vector<int>&U,const vector<int>&V,const vector<vector<char>>&may,const vector<int>&want,const vector<float>&kap,const vector<float>&tau,vector<vector<int>>&nb){
    const int h=U.size(), MW=(h+31)/32; vector<uint32_t> C(h+h*MW+4*KK,0); nb.assign(h,{});
    for(int i=0;i<h;i++){
      C[i]=(uint32_t)U[i]|(uint32_t)V[i]<<16;
      for(int j=0;j<h;j++) if(may[U[i]][V[j]]){ nb[i].push_back(j); C[h+i*MW+j/32]|=1u<<(j%32); }
    }
    for(int m=0;m<=k;m++){
      const int k2=(int)lrint(512*kap[m]), tz=(int)lrint(k2*(.5-tau[m]));
      uint32_t* o=&C[h+h*MW+m]; o[0]=k2; memcpy(o+KK,&tz,4); o[2*KK]=want[m]; memcpy(o+3*KK,&tau[m],4);
    }
    return C;
  };
  auto state=[&](const vector<int>&U,const vector<int>&V,const vector<vector<int>>&nb,const vector<int>&want,const vector<float>&g,float T){
    const int h=U.size(), OW=(h>255?(h+1)/2:(h+3)/4), CW=k/8+1; vector<uint32_t> s; vector<int> own(h),at(h),ord(h);
    for(int i=0;i<h;i++) ord[i]=i;
    for(int t=0;t<50;t++){
      shuffle(ord.begin(),ord.end(),rg); fill(own.begin(),own.end(),-1); fill(at.begin(),at.end(),-1); bool ok=true;
      for(int i:ord){
        vector<char> vis(h,0);
        auto aug=[&](auto&&self,int q)->bool{
          int n=nb[q].size(), f=n?rg()%n:0;
          for(int z=0;z<n;z++){ int y=nb[q][(z+f)%n]; if(vis[y])continue; vis[y]=1; if(at[y]<0||self(self,at[y])){ at[y]=q; own[q]=y; return true; } }
          return false;
        };
        if(!aug(aug,i)){ ok=false; break; }
      }
      if(!ok) continue;
      vector<int> n(KK,0); for(int i=0;i<h;i++){ n[(U[i]+V[own[i]])/2]++; n[abs(U[i]-V[own[i]])/2]++; }
      int bad=0; for(int m=0;m<=k;m++){ const int q=want[m]; bad+=(q&256)?abs(n[m]-(q&255)):max(0,n[m]-q); ok&=n[m]<15; }
      if(!ok) continue;
      s.assign(OW+CW+4+KK,0);
      if(h>255) for(int i=0;i<h;i++) s[i/2]|=(uint32_t)own[i]<<((i&1)*16);
      else      for(int i=0;i<h;i++) s[i/4]|=(uint32_t)own[i]<<((i%4)*8);
      for(int m=0;m<=k;m++) s[OW+m/8]|=(uint32_t)n[m]<<(m%8*4);
      s[OW+CW]=(uint32_t)rg()|1; s[OW+CW+1]=bad; memcpy(&s[OW+CW+3],&T,4); memcpy(&s[OW+CW+4],g.data(),KK*4);
      return s;
    }
    return s;
  };
  auto soft=[&](float s,int c,float&kap,float&tau){ const double q=min<double>(s,c-.02), w=q*(1-q/c); kap=min(2.,KAPC/(2*max(w,.02))); tau=c-s; };
  auto mult=[&](const vector<float>&g,double T,float m,double sc){ vector<float> w(N+1,0); for(int i=1;i<=k;i++) w[i]=max(-m,min(m,(float)(-sc*T*g[i]))); return w; };

  mutex mx; condition_variable cv;
  deque<Hit> todo;
  vector<shared_ptr<Job>> jobs;
  vector<shared_ptr<Job>> active_jobs; // mirror of best currently running GPU jobs for idle CPU helpers
  deque<pair<shared_ptr<Job>,vector<int>>> ends;
  deque<shared_ptr<Split>> stock;
  vector<Res> back;
  double sp_hist[64]; int sp_n=0, sp_pos=0;
  int making=0, wanted=max(2,(NC_SBOR*max(1,SBOR)+SHARE-1)/SHARE), cpu_st2_busy=0, gpu_free_cnt=NC2; bool stop=false, hopeless=false; int nfound=0;
  atomic<long> cSplit{0},cFeas{0},cGood{0},cTest{0},cWrong{0},cDup{0},cCpu{0},cCard{0},fCpu{0},fCard{0},cEndInf{0},cEndFail{0},cSieve{0},cPure{0},cNoSplit{0};
  unordered_set<Key128,Key128H> dumped_keys;
  atomic<double> tSplit{0},tTest{0},tFin{0},tEnd{0};
  auto plus=[](atomic<double>&x,double d){ double o=x; while(!x.compare_exchange_weak(o,o+d)); };

  // The leftovers of stage 1 are biased: it holds the mean use of every magnitude at the value of the fractional solution over ALL states, but reports only the states without an excess, and these leave more of the large
  // magnitudes. On board 1133 the sum of the magnitudes left was 26250 +- 16 instead of 26080, so every leftover was impossible. AIM=1: the mean of the reported leftovers is measured and the aim of stage 1 is moved until it fits.
  const int AIM=envi("AIM",1), AIMN=envi("AIMN",SBOR?800:400); const double AIMG=envd("AIMG",SBOR?.25:.5),AIMK=envd("AIMK",10); mutex am; vector<double> corr(KK,0.), dev(KK,0.); long devn=0; int ver=0,steps_=0; const int AIMMAX=envi("AIMMAX",25); double aimlast=0;   // the measured bias never vanishes, so the correction would grow for ever: after AIMMAX steps in all (kept in AIMFILE) it stays; twice as much kills the good leftovers
  // AIMFILE: the correction is kept there from run to run (it needs 20-30 steps to settle, half a minute); AIMFROM: another board's file to begin with when there is none yet, stretched to this size
  const char*aimfile=getenv("AIMFILE"); for(const char*f:{aimfile,(const char*)getenv("AIMFROM")}) if(AIM&&f) if(FILE*o=fopen(f,"r")){ int k0=0,st0=0; vector<double> c0; double x; if(fscanf(o,"%d %d",&k0,&st0)==2&&k0>10) while(fscanf(o,"%lf",&x)==1) c0.push_back(x); fclose(o); if((int)c0.size()==k0+1){ for(int m=1;m<=k;m++) corr[m]=c0[min(k0,max(1,(int)lrint((double)m*k0/k)))]; if(f==aimfile||(AIMFIX&&k0==k)) steps_=st0; break; } }
  auto learn=[&](const Split&S,const vector<int>&rest){ if(!AIM) return; lock_guard<mutex> q(am); if(S.ver!=ver||steps_>=AIMMAX) return; for(int m=1;m<=k;m++) if(!(S.want[m]&256)) dev[m]+=rest[m]-S.ex[m]; if(++devn<AIMN) return;
    // smooth over the magnitudes: single ones are noise
    vector<double> a(KK,0.); const int w=max(3,k/24); double lin=0; for(int m=1;m<=k;m++){ double t=0,n=0; for(int j=max(1,m-w);j<=min(k,m+w);j++){ t+=dev[j]; n++; } a[m]=t/n/devn; lin+=m*dev[m]/devn; } aimlast=lin; for(int m=1;m<=k;m++) corr[m]+=AIMG*a[m]; fill(dev.begin(),dev.end(),0.); devn=0; ver++; steps_++; if(aimfile){ const string t=string(aimfile)+".tmp"; if(FILE*o=fopen(t.c_str(),"w")){ fprintf(o,"%d %d",k,steps_); for(double x:corr) fprintf(o," %.5f",x); fputs("\n",o); fclose(o); rename(t.c_str(),aimfile); } } if(const char*f=getenv("AIMLOG")){ if(FILE*o=fopen(f,"a")){ fprintf(o,"%d %.0f",ver,lin); for(int m=1;m<=k;m+=max(1,k/40)) fprintf(o," %d:%.4f",m,corr[m]); fputs("\n",o); fclose(o); } } };
  auto makeSplit=[&]()->shared_ptr<Split>{
    auto S=make_shared<Split>(); set<int> A,B;
    const int ps = min<int>(U1.size(), (int)lrint(PM*hh));
    for(int tr=0;;tr++){
      if(tr==12) return nullptr;
      vector<int> Up(U1.begin(),U1.begin()+ps), Vp(V1.begin(),V1.begin()+ps);
      sort(Up.begin(),Up.end()); sort(Vp.begin(),Vp.end());
      const int rem4 = BAL4 ? (big ? 1 : 2) : 1;
      for(int q=0;q<20;q++){
        S->Uh.clear(); S->Vh.clear(); int c=0;
        for(int i=0;i<hh;i++){
          int a=(int)((long long)i*ps/hh), b=(int)((long long)(i+1)*ps/hh);
          int x=Up[a+rg()%max(1,b-a)], y=Vp[a+rg()%max(1,b-a)];
          S->Uh.push_back(x); S->Vh.push_back(y);
          c+=((x&3)==rem4)-((y&3)==rem4);
        }
        if(abs(c)<=2) break;
      }
      A=set<int>(S->Uh.begin(),S->Uh.end()); B=set<int>(S->Vh.begin(),S->Vh.end());
      vector<char> hu(r),hv(r); for(int i=0;i<r;i++){ hu[i]=A.count(u[i]); hv[i]=B.count(v[i]); }
      if(!QUICK){ if(S->o.solve(k,u,v,cap,&base,[&](int i,int j){ return hu[i]==hv[j]; },1e-6,60,-1e9)) break; continue; }
      vector<char> on(whole.E); for(int e=0;e<whole.E;e++) on[e]=hu[whole.ei[e]]==hv[whole.ej[e]-r]; vector<float> x=whole.x0,p; if(!(whole.fit(on,wtar,x,p,1e-3,60)<=.02)){ cNoSplit++; continue; }   // an impossible split gives leftovers too, all of them bad
      Ostatok&o=S->o; o=Ostatok(); o.lu.assign(N+1,0); o.lv=o.lu; o.lm.assign(k+1,0); for(int i=0;i<r;i++){ o.lu[u[i]]=x[i]; o.lv[v[i]]=x[r+i]; } for(int q=0;q<whole.nm;q++) o.lm[whole.ml[q]]=x[2*r+q];
      for(int e=0;e<whole.E;e++) if(on[e]){ o.eu.push_back(whole.ei[e]); o.ev.push_back(whole.ej[e]-r); o.es.push_back(whole.ml[whole.es[e]-2*r]); o.ed.push_back(whole.ml[whole.ed[e]-2*r]); } o.p.assign(p.begin(),p.end());
      auto wide=[&](int a,int b){ return (double)(*max_element(x.begin()+a,x.begin()+b)-*min_element(x.begin()+a,x.begin()+b)); }; o.spread=max(max(wide(0,r),wide(r,2*r)),wide(2*r,2*r+whole.nm)); o.res=1e-3; break;
    }
    vector<float> next(KK,0), kap(KK,(float)KAPH), tau(KK,0), g(KK,0);
    vector<vector<char>> may(N+1,vector<char>(N+1,0));
    for(size_t e=0;e<S->o.p.size();e++){
      int x=u[S->o.eu[e]], y=v[S->o.ev[e]]; float p=S->o.p[e];
      if(p>.001f) may[x][y]=1;
      if(cu(x)!=big||A.count(x)){ next[S->o.es[e]]+=p; next[S->o.ed[e]]+=p; }
    }
    double mean=0; int cnt=0;
    for(int m=1;m<=k;m++) if(cap[m]>0){ mean+=S->o.lm[m]; cnt++; } mean/=cnt;
    for(int m=1;m<=k;m++) if(cap[m]>0) g[m]=S->o.lm[m]-mean;
    for(int x:U1) if(!A.count(x)) S->Um.push_back(x);
    for(int x:V1) if(!B.count(x)) S->Vm.push_back(x);
    sort(S->Um.begin(),S->Um.end()); sort(S->Vm.begin(),S->Vm.end());
    S->U2=S->Uh; S->U2.insert(S->U2.end(),pu[sm].begin(),pu[sm].end());
    S->V2=S->Vh; S->V2.insert(S->V2.end(),pv[sm].begin(),pv[sm].end());
    S->g1=mult(g,T1,(float)GCLAMP,GSC1);
    S->want.assign(KK,256); S->ex=next; vector<double> shift(KK,0.); if(AIM){ lock_guard<mutex> q(am); shift=corr; S->ver=ver; }   // the chains live for a second or two, too short to find the new aim by themselves, so their first multipliers move too
    for(int m=1;m<=k;m++) if(next[m]>.05f&&cap[m]>0) S->g1[m]-=(float)(AIMK*shift[m]);
   
    for(int m=1;m<=k;m++){
      const bool sf=next[m]>.05f&&cap[m]>0; tau[m]=cap[m];
      if(sf) soft(max(.02,min(cap[m]-.02,next[m]-shift[m])),cap[m],kap[m],tau[m]);
      S->want[m]=cap[m]|(sf?0:256);
    }
    S->C=instance(S->Um,S->Vm,may,S->want,kap,tau,S->nb);
    return S;
  };

  auto test=[&](Hit&h,int&st)->shared_ptr<Job>{
    Split&S=*h.sp; st=0;
    vector<int> rest(N+1,0); for(int m=1;m<=k;m++) rest[m]=cap[m];
    for(int i=0;i<H;i++){ int x=S.Um[i], y=S.Vm[h.own[i]]; rest[(x+y)/2]--; rest[abs(x-y)/2]--; }
    for(int m=0;m<=k;m++) if(rest[m]<0||((S.want[m]&256)&&rest[m]!=0)){ cWrong++; return nullptr; }
    cTest++; learn(S,rest);
    if(DEDUP){
      uint64_t h1=14695981039346656037ull, h2=0x9e3779b97f4a7c15ull;
      for(int m=1;m<=k;m++){ const uint64_t v=(uint64_t)(rest[m]+1); h1=(h1^v)*1099511628211ull; h2=((h2^(v*0xbf58476d1ce4e5b9ull))*0x94d049bb133111ebull)^(h2>>31); }
      bool ins; { lock_guard<mutex> lk(S.sm_seen); ins=S.seen_rest.insert({h1,h2}).second; }
      if(!ins){ cDup++; return nullptr; }
    }
    double z=el(); Ostatok so;
    if(SIEVE){ static thread_local Otsev::Work w; call_once(S.sieve_ready,[&]{ vector<char> can(k+1,0); for(int m=1;m<=k;m++) can[m]=!(S.want[m]&256); S.sieve.init(k,S.U2,S.V2,can,S.o.lu,S.o.lv,S.o.lm);
        if(XPOOL>0){ S.xp_stride=(S.sieve.nm+7)&~7; S.xp_C.resize(XPOOL); S.xp_lm.assign((size_t)XPOOL*S.xp_stride,0.f); } });
      const double stop=STOPF*S.sieve.G;
      if(XPOOL>0){
        const int xn=S.xcnt.load(memory_order_acquire);
        if(xn>0){
          const int nm=S.sieve.nm, str=S.xp_stride; const int*ml=S.sieve.ml.data();
          float rr[1024]; for(int q=0;q<nm;q++) rr[q]=(float)rest[ml[q]];
          for(int q=nm;q<str;q++) rr[q]=0.f;
          const float*base=S.xp_lm.data(); const double*Cs=S.xp_C.data();
          int pi=0;
#ifdef __AVX2__
          for(;pi+3<xn;pi+=4){
            const float*l0=base+(size_t)pi*str, *l1=l0+str, *l2=l1+str, *l3=l2+str;
            __m256 s0=_mm256_setzero_ps(), s1=s0, s2=s0, s3=s0;
            for(int q=0;q<str;q+=8){
              const __m256 rv=_mm256_loadu_ps(rr+q);
              s0=_mm256_fmadd_ps(_mm256_loadu_ps(l0+q),rv,s0);
              s1=_mm256_fmadd_ps(_mm256_loadu_ps(l1+q),rv,s1);
              s2=_mm256_fmadd_ps(_mm256_loadu_ps(l2+q),rv,s2);
              s3=_mm256_fmadd_ps(_mm256_loadu_ps(l3+q),rv,s3);
            }
            const __m256 t0=_mm256_hadd_ps(s0,s1), t1=_mm256_hadd_ps(s2,s3), t2=_mm256_hadd_ps(t0,t1);
            const __m128 d4=_mm_add_ps(_mm256_castps256_ps128(t2),_mm256_extractf128_ps(t2,1));
            float df[4]; _mm_storeu_ps(df,d4);
            if(Cs[pi]-df[0]<stop||Cs[pi+1]-df[1]<stop||Cs[pi+2]-df[2]<stop||Cs[pi+3]-df[3]<stop){
              cSieve++; cPure++; plus(tTest,el()-z); return nullptr;
            }
          }
#endif
          for(;pi<xn;pi++){
            const float*l0=base+(size_t)pi*str; float dot=0;
            for(int q=0;q<nm;q++) dot+=l0[q]*rr[q];
            if(Cs[pi]-dot<stop){ cSieve++; cPure++; plus(tTest,el()-z); return nullptr; }
          }
        }
      }
      double outC = 0.0;
      const double sv = FASTSIEVE ? fast_sieve_run(S,rest,w,60,stop,outC) : S.sieve.run(rest,w,60,stop);
      if(sv<stop){
        if(XPOOL>0&&!w.pure&&S.xcnt.load(memory_order_relaxed)<XPOOL){
          const int nm=S.sieve.nm, str=S.xp_stride, off=2*S.sieve.n;
          const double Cval=FASTSIEVE?outC:S.sieve.constant(w.x);
          lock_guard<mutex> g(S.xpm);
          const int idx=S.xcnt.load(memory_order_relaxed);
          if(idx<XPOOL){ S.xp_C[idx]=Cval; memcpy(S.xp_lm.data()+(size_t)idx*str, w.x.data()+off, (size_t)nm*sizeof(float)); S.xcnt.store(idx+1,memory_order_release); }
        }
        cSieve++; if(w.pure) cPure++; plus(tTest,el()-z); return nullptr;
      } }
    const bool can=so.solve(k,S.U2,S.V2,rest,&S.o,[](int,int){return true;},5e-5,50,-10)&&so.lnN>10;
    plus(tTest,el()-z);
    if(!can) return nullptr;
    cFeas++; st=1;
    const double sp_lim = SPMAX > 0 ? SPMAX : max(50., 1.5*S.o.spread);
    if(so.spread >= sp_lim) return nullptr;
    if(SBOR){
      vector<int> du(N+1,0), dv(N+1,0);
      for(size_t e=0;e<so.p.size();e++) if(so.p[e]>.001f){ du[S.U2[so.eu[e]]]++; dv[S.V2[so.ev[e]]]++; }
      for(int x:S.Uh) if(!du[x]) return nullptr;
      for(int y:S.Vh) if(!dv[y]) return nullptr;
      if(DEDUP){
        uint64_t g1=14695981039346656037ull, g2=0x9e3779b97f4a7c15ull;
        auto mix=[&](uint64_t v){ g1=(g1^v)*1099511628211ull; g2=((g2^(v*0xbf58476d1ce4e5b9ull))*0x94d049bb133111ebull)^(g2>>31); };
        for(int x:S.U2) mix((uint64_t)x);
        mix(0xdeadbeefull);
        for(int y:S.V2) mix((uint64_t)y);
        mix(0xcafebabeull);
        for(int m=1;m<=k;m++) mix((uint64_t)(rest[m]+1));
        lock_guard<mutex> q(DMX);
        if(!dumped_keys.insert({g1,g2}).second){ cDup++; return nullptr; }
        cGood++;
        if(DMP){ fprintf(DMP,"R %d %.2f %zu",k,so.spread,S.U2.size()); for(int x:S.U2)fprintf(DMP," %d",x); for(int y:S.V2)fprintf(DMP," %d",y); for(int m=1;m<=k;m++)fprintf(DMP," %d",rest[m]);
          fprintf(DMP," %d",H); for(int i=0;i<H;i++)fprintf(DMP," %d %d",S.Um[i],S.Vm[h.own[i]]); fprintf(DMP," L %.2f\n",so.lnN); fflush(DMP); }
      } else {
        cGood++;
        if(DMP){ lock_guard<mutex> q(DMX); fprintf(DMP,"R %d %.2f %zu",k,so.spread,S.U2.size()); for(int x:S.U2)fprintf(DMP," %d",x); for(int y:S.V2)fprintf(DMP," %d",y); for(int m=1;m<=k;m++)fprintf(DMP," %d",rest[m]);
          fprintf(DMP," %d",H); for(int i=0;i<H;i++)fprintf(DMP," %d %d",S.Um[i],S.Vm[h.own[i]]); fprintf(DMP," L %.2f\n",so.lnN); fflush(DMP); }
      }
      return nullptr;
    }
    auto J=make_shared<Job>();
    J->may.assign(N+1,vector<char>(N+1,0)); vector<float> even(N+1,0); vector<int> du(N+1,0), dv(N+1,0);
    for(size_t e=0;e<so.p.size();e++){
      int x=S.U2[so.eu[e]], y=S.V2[so.ev[e]]; float p=so.p[e];
      if(p>.001f){ J->may[x][y]=1; du[x]++; dv[y]++; }
      if(cu(x)!=big){ even[so.es[e]]+=p; even[so.ed[e]]+=p; }
    }
    for(int x:S.Uh) if(!du[x]) return nullptr;
    for(int y:S.Vh) if(!dv[y]) return nullptr;
    cGood++;
    if(DMP){ lock_guard<mutex> q(DMX); fprintf(DMP,"R %d %.2f %zu",k,so.spread,S.U2.size()); for(int x:S.U2)fprintf(DMP," %d",x); for(int y:S.V2)fprintf(DMP," %d",y); for(int m=1;m<=k;m++)fprintf(DMP," %d",rest[m]);
      fprintf(DMP," %d",H); for(int i=0;i<H;i++)fprintf(DMP," %d %d",S.Um[i],S.Vm[h.own[i]]); fprintf(DMP," L %.2f\n",so.lnN); fflush(DMP); }
    J->spread = so.spread; J->lnN = so.lnN; J->score = LNW * so.lnN - so.spread; J->bud = BUD;
    J->g.assign(N+1,0);
    { double mean=0; int cnt=0; for(int m=1;m<=k;m++) if(rest[m]>0){ mean+=so.lm[m]; cnt++; } mean/=max(1,cnt);
      for(int m=1;m<=k;m++) if(rest[m]>0) J->g[m]=so.lm[m]-mean; }
    J->hard.assign(N+1,1); J->tau.assign(N+1,0); J->kap.assign(N+1,1.f); J->want.assign(KK,256);
    for(int m=1;m<=k;m++){
      J->tau[m]=rest[m];
      if(even[m]>.05f&&rest[m]>0){ J->hard[m]=0; soft(even[m],rest[m],J->kap[m],J->tau[m]); }
      J->want[m]=rest[m]|(J->hard[m]?256:0);
    }
    J->rest=rest; if(NC2) J->C=instance(S.Uh,S.Vh,J->may,J->want,J->kap,J->tau,J->nb);
    J->h=move(h); return J;
  };

  auto byhand_one=[&](Job&J, vector<int>& out_own2, long bud){
    Split&S=*J.h.sp; double z=el(); cCpu++; bool ok=false;
    const double T=T2;
    Eng F; F.init(S.Uh,S.Vh,N,J.rest,J.hard,J.tau,mult(J.g,T,12,GSC2),J.kap,T,ETA2,&J.may);
    for(long q=0;q<bud&&F.bad&&!J.solved.load(memory_order_relaxed)&&!J.in_end.load(memory_order_relaxed);q++){
      if((q&1023)==0&&el()>=lim) break;
      F.step();
      if(F.bad>0&&F.bad<=4&&F.try_finish_rec(F.bad<=2?2:1)) break;
    }
    if(!F.bad){ out_own2=F.own; ok=true; }
    plus(tFin,el()-z); fCpu+=ok; return ok;
  };

  auto endings=[&](Job&J, const vector<int>& own2){
    if(J.solved.load(memory_order_relaxed)) return;
    Split&S=*J.h.sp; double z=el();
    vector<int> r2=J.rest;
    for(int i=0;i<hh;i++){ int x=S.Uh[i], y=S.Vh[own2[i]]; r2[(x+y)/2]--; r2[abs(x-y)/2]--; }
    for(int m=0;m<=k;m++) if(r2[m]<0||((J.want[m]&256)&&r2[m]!=0)){ cWrong++; J.in_end.store(false,memory_order_relaxed); return; }
    if(pu[sm].empty()){
      bool ok=true; for(int m=1;m<=k;m++) if(r2[m]!=0) ok=false;
      if(!ok){ cEndInf++; plus(tEnd,el()-z); J.in_end.store(false,memory_order_relaxed); return; }
      lock_guard<mutex> lk(mx); if(stop) return;
      bool exp=false; if(!J.solved.compare_exchange_strong(exp, true)) return;
      nfound++;
      printf("FOUND sec=%.2f card spl=%ld tests=%ld feas=%ld hlth=%ld end=1\n",el(),(long)cSplit,(long)cTest,(long)cFeas,(long)cGood);
      for(int i=0;i<H;i++) printf("%d %d\n",S.Um[i],S.Vm[J.h.own[i]]);
      for(int i=0;i<hh;i++) printf("%d %d\n",S.Uh[i],S.Vh[own2[i]]);
      puts(""); fflush(stdout);
      plus(tEnd,el()-z); if(!more) _exit(0);
      back.push_back({J.h.c,J.h.id,2}); return;
    }
    Ostatok s2b;
    if(!s2b.solve(k,pu[sm],pv[sm],r2,&S.o,[](int,int){return true;},5e-5,50,-10)){
      cEndInf++; plus(tEnd,el()-z); J.in_end.store(false,memory_order_relaxed); return;
    }
    vector<vector<char>> may_2b(N+1,vector<char>(N+1,0));
    for(size_t e=0;e<s2b.p.size();e++) if(s2b.p[e]>.001f) may_2b[pu[sm][s2b.eu[e]]][pv[sm][s2b.ev[e]]]=1;
    double mn3=0; int c3=0; for(int m=1;m<=k;m++) if(r2[m]>0){ mn3+=s2b.lm[m]; c3++; } mn3/=max(1,c3);
    vector<float> g_raw(N+1,0); for(int m=1;m<=k;m++) if(r2[m]>0) g_raw[m]=s2b.lm[m]-mn3;
    vector<float> t2(r2.begin(),r2.end()), one(N+1,1.f); const vector<char> all(N+1,1);
    set<vector<int>> had;
    const double T2b_seq[4] = {0.75, 0.90, 0.62, 0.85};
    const double S2b_seq[4] = {0.38, 0.50, 0.35, 0.45};
    const long   B2b_seq[4] = {80000, 120000, 160000, 200000};
    const vector<vector<char>>* M2b_seq[4] = {&may_2b, &J.may, &may_2b, &J.may};
    const int max_tr = max(4, 2*VAR);
    for(int t=0;t<max_tr&&(int)had.size()<VAR&&el()<lim;t++){
      const double T2b = T2b_seq[t % 4];
      const long   b2b = had.empty() ? B2b_seq[t % 4] : 60000;
      const vector<float> g2 = mult(g_raw, T2b, 25, S2b_seq[t % 4]);
      Eng G; G.init(pu[sm],pv[sm],N,r2,all,t2,g2,one,T2b,.05,M2b_seq[t % 4]);
      for(long q=0;q<b2b&&G.bad;q++){
        if((q&1023)==0&&el()>=lim) break;
        G.step();
        if(G.bad>0&&G.bad<=4&&G.try_finish_rec(G.bad<=2?2:1)) break;
      }
      if(G.bad) continue;
      if(!had.insert(G.own).second) continue;
      lock_guard<mutex> lk(mx); if(stop) return;
      if(had.size()==1){ bool exp=false; if(!J.solved.compare_exchange_strong(exp, true)) return; nfound++; }
      printf("FOUND sec=%.2f card spl=%ld tests=%ld feas=%ld hlth=%ld end=%zu\n",el(),(long)cSplit,(long)cTest,(long)cFeas,(long)cGood,had.size());
      for(int i=0;i<H;i++) printf("%d %d\n",S.Um[i],S.Vm[J.h.own[i]]);
      for(int i=0;i<hh;i++) printf("%d %d\n",S.Uh[i],S.Vh[own2[i]]);
      for(int i=0;i<G.h;i++) printf("%d %d\n",G.X[i],G.Y[i]);
      puts(""); fflush(stdout);
    }
    if(had.empty()){
      J.in_end.store(false, memory_order_relaxed);
      if(el()<lim-0.05) cEndFail++;
    }
    plus(tEnd,el()-z);
    if(!had.empty()&&!more) _exit(0);
    if(!had.empty()){ lock_guard<mutex> lk(mx); back.push_back({J.h.c,J.h.id,2}); }
  };

  auto pop_best_job=[&]()->shared_ptr<Job>{
    if(jobs.empty()) return nullptr;
    if(!PRIO){ auto J=jobs.front(); jobs.erase(jobs.begin()); return J; }
    size_t bi=0; for(size_t i=1;i<jobs.size();i++) if(jobs[i]->score > jobs[bi]->score) bi=i;
    auto J=jobs[bi]; jobs.erase(jobs.begin()+bi); return J;
  };
  auto push_job=[&](shared_ptr<Job> J){
    sp_hist[sp_pos] = J->spread; sp_pos = (sp_pos + 1) & 63; if(sp_n < 64) sp_n++;
    jobs.push_back(move(J));
    if(PRIO && jobs.size() > (size_t)max(64, NC2*2)){
      size_t wi=0; for(size_t i=1;i<jobs.size();i++) if(jobs[i]->score < jobs[wi]->score) wi=i;
      jobs.erase(jobs.begin()+wi);
    }
  };
  auto sp_quantiles=[&](double& q25, double& q50){
    if(sp_n < 12){ q25 = 1e9; q50 = 1e9; return; }
    double tmp[64]; memcpy(tmp, sp_hist, sp_n * sizeof(double));
    sort(tmp, tmp + sp_n);
    q25 = tmp[sp_n / 4]; q50 = tmp[sp_n / 2];
  };

  const size_t LINE = NC2 ? NC2 / max(1, REP_MIN) : 0;
  auto worker=[&](int w){
    rg.seed(seed*7919+13+1000003ull*(w+1));
    unique_lock<mutex> lk(mx);
    while(!stop){
      const bool need=(int)stock.size()+making<wanted;
      if(!ends.empty()){ auto pr=move(ends.front()); ends.pop_front(); lk.unlock(); endings(*pr.first, pr.second); lk.lock(); continue; }
      if(need&&(todo.empty()||making<max(1,NW/2))){
        making++; lk.unlock(); double z=el(); auto S=makeSplit(); if(S) for(int q=0;q<READY;q++){ auto s=state(S->Um,S->Vm,S->nb,S->want,S->g1,(float)T1); if(!s.empty()) S->ready.push_back(move(s)); } plus(tSplit,el()-z); cSplit++; lk.lock(); making--;
        if(S) stock.push_back(S);
        else if(cSplit>2*NW&&stock.empty()&&nfound==0) hopeless=true;
        cv.notify_all(); continue;
      }
      if(!NC2 && !jobs.empty()){ auto J=pop_best_job(); lk.unlock(); vector<int> o2; if(byhand_one(*J,o2,BUD)){ bool exp=false; if(J->in_end.compare_exchange_strong(exp,true)) endings(*J, o2); } lk.lock(); continue; }
      if(!todo.empty()){
        Hit h=move(todo.front()); todo.pop_front(); lk.unlock();
        const int c=h.c; const long id=h.id; int st; auto J=test(h,st);
        lk.lock(); back.push_back({c,id,st}); if(J) push_job(move(J)); continue;
      }
      if(jobs.size()>LINE){
        auto J=pop_best_job(); lk.unlock(); vector<int> o2;
        if(byhand_one(*J,o2,BUD)){ bool exp=false; if(J->in_end.compare_exchange_strong(exp,true)) endings(*J, o2); }
        lk.lock(); continue;
      }
      if(CPU_ST2 > 0 && cpu_st2_busy < CPU_ST2){
        const bool easy_st2 = (cCard >= 16) && ((fCard + fCpu) * 3 > cCard);
        shared_ptr<Job> J;
        if(!jobs.empty() && (gpu_free_cnt < REP_MIN || jobs.size() > 6)) J = pop_best_job();
        else if(!easy_st2){
          // Help the best unsolved active GPU job that has fewest CPU tries so far
          double bsc = -1e18;
          for(auto& a : active_jobs) if(a && !a->solved.load(memory_order_relaxed) && !a->in_end.load(memory_order_relaxed) && a->cpu_tries < a->max_cpu && a->score > bsc){ bsc=a->score; J=a; }
          if(J) J->cpu_tries++;
        }
        if(J){
          const long bcpu = easy_st2 ? min(BUD, 160000L) : J->bud;
          cpu_st2_busy++; lk.unlock();
          vector<int> o2;
          if(byhand_one(*J, o2, bcpu)){ bool exp=false; if(J->in_end.compare_exchange_strong(exp,true)) endings(*J, o2); }
          lk.lock(); cpu_st2_busy--; continue;
        }
      }
      cv.wait_for(lk,chrono::milliseconds(5));
    }
  };
  vector<thread> pool; for(int w=0;w<NW;w++) pool.emplace_back(worker,w);
  auto quit=[&](int code){ {lock_guard<mutex> lk(mx); stop=true;} cv.notify_all(); for(auto&t:pool)t.join(); return code; };


  if(SBOR){
    const int NCS=NC_SBOR;
    rg.seed(seed*2654435761ULL+97); const int NT=NCS*SBOR; vector<unique_ptr<Part>> G; for(int g=0;g<SBOR;g++){ G.push_back(make_unique<Part>(H,k,NCS,ST,NCS*(ST/SKIP+2))); if(!G[g]->build(1,k,SKIP,(float)ETA1,PEN1,(float)GCLAMP)) return quit(3); }
    vector<Chain> ch(NT); long ids=0; double tWait=0,tStart=0,tHits=0,tFull=0; long late=0,fresh_=0,again=0,nh=0,drop=0,rounds=0; uint64_t mv=0;
    auto start=[&](int c,bool fresh){ Split&S=*ch[c].sp; vector<uint32_t> s; { lock_guard<mutex> q(S.rm); if(!S.ready.empty()){ s=move(S.ready.front()); S.ready.pop_front(); } } if(s.empty()){ late++; s=state(S.Um,S.Vm,S.nb,S.want,S.g1,(float)T1); } if(s.empty()) return false;
      G[c/NCS]->put(c%NCS,s,fresh?&S.C:0); ch[c].id=ids++; ch[c].miss=ch[c].pend=0; ch[c].quiet=0; (fresh?fresh_:again)++; return true; };
    auto give=[&](int c,shared_ptr<Split> S){ ch[c].sp=S; ch[c].dead=0; ch[c].split=0; return start(c,true); };
    { unique_lock<mutex> lk(mx); const int need0=min((NT+SHARE-1)/SHARE,NW); while((int)stock.size()<need0&&!hopeless&&el()<lim) cv.wait_for(lk,chrono::milliseconds(20)); if(stock.empty()){ lk.unlock(); puts("NONE"); return quit(1); } vector<shared_ptr<Split>> S(stock.begin(),stock.end()); stock.clear(); wanted=NW; lk.unlock();
      for(int c=0;c<NT;c++){ bool ok=false; for(size_t q=0;q<S.size()&&!ok;q++) ok=give(c,S[((c/SHARE)+q)%S.size()]); if(!ok){ puts("NO START"); return quit(3); } ch[c].renew=(c/SHARE)>=(int)S.size(); } }
    shared_ptr<Split> cur_sp; int cur_sp_left=0;
    const uint64_t SPLIT=envi("SPLIT_LIM",1800000),QUIET=600000; const size_t ENOUGH=envi("ENOUGH",max(6*NW,4*NCS)); const int PEND=envi("PEND",10); const double t0_=el(); for(auto&g:G) g->begin();
    for(int g=0;el()<lim;g=(g+1)%SBOR){ Part&A=*G[g]; double z=el(); const int n=A.end(); tWait+=el()-z; mv+=A.O[1]; rounds++; z=el();
      vector<Res> R; { lock_guard<mutex> lk(mx); R.swap(back); } for(auto&q:R) if(ch[q.c].id==q.id){ Chain&c=ch[q.c]; c.pend--; c.miss=q.st?0:c.miss+1; }
      for(int c=g*NCS;c<(g+1)*NCS;c++){ ch[c].split+=ST; ch[c].quiet+=ST; }
      vector<Hit> nw; for(int i=0;i<n;i++){ auto q=A.hit(i); q.first+=g*NCS; Chain&c=ch[q.first]; c.quiet=0; nh++; if(c.pend>=PEND){ drop++; continue; } c.pend++; nw.push_back({q.first,c.id,c.sp,move(q.second)}); }
      if(!nw.empty()){ { lock_guard<mutex> lk(mx); for(auto&h:nw) todo.push_back(move(h)); } cv.notify_all(); } tHits+=el()-z; z=el();
      int want=max(2,NT/(16*SHARE)); for(int i=g*NCS;i<(g+1)*NCS;i++){ Chain&c=ch[i]; const bool deadb=c.miss>=MISS_LIM||c.quiet>QUIET; if(deadb) c.dead++; if(c.dead>=2||c.split>SPLIT) c.renew=true;
        if(c.renew){ shared_ptr<Split> S;
          if(cur_sp && cur_sp_left>0){ S=cur_sp; cur_sp_left--; }
          else { { lock_guard<mutex> lk(mx); if(!stock.empty()){ S=stock.front(); stock.pop_front(); } } if(S&&SHARE>1){ cur_sp=S; cur_sp_left=SHARE-1; } }
          if(S&&give(i,S)){ c.renew=false; continue; } want++; } if(deadb) start(i,false); }
      { lock_guard<mutex> lk(mx); wanted=max(2,(want+SHARE-1)/SHARE); } tStart+=el()-z; z=el(); for(;el()<lim;){ { lock_guard<mutex> lk(mx); if(todo.size()<ENOUGH) break; } this_thread::sleep_for(chrono::microseconds(500)); } tFull+=el()-z; A.begin(); }
    for(auto&g:G) g->end(); const double tt=el(),run=tt-t0_; quit(0);
    fprintf(stderr,"collecting: pairs %d and %d, %d groups of %d chains, %d threads, %.1f s | %.2e moves/s, %.1f ms per round | hits %ld, dropped %ld, tested %ld, wrong %ld, dup %ld (sieved %ld, %ld by old proofs), feasible %ld, good %ld | aim moved %d times, last bias %.0f | splits %ld (%ld impossible), starts %ld new %ld again, %ld not ready | the leading thread: waits for the card %.0f%%, starts %.0f%%, hits %.0f%%, waits for the tests %.0f%% | worker seconds: splits %.1f, tests %.1f of %.1f\n",
      H,hh,SBOR,NCS,NW,tt,mv/run,1000*run/max(1L,rounds),nh,drop,(long)cTest,(long)cWrong,(long)cDup,(long)cSieve,(long)cPure,(long)cFeas,(long)cGood,ver,aimlast,(long)cSplit,(long)cNoSplit,fresh_,again,late,100*tWait/run,100*tStart/run,100*tHits/run,100*tFull/run,(double)tSplit,(double)tTest,NW*tt); return cGood?0:1; }

  Part A(H,k,NC,ST,NC*(ST/SKIP+2)), B(hh,k,max(1,NC2),ST2,max(1,NC2));
  if(!A.build(1,k,SKIP,(float)ETA1,PEN1,(float)GCLAMP)||(NC2&&!B.build(2,k,SKIP,(float)ETA2,-1,(float)GCLAMP))) return quit(3);

  rg.seed(seed*2654435761ULL+97); vector<Chain> ch(NC); vector<Slot> sl(NC2); long ids=0;
  auto start=[&](int c,bool fresh){
    Split&S=*ch[c].sp; auto s=state(S.Um,S.Vm,S.nb,S.want,S.g1,(float)T1); if(s.empty()) return false;
    A.put(c,s,fresh?&S.C:0); ch[c].id=ids++; ch[c].miss=ch[c].pend=0; ch[c].quiet=0; return true;
  };
  auto give=[&](int c,shared_ptr<Split> S){ ch[c].sp=S; ch[c].dead=0; ch[c].split=0; return start(c,true); };
  { unique_lock<mutex> lk(mx);
    while((int)stock.size()<min(NC,NW)&&!hopeless&&el()<lim) cv.wait_for(lk,chrono::milliseconds(20));
    if(stock.empty()){ lk.unlock(); puts("NONE"); return quit(1); }
    vector<shared_ptr<Split>> S(stock.begin(),stock.end()); stock.clear(); lk.unlock();
    for(int c=0;c<NC;c++){ if(!give(c,S[c%S.size()])){ puts("NO START"); return quit(3); } ch[c].renew=c>=(int)S.size(); }
  }

  if(const char*pf=getenv("PROBA")){ FILE*f=fopen(pf,"wb"); int hd[5]={H,k,NC,SKIP,PEN1}; float fe[2]={(float)ETA1,(float)GCLAMP}; fwrite(hd,4,5,f); fwrite(fe,4,2,f); for(int c=0;c<NC;c++){ auto s=A.get(c); fwrite(s.data(),4,s.size(),f); fwrite(ch[c].sp->C.data(),4,ch[c].sp->C.size(),f); } fclose(f); return quit(0); }   // for proba_karty.cpp
  const double tst=el();
  const uint64_t SPLIT=1800000, QUIET=600000;
  const size_t ENOUGH=6*NW; const int PEND=10;
  uint64_t mv1=0,mv2=0; long nh=0,drop=0,restarts=0,r1=0,r2=0; double b1=0,b2=0;
  vector<int> freeS; for(int i=0;i<NC2;i++) freeS.push_back(i);
  vector<uint32_t> activeB; activeB.reserve(NC2);
  int st2_skip = 0;

  while(el()<lim){
    const bool easy_st2 = (cCard >= 16) && ((fCard + fCpu) * 3 > cCard);
    const int rep_hi = easy_st2 ? REP_MIN : REP_MAX;
    const long bud_cur = easy_st2 ? min(BUD, 160000L) : BUD;
    vector<Res> R; size_t waiting; vector<pair<shared_ptr<Job>,int>> nj;
    { lock_guard<mutex> lk(mx);
      R.swap(back); waiting=todo.size();
      double q25=1e9, q50=1e9;
      if(QALLOC && !easy_st2) sp_quantiles(q25, q50);
      int avail = (int)freeS.size();
      while(!jobs.empty() && avail >= REP_MIN){
        size_t bi = 0;
        if(PRIO) for(size_t i=1;i<jobs.size();i++) if(jobs[i]->score > jobs[bi]->score) bi=i;
        auto& cand = jobs[bi];
        if(QALLOC && !easy_st2 && sp_n >= 16 && cand->spread > q50 && avail < NC2 / 3) break;
        auto J = jobs[bi]; jobs.erase(jobs.begin() + bi);
        int qsz = (int)jobs.size() + 1;
        int rep = REP_MIN;
        if(QALLOC && !easy_st2 && sp_n >= 12){
          if(J->spread <= q25){
            rep = min(avail, (avail >= 12 && qsz <= 6) ? 6 : max(REP_MAX, 4));
            J->bud = (long)(BUD * 1.25);
            J->max_cpu = 2;
          } else if(J->spread <= q50){
            rep = min(avail, (avail >= 8 && qsz <= 8) ? 3 : REP_MIN);
            J->bud = BUD;
            J->max_cpu = 1;
          } else {
            rep = REP_MIN;
            J->bud = min(BUD, 140000L);
            J->max_cpu = 0;
          }
        } else {
          rep = (qsz <= 4 && avail >= 2*rep_hi) ? rep_hi :
                (qsz <= 12 && avail >= 2*REP_MIN) ? min(rep_hi, max(REP_MIN, avail / max(1, qsz*2))) : REP_MIN;
          rep = min(rep, avail);
          J->bud = bud_cur;
          J->max_cpu = easy_st2 ? 0 : 2;
        }
        nj.push_back({J, rep});
        avail -= rep;
      }
      gpu_free_cnt = avail;
    }
    for(auto&q:R) if(ch[q.c].id==q.id){ Chain&c=ch[q.c]; if(q.st<2)c.pend--; c.miss=q.st?0:c.miss+1; if(q.st==2)c.renew=true; }
    for(auto&[J, rep]:nj){
      cCard++;
      const auto g=mult(J->g,T2,(float)GCLAMP,GSC2);
      for(int q=0;q<rep;q++){
        float Tr = (float)T2;
        if(rep >= 4) Tr = (float)(T2 * (0.93 + 0.035 * (q % 5)));
        auto s=state(J->h.sp->Uh,J->h.sp->Vh,J->nb,J->want,g,Tr);
        if(s.empty()) break;
        const int c=freeS.back(); freeS.pop_back();
        B.put(c,s,&J->C); sl[c]={J,0}; J->slots++;
      }
    }
    if(waiting<ENOUGH){
      int want=2;
      for(int i=0;i<NC;i++){
        Chain&c=ch[i]; const bool deadb=c.miss>=MISS_LIM||c.quiet>QUIET;
        if(deadb) c.dead++; if(c.dead>=2||c.split>SPLIT) c.renew=true;
        if(c.renew){
          shared_ptr<Split> S; { lock_guard<mutex> lk(mx); if(!stock.empty()){ S=stock.front(); stock.pop_front(); } }
          if(S&&give(i,S)){ c.renew=false; continue; }
          want++;
        }
        if(deadb){ start(i,false); restarts++; }
      }
      { lock_guard<mutex> lk(mx); wanted=want; }
      const double q0=el(); A.begin(); const int n=A.end(); b1+=el()-q0; r1++; mv1+=A.O[1];
      for(auto&c:ch){ c.split+=ST; c.quiet+=ST; }
      vector<Hit> nw;
      for(int i=0;i<n;i++){
        auto q=A.hit(i); Chain&c=ch[q.first]; c.quiet=0; nh++;
        if(c.pend>=PEND){ drop++; continue; }
        c.pend++; nw.push_back({q.first,c.id,c.sp,move(q.second)});
      }
      if(!nw.empty()){ {lock_guard<mutex> lk(mx); for(auto&h:nw) todo.push_back(move(h));} cv.notify_all(); }
    }
    activeB.clear();
    {
      vector<shared_ptr<Job>> cur_act;
      for(int c=0;c<NC2;c++) if(sl[c].job){
        const bool doneJ = sl[c].job->solved.load(memory_order_relaxed) || (easy_st2 && sl[c].job->in_end.load(memory_order_relaxed));
        if(doneJ || sl[c].steps>=sl[c].job->bud){ sl[c].job.reset(); freeS.push_back(c); }
        else { activeB.push_back(c); if(CPU_ST2>0 && (cur_act.empty() || cur_act.back()!=sl[c].job)) cur_act.push_back(sl[c].job); }
      }
      if(CPU_ST2>0){ lock_guard<mutex> lk(mx); active_jobs.swap(cur_act); gpu_free_cnt = (int)freeS.size(); }
    }
    if(!activeB.empty()){
      const int need_skip = (waiting >= ENOUGH || activeB.size() >= 24) ? 1 : 2;
      if(++st2_skip >= need_skip){
        st2_skip = 0;
        const double q0=el(); B.begin((int)activeB.size(), &activeB); const int n=B.end(); b2+=el()-q0; r2++; mv2+=B.O[1];
        for(int i=0;i<n;i++){
          auto q=B.hit(i); auto J=sl[q.first].job;
          if(!J||J->solved.load(memory_order_relaxed)) continue;
          sl[q.first].job.reset(); freeS.push_back(q.first);
          bool exp=false;
          if(!J->in_end.compare_exchange_strong(exp, true)) continue;
          fCard++;
          { lock_guard<mutex> lk(mx); ends.push_back({J, move(q.second)}); }
          cv.notify_all();
        }
        for(uint32_t c : activeB) if(sl[c].job){
          sl[c].steps+=ST2;
          const bool doneJ = sl[c].job->solved.load(memory_order_relaxed) || (easy_st2 && sl[c].job->in_end.load(memory_order_relaxed));
          if(doneJ || sl[c].steps>=sl[c].job->bud){ sl[c].job.reset(); freeS.push_back(c); }
        }
      }
    }
    else { st2_skip = 0; if(waiting>=ENOUGH) this_thread::sleep_for(chrono::milliseconds(1)); }
  }
  const double tt=el(), run=tt-tst; quit(0);
  fprintf(stderr,"card4: ce=%d(%.3fk) PM=%.3f pairs %d and %d, %d + %d chains, %d workers, solutions %d in %.1f s | stage 1: %.2e moves/s, %.0f%% of the time, %.0f ms per round | stage 2: %.2e moves/s, %.0f%% of the time, %.0f ms per round | hits %ld, dropped %ld, tested %ld (sieved %ld, %ld of them by old proofs), feasible %ld, good %ld, stage 2 on the card %ld (solved %ld, endInf %ld, endFail %ld), by hand %ld (solved %ld), waiting %zu, WRONG %ld | splits %ld, restarts %ld | worker seconds: splits %.1f, tests %.1f, stage 2 %.1f, endings %.1f of %.1f\n",
    ce,(double)ce/k,PM,H,hh,NC,NC2,NW,nfound,tt,mv1/max(b1,1e-9),100*b1/run,1000*b1/max(1L,r1),mv2/max(b2,1e-9),100*b2/run,1000*b2/max(1L,r2),nh,drop,(long)cTest,(long)cSieve,(long)cPure,(long)cFeas,(long)cGood,(long)cCard,(long)fCard,(long)cEndInf,(long)cEndFail,(long)cCpu,(long)fCpu,jobs.size(),(long)cWrong,(long)cSplit,restarts,(double)tSplit,(double)tTest,(double)tFin,(double)tEnd,NW*tt);
  if(!nfound) puts("NONE");
  return nfound?0:1;
}

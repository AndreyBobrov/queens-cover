// Completing the main class of a leftover by exact search with backtracking instead of swaps: rows, columns and magnitudes as an exact cover problem. A label has only about 10 possible partners in a leftover and 8-11% of all
// swaps are admissible, so swapping mostly looks at useless moves. The most constrained item (row, column or a magnitude that must be used up) is branched on first, its options in the order beta*ln p + Gumbel noise,
// p from the fractional solution, and after LIM nodes the search starts again with new noise. Thread seconds per completion, laptop, swaps -> this: set 1121 7 -> 0.06, 1173 48 -> 1.
// args: file of leftovers (karta4, DUMP) seconds threads LIM beta [smallest p=0.001]      works on the 24 leftovers with the smallest span, checks every completion, prints a summary
#define RG_KIND static thread_local
#define main peel_main
#include "chasti_peel.cpp"
#undef main
#include <atomic>
#include <mutex>
#include <thread>
#include <memory>
#include "perebor_ostatka.h"
struct Rest{ int k,N; double sp; vector<int> U,V,rest,Uh,Vh,Us,Vs; vector<char> h; vector<vector<char>> may; vector<vector<float>> p; atomic<int> hits{0}; };
int main(int ac,char**av){ const double lim=atof(av[2]); const int T=atoi(av[3]); const long LIM=atol(av[4]); const double beta=atof(av[5]),minp=ac>6?atof(av[6]):.001; vector<shared_ptr<Rest>> R; { FILE*o=fopen(av[1],"r"); char*l=nullptr; size_t cap=0; while(getline(&l,&cap,o)>0){ if(*l!='R')continue; char*c=l+1; auto num=[&]{return (int)strtol(c,&c,10);}; auto r=make_shared<Rest>(); r->k=num(); r->sp=strtod(c,&c); int n=num(); r->U.resize(n);r->V.resize(n);r->N=r->k; for(int&x:r->U){x=num();r->N=max(r->N,x);} for(int&x:r->V){x=num();r->N=max(r->N,x);} r->rest.assign(r->N+1,0); for(int m=1;m<=r->k;m++)r->rest[m]=num(); R.push_back(r);} } sort(R.begin(),R.end(),[](auto&a,auto&b){return a->sp<b->sp;}); if(R.size()>24)R.resize(24);
  const set<int> none; { atomic<int> q{0}; vector<thread> th; for(int i=0;i<T;i++)th.emplace_back([&]{ for(int j;(j=q++)<(int)R.size();){ Rest&l=*R[j]; const int k=l.k,N=l.N,b=l.U[0]&1; for(int x:l.U)((x&1)==b?l.Uh:l.Us).push_back(x); for(int x:l.V)((x&1)==b?l.Vh:l.Vs).push_back(x); OcenkaOut o=run_ocenka(k,N,l.U,l.V,l.rest,none,none,true); vector<float> s(N+1,0); for(int u:l.Us)for(int v:l.Vs){ float p=o.pmat[u][v]; if(p>0){s[(u+v)/2]+=p;s[abs(u-v)/2]+=p;} } l.h.assign(N+1,1); for(int m=1;m<=k;m++)if(s[m]>.05f&&l.rest[m]>0)l.h[m]=0; l.may=move(o.may); l.p=move(o.pmat); } }); for(auto&t:th)t.join(); }
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; atomic<long> runs{0},ok{0},nod{0},wrong{0},sn{0}; atomic<int> next{0};
  auto work=[&](int w){ rg.seed(11+1000003ull*w); vector<unique_ptr<Dfs>> D(R.size()); while(el()<lim){ int j=(next++)%R.size(); Rest&l=*R[j]; if(!D[j]){D[j]=make_unique<Dfs>();D[j]->init(l,minp);} Dfs&d=*D[j]; bool g=d.run(beta,LIM); runs++; nod+=d.nodes; if(g){ vector<int> c(l.N+1,0); vector<char> us(d.n,0); bool good=true; for(int r=0;r<d.n;r++){ good&=!us[d.pick[r]]; us[d.pick[r]]=1; int u=l.Uh[r],v=l.Vh[d.pick[r]]; c[(u+v)/2]++;c[abs(u-v)/2]++; } for(int m=1;m<=l.k;m++)good&=l.h[m]?c[m]==l.rest[m]:c[m]<=l.rest[m]; if(good){ok++;sn+=d.nodes;l.hits++;}else wrong++; } } };
  vector<thread> th; for(int i=0;i<T;i++)th.emplace_back(work,i); for(auto&t:th)t.join(); int d=0; for(auto&r:R)d+=r->hits>0; printf("узлов до %ld, вес %.1f, порог %.4f: достроек %ld на %d из %zu, запусков %ld, удача 1 из %.0f, узлов в удачном %.0f, млн узлов в секунду %.1f, секунд потока на достройку %.2f, неверных %ld\n",LIM,beta,minp,(long)ok,d,R.size(),(long)runs,(double)runs/max(1L,(long)ok),(double)sn/max(1L,(long)ok),nod/1e6/el(),T*el()/max(1L,(long)ok),(long)wrong); }

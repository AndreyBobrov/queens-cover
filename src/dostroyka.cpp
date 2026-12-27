// Finishing the good leftovers of karta4 (DUMP=file) on the processor, afterwards or while karta4 is still writing (FOLLOW=1). Most of the leftovers that karta4 gives up do have a solution (1121: 18 of 24 were completed, given half a minute each),
// so it pays to work long on the few with the smallest span of the multipliers. All threads go round the best ones, one attempt of BUD moves each, until time is up.
// args: file seconds threads [leftovers=2*threads BUD=400000 g=0.45 T=0.80 eta=0.025 seed=1]     output as karta4; MORE=1 goes on after a solution, on the same leftover too, with VAR endings each
#define RG_KIND static thread_local
#define main peel_main
#include "chasti_peel.cpp"
#undef main
#include <atomic>
#include <mutex>
#include <memory>
#include <thread>
struct Rest{ int k,N; double sp; vector<int> U,V,rest,Uh,Vh,Us,Vs; vector<pair<int,int>> first; bool ready=false; std::atomic<int> hits{0}; int learned=0,tried=0; std::mutex mx; vector<char> h; vector<float> tau,kap,g; vector<vector<char>> may; };
int main(int ac,char**av){
  const double lim=atof(av[2]); const int T=atoi(av[3]); auto arg=[&](int i,double d){return ac>i?atof(av[i]):d;}; const int top=arg(4,2*T); const long BUD=arg(5,400000); const double GS=arg(6,.45),TT=arg(7,.80),ETA=arg(8,.025); const int seed=arg(9,1); const bool more=getenv("MORE"),tune=getenv("TUNE"); auto env=[](const char*q,double d){const char*v=getenv(q);return v?atof(v):d;}; const bool keep=env("KEEP",0); const int deep=env("DEEP",3),near=env("NEAR",2);
  // the file may still be growing (FOLLOW=1): a reader adds new leftovers, and the threads always work on the TOP best of all seen so far, the least tried first
  vector<std::shared_ptr<Rest>> R; std::mutex pool; size_t all=0; FILE*f=nullptr; const bool follow=getenv("FOLLOW"); string rest_of_line;
  auto parse=[&](const string&line){ const char*c=line.c_str(); if(*c!='R')return; c++; char*e; bool ok=true; auto num=[&]{ long x=strtol(c,&e,10); if(e==c)ok=false; c=e; return (int)x; }; auto l=std::make_shared<Rest>(); l->k=num(); l->sp=strtod(c,&e); c=e; const int n=num(); if(!ok||n<=0||n>4000)return;
    l->U.resize(n);l->V.resize(n);l->N=l->k; for(int&x:l->U){x=num();l->N=max(l->N,x);} for(int&x:l->V){x=num();l->N=max(l->N,x);} l->rest.assign(l->N+1,0); for(int m=1;m<=l->k;m++)l->rest[m]=num(); const int h=num(); if(!ok||h<0||h>4000)return; l->first.resize(h); for(auto&p:l->first){p.first=num();p.second=num();} if(!ok)return;
    std::lock_guard<std::mutex> q(pool); all++; R.insert(std::upper_bound(R.begin(),R.end(),l,[](auto&a,auto&b){return a->sp<b->sp;}),l); if((int)R.size()>4*top)R.resize(4*top); };
  auto read=[&]{ if(!f)f=fopen(av[1],"r"); if(!f)return; char buf[1<<16]; clearerr(f); size_t n; while((n=fread(buf,1,sizeof buf,f))>0){ rest_of_line.append(buf,n); size_t a=0,b; while((b=rest_of_line.find('\n',a))!=string::npos){ parse(rest_of_line.substr(a,b-a)); a=b+1; } rest_of_line.erase(0,a); } };
  read(); if(R.empty()&&!follow){puts("NONE");return 1;}
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; std::atomic<long> distinct{0},steps{0},tries{0},big_ok{0}; std::atomic<int> found{0}; std::atomic<bool> stop{false}; std::mutex out; const set<int> none;
  auto pick=[&]()->std::shared_ptr<Rest>{ std::lock_guard<std::mutex> q(pool); std::shared_ptr<Rest> b; const int n=min<int>(top,R.size()); for(int i=0;i<n;i++)if(!b||R[i]->tried<b->tried)b=R[i]; if(b)b->tried++; return b; };
  auto prepare=[&](Rest&l){ std::lock_guard<std::mutex> q(l.mx); if(l.ready)return; const int k=l.k,N=l.N,b=l.U[0]&1; for(int x:l.U)((x&1)==b?l.Uh:l.Us).push_back(x); for(int x:l.V)((x&1)==b?l.Vh:l.Vs).push_back(x);
    OcenkaOut o=run_ocenka(k,N,l.U,l.V,l.rest,none,none,true); vector<float> s(N+1,0); for(int u:l.Us)for(int v:l.Vs){ float p=o.pmat[u][v]; if(p>0){s[(u+v)/2]+=p;s[abs(u-v)/2]+=p;} }
    l.h.assign(N+1,1);l.tau.assign(N+1,0);l.kap.assign(N+1,1.f);l.g.assign(N+1,0); for(int m=1;m<=k;m++){ const int r=l.rest[m]; if(s[m]>.05f&&r>0){ l.h[m]=0; double z=min<double>(s[m],r-.02),w=z*(1-z/r); l.kap[m]=min(2.,.2/(2*max(w,.02))); } l.tau[m]=r-(l.h[m]?0:s[m]); l.g[m]=max(-25.f,min(25.f,(float)(-GS*TT*o.g[m]))); }
    l.may=std::move(o.may); l.ready=true; };
  const int VAR=env("VAR",more?12:1);                                           // endings per completed main class: every one links the pairs into other paths
  auto endings=[&](Rest&l,Eng&F){ const int k=l.k,N=l.N; vector<int> r(N+1,0); for(int m=1;m<=k;m++){ r[m]=l.rest[m]-F.c[m]; if(r[m]<0)return 0; } OcenkaOut o=run_ocenka(k,N,l.Us,l.Vs,r,none,none,false); if(o.res>=.0005)return 0;
    vector<char> all(N+1,1); vector<float> t(r.begin(),r.end()),one(N+1,1.f); set<vector<int>> had; const double Ts[3]={.60,.50,.75}; const int hard_try=10;   // a completed main class is dear (25 million moves on board 1677), an ending costs 2-6 million there and next to nothing on smaller boards
    for(int e=0;e<max(hard_try,VAR+VAR/2)&&(int)had.size()<VAR&&!stop&&el()<lim;e++){ const double Te=had.empty()?Ts[e%3]:.65; vector<float> g(N+1,0); for(int m=1;m<=k;m++)if(r[m])g[m]=max(-25.f,min(25.f,(float)(-.5*Te*o.g[m]))); Eng G; G.init(l.Us,l.Vs,N,r,all,t,g,one,Te,.05,&o.may);
      for(long q=0;q<(had.empty()?400000:30000)&&G.bad;q++){ if((q&1023)==0&&(stop||el()>=lim))break; G.step(); if(G.bad>0&&G.bad<=4&&G.try_finish_rec(G.bad<=2?2:1))break; }
      if(G.bad){ if(had.empty()&&e>=hard_try-1)break; continue; } if(!had.insert(G.own).second)continue; std::lock_guard<std::mutex> q(out); if(stop)break; if(had.size()==1)found++; printf("FOUND sec=%.2f finished on the processor, span %.0f, ending %zu\n",el(),l.sp,had.size());
      for(auto&p:l.first)printf("%d %d\n",p.first,p.second); for(int i=0;i<F.h;i++)printf("%d %d\n",F.X[i],F.Y[i]); for(int i=0;i<G.h;i++)printf("%d %d\n",G.X[i],G.Y[i]); puts(""); fflush(stdout); if(!more){stop=true;break;} }
    return (int)had.size(); };
  auto work=[&](int w){ rg.seed(seed*1000003ull+w*7919ull+17); while(!stop&&el()<lim){ auto lp=pick(); if(!lp){ std::this_thread::sleep_for(std::chrono::milliseconds(200)); continue; } Rest&l=*lp; prepare(l); tries++; vector<float> g0; { std::lock_guard<std::mutex> q(l.mx); g0=l.g; }
      Eng F; F.init(l.Uh,l.Vh,l.N,l.rest,l.h,l.tau,g0,l.kap,TT,ETA,&l.may); vector<double> sum(l.N+1,0); int cnt=0; bool again=true;
      while(again&&!stop&&el()<lim){ again=false; long s=0;
        for(;s<BUD&&F.bad;s++){ if((s&1023)==0&&(stop||el()>=lim))break; F.step(); if(F.bad>0&&F.bad<=4&&F.try_finish_rec(F.bad<=near?deep:F.bad<=2?2:1))break; if(keep&&s>BUD/4&&s%400==0){ for(int m=1;m<=l.k;m++)sum[m]+=F.g[m]; cnt++; } }
        steps+=s; if(F.bad)break; big_ok++; if(!l.hits++)distinct++; if(!tune)endings(l,F);
        if(tune?env("AGAIN",0)>0:more){ F.rebuild(); for(int q=0;q<200;q++)F.step(); steps+=200; again=true; } }       // MORE: the same chain goes on to another solution of the same leftover
      if(keep&&cnt>50){ std::lock_guard<std::mutex> q(l.mx); const double w=1./++l.learned; for(int m=1;m<=l.k;m++)l.g[m]=l.learned==1?sum[m]/cnt:(1-w)*l.g[m]+w*sum[m]/cnt; }   // KEEP: later attempts start from the multipliers learned on this leftover
    } };
  vector<std::thread> th; for(int i=0;i<T;i++)th.emplace_back(work,i); std::thread reader; if(follow)reader=std::thread([&]{ while(!stop&&el()<lim){ std::this_thread::sleep_for(std::chrono::milliseconds(300)); read(); } }); for(auto&t:th)t.join(); if(follow){ stop=true; reader.join(); } if(R.empty()){puts("NONE");return 1;}
  if(tune){ int d=0; for(auto&x:R)d+=x->hits>0; fprintf(stderr,"completed %ld on %d of %zu leftovers, %.1f million moves, %.2f M moves per s, M moves per completion %.1f\n",(long)big_ok,d,min(R.size(),(size_t)top),steps/1e6,steps/1e6/el(),steps/1e6/max(1L,(long)big_ok)); return 0; }
  fprintf(stderr,"dostroyka: leftovers %zu, used %zu (span %.0f-%.0f), attempts %ld, main class completed %ld (on %ld leftovers), solutions %d, %.1f million moves in %.1f s, per solution %.1f\n",all,min(R.size(),(size_t)top),R[0]->sp,R[min(R.size(),(size_t)top)-1]->sp,(long)tries,(long)big_ok,(long)distinct,(int)found,steps/1e6,el(),steps/1e6/max(1,(int)found)); if(!found)puts("NONE"); return found?0:1; }

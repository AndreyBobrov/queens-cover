// Finishing the good leftovers of karta4 (DUMP=file) on the processor, afterwards or while karta4 is still writing (FOLLOW=1). Most of the leftovers that karta4 gives up do have a solution (1121: 18 of 24 were completed, given half a minute each),
// so it pays to work long on the few with the smallest span of the multipliers. All threads go round the best ones, one attempt of BUD moves each, until time is up.
// LINKS="v  c a1..ac r b1..br  .." (v versions of the core, for each the magnitudes that still miss a column and those that still miss a row): a chain of pairs that already joins two ends of one kind can never be turned into queens,
// whatever the ending. Such leftovers and completed main classes are dropped at once (on board 1101 9 of 14 main classes, with not one good ending in 89), the others get VAR endings.
// DFS=1: the threads complete the main class by exact search (perebor_ostatka.h) instead of swaps, 50-100 times faster on tight boards; DLIM nodes per start (5000), DBETA weight of ln p (5)
// DFS=2: the same by perebor2.h (method by Google Gemini), faster still and able to complete tight leftovers; DLIM dead ends per start (40), DBETA weight of the odds (5; 8 finds the same completions again and again), JIT noise in the choice of the next item (0.025; 0: quicker, on fewer leftovers)
// args: file seconds threads [leftovers=2*threads BUD=400000 g=0.45 T=0.80 eta=0.025 seed=1]     output as karta4; MORE=1 goes on after a solution, on the same leftover too, with VAR endings each
// DFS=2 with CARD=warps (CUDA only, 2720 on an RTX 2080 Ti): the card searches too, on the CTOP (24) best leftovers, and hands its completions over to the threads
// CARD=chains: the graphics card works on the same leftovers with that many chains (stage 2 of karta_shader.h), the threads do the endings of its finds first and otherwise go on as before
#define RG_KIND static thread_local
#define main peel_main
#include "chasti_peel.cpp"
#undef main
#ifdef CUDA
#include "karta_cuda.h"
#include "karta_perebor.h"
#else
#include "karta_shader.h"
#endif
#include "perebor_ostatka.h"
#include "perebor2.h"
#include <condition_variable>
#include <map>
#include <cstring>
#include <deque>
#include <atomic>
#include <mutex>
#include <memory>
#include <thread>
struct Rest{ int k,N; double sp,score=0; vector<int> U,V,rest,Uh,Vh,Us,Vs; vector<pair<int,int>> first; bool ready=false; std::atomic<int> hits{0}; int learned=0,tried=0; std::mutex mx; set<uint64_t> seen; vector<char> h; vector<float> tau,kap,g; vector<vector<char>> may; vector<uint32_t> C; vector<vector<int>> nb; vector<vector<float>> p; };
int main(int ac,char**av){
  const double lim=atof(av[2]); const int T=atoi(av[3]); auto arg=[&](int i,double d){return ac>i?atof(av[i]):d;}; const int top=arg(4,2*T); const long BUD=arg(5,400000); const double GS=arg(6,.45),TT=arg(7,.80),ETA=arg(8,.025); const int seed=arg(9,1); const bool more=getenv("MORE"),tune=getenv("TUNE"); auto env=[](const char*q,double d){const char*v=getenv(q);return v?atof(v):d;}; const bool keep=env("KEEP",0); const int deep=env("DEEP",3),near=env("NEAR",2);
  // the file may still be growing (FOLLOW=1): a reader adds new leftovers, and the threads always work on the TOP best of all seen so far, the least tried first
  vector<std::shared_ptr<Rest>> R; std::mutex pool; size_t all=0; FILE*f=nullptr; const bool follow=getenv("FOLLOW"); string rest_of_line;
  struct Ver{ vector<char> kind; vector<int> ends; }; vector<Ver> vers; if(const char*e=getenv("LINKS")){ const char*c=e; char*q; auto num=[&]{ long x=strtol(c,&q,10); c=q; return (int)x; }; const int v=num(); for(int i=0;i<v;i++){ Ver w; w.kind.assign(8192,0); for(int t=1;t<=2;t++){ const int n=num(); for(int j=0;j<n;j++){ const int m=num(); if(m>0&&m<8192){w.kind[m]=t;w.ends.push_back(m);} } } vers.push_back(w); } }
  std::atomic<long> badleft{0},badmain{0};
  auto linked_ok=[&](int N,const vector<pair<int,int>>&A,const vector<pair<int,int>>*B){ if(vers.empty())return true; vector<array<int,4>> ad(N+1,{-1,-1,-1,-1}); int id=0; auto put=[&](int m,int o,int i){ auto&a=ad[m]; if(a[0]<0){a[0]=i;a[1]=o;}else{a[2]=i;a[3]=o;} }; auto all=[&](const vector<pair<int,int>>&P){ for(auto&p:P){ const int a=(p.first+p.second)/2,b=abs(p.first-p.second)/2; put(a,b,id);put(b,a,id);id++; } }; all(A); if(B)all(*B);
    for(auto&v:vers){ bool ok=true; for(int e:v.ends){ int m=e,last=-1; for(int st=0;st<2*N;st++){ if(st&&v.kind[m]){ if(v.kind[m]==v.kind[e])ok=false; break; } const auto&a=ad[m]; int i=-1,o=-1; if(a[0]>=0&&a[0]!=last){i=a[0];o=a[1];}else if(a[2]>=0&&a[2]!=last){i=a[2];o=a[3];} if(i<0)break; last=i;m=o; } if(!ok)break; } if(ok)return true; } return false; };
  auto parse=[&](const string&line){ const char*c=line.c_str(); if(*c!='R')return; c++; char*e; bool ok=true; auto num=[&]{ long x=strtol(c,&e,10); if(e==c)ok=false; c=e; return (int)x; }; auto l=std::make_shared<Rest>(); l->k=num(); l->sp=strtod(c,&e); c=e; const int n=num(); if(!ok||n<=0||n>4000)return;
    l->U.resize(n);l->V.resize(n);l->N=l->k; for(int&x:l->U){x=num();l->N=max(l->N,x);} for(int&x:l->V){x=num();l->N=max(l->N,x);} l->rest.assign(l->N+1,0); for(int m=1;m<=l->k;m++)l->rest[m]=num(); const int h=num(); if(!ok||h<0||h>4000)return; l->first.resize(h); for(auto&p:l->first){p.first=num();p.second=num();} if(!ok)return; while(*c==' ')c++; l->score=*c=='L'?l->sp/2-strtod(c+1,nullptr):l->sp;      // the best leftovers: little span and many solutions (lnN); on 400 leftovers of board 1173 the 10 best by this score were completed 12.0 times each, the 24 best by the span 7.2
    if(!linked_ok(l->N,l->first,nullptr)){badleft++;all++;return;}
    std::lock_guard<std::mutex> q(pool); all++; R.insert(std::upper_bound(R.begin(),R.end(),l,[](auto&a,auto&b){return a->score<b->score;}),l); if((int)R.size()>4*top)R.resize(4*top); };
  auto read=[&]{ if(!f)f=fopen(av[1],"r"); if(!f)return; char buf[1<<16]; clearerr(f); size_t n; while((n=fread(buf,1,sizeof buf,f))>0){ rest_of_line.append(buf,n); size_t a=0,b; while((b=rest_of_line.find('\n',a))!=string::npos){ parse(rest_of_line.substr(a,b-a)); a=b+1; } rest_of_line.erase(0,a); } };
  if(const char*e=getenv("ALSO")){ if(FILE*o=fopen(e,"r")){ string t; char b[1<<16]; size_t n; while((n=fread(b,1,sizeof b,o))>0)t.append(b,n); fclose(o); size_t a=0,q; while((q=t.find('\n',a))!=string::npos){parse(t.substr(a,q-a));a=q+1;} } }   // ALSO=file: leftovers kept from earlier visits
  read(); if(R.empty()&&!follow){puts("NONE");return 1;}
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; std::atomic<long> distinct{0},steps{0},tries{0},big_ok{0}; std::atomic<int> found{0}; std::atomic<bool> stop{false}; std::mutex out; const set<int> none;
  auto pick=[&]()->std::shared_ptr<Rest>{ std::lock_guard<std::mutex> q(pool); std::shared_ptr<Rest> b; const int n=min<int>(top,R.size()); for(int i=0;i<n;i++)if(!b||R[i]->tried<b->tried)b=R[i]; if(b)b->tried++; return b; };
  auto prepare=[&](Rest&l){ std::lock_guard<std::mutex> q(l.mx); if(l.ready)return; const int k=l.k,N=l.N; bool dbl=true; for(int x:l.U)dbl&=x%2==0; for(int x:l.V)dbl&=x%2==0; auto cu=[dbl](int x){return dbl?(x>>1)&1:x&1;}; auto cv=[dbl](int y){return dbl?((y>>1)&1)^1:y&1;}; const int b=cu(l.U[0]); /* classes as in karta4 */ for(int x:l.U)(cu(x)==b?l.Uh:l.Us).push_back(x); for(int x:l.V)(cv(x)==b?l.Vh:l.Vs).push_back(x);
    OcenkaOut o=run_ocenka(k,N,l.U,l.V,l.rest,none,none,true); vector<float> s(N+1,0); for(int u:l.Us)for(int v:l.Vs){ float p=o.pmat[u][v]; if(p>0){s[(u+v)/2]+=p;s[abs(u-v)/2]+=p;} }
    l.h.assign(N+1,1);l.tau.assign(N+1,0);l.kap.assign(N+1,1.f);l.g.assign(N+1,0); for(int m=1;m<=k;m++){ const int r=l.rest[m]; if(s[m]>.05f&&r>0){ l.h[m]=0; double z=min<double>(s[m],r-.02),w=z*(1-z/r); l.kap[m]=min(2.,.2/(2*max(w,.02))); } l.tau[m]=r-(l.h[m]?0:s[m]); l.g[m]=max(-25.f,min(25.f,(float)(-GS*TT*o.g[m]))); }
    l.may=std::move(o.may); l.p=std::move(o.pmat); l.ready=true; };
  const int VAR=env("VAR",more?12:1);                                           // endings per completed main class: every one links the pairs into other paths
  typedef vector<pair<int,int>> Pairs; auto pairs_of=[](Eng&F){ Pairs p; for(int i=0;i<F.h;i++)p.push_back({F.X[i],F.Y[i]}); return p; };
  auto endings=[&](Rest&l,const Pairs&mid){ const int k=l.k,N=l.N; vector<int> r(N+1,0); for(int m=1;m<=k;m++)r[m]=l.rest[m]; for(auto&p:mid){ r[(p.first+p.second)/2]--; r[abs(p.first-p.second)/2]--; } for(int m=1;m<=k;m++)if(r[m]<0)return 0; if(l.Us.empty()){ for(int m=1;m<=k;m++)if(r[m])return 0; std::lock_guard<std::mutex> q(out); if(stop)return 0; found++; printf("FOUND sec=%.2f finished on the processor, span %.0f\n",el(),l.sp); for(auto&p:l.first)printf("%d %d\n",p.first,p.second); for(auto&p:mid)printf("%d %d\n",p.first,p.second); puts(""); fflush(stdout); if(!more)stop=true; return 1; }
    OcenkaOut o=run_ocenka(k,N,l.Us,l.Vs,r,none,none,false); if(o.res>=.0005)return 0;
    vector<char> all(N+1,1); vector<float> t(r.begin(),r.end()),one(N+1,1.f); set<vector<int>> had; const double Ts[3]={.60,.50,.75}; const int hard_try=10;   // a completed main class is dear (25 million moves on board 1677), an ending costs 2-6 million there and next to nothing on smaller boards
    for(int e=0;e<max(hard_try,VAR+VAR/2)&&(int)had.size()<VAR&&!stop&&el()<lim;e++){ const double Te=had.empty()?Ts[e%3]:.65; vector<float> g(N+1,0); for(int m=1;m<=k;m++)if(r[m])g[m]=max(-25.f,min(25.f,(float)(-.5*Te*o.g[m]))); Eng G; G.init(l.Us,l.Vs,N,r,all,t,g,one,Te,.05,&o.may);
      for(long q=0;q<(had.empty()?400000:30000)&&G.bad;q++){ if((q&1023)==0&&(stop||el()>=lim))break; G.step(); if(G.bad>0&&G.bad<=4&&G.try_finish_rec(G.bad<=2?2:1))break; }
      if(G.bad){ if(had.empty()&&e>=hard_try-1)break; continue; } if(!had.insert(G.own).second)continue; std::lock_guard<std::mutex> q(out); if(stop)break; if(had.size()==1)found++; printf("FOUND sec=%.2f finished on the processor, span %.0f, ending %zu\n",el(),l.sp,had.size());
      for(auto&p:l.first)printf("%d %d\n",p.first,p.second); for(auto&p:mid)printf("%d %d\n",p.first,p.second); for(int i=0;i<G.h;i++)printf("%d %d\n",G.X[i],G.Y[i]); puts(""); fflush(stdout); if(!more){stop=true;break;} }
    return (int)had.size(); };
  std::deque<std::pair<std::shared_ptr<Rest>,Pairs>> ends; std::mutex em; const int DFSM=env("DFS",0); const long DLIM=env("DLIM",DFSM==2?40:5000); const double DBETA=env("DBETA",5),JIT=env("JIT",.025); std::atomic<long> nodes{0},starts{0},same{0},cutoff{0},lows[65]={}; std::atomic<long> csteps{0},ctries{0},c_ok{0},cbad{0}; const int CARD=env("CARD",0); vector<std::shared_ptr<Rest>> act_;
  auto one_ending=[&]{ std::pair<std::shared_ptr<Rest>,Pairs> e; { std::lock_guard<std::mutex> q(em); if(ends.empty())return false; e=std::move(ends.front()); ends.pop_front(); } endings(*e.first,e.second); return true; };
  // the graphics card: every chain takes the least tried of the best leftovers, makes BUD moves at most, and hands a completed main class over to the threads
  auto card=[&]{ rg.seed(seed*7777777ull+5); const int ST=max(400,(int)env("CARDST",1600)/400*400); const double PEN=env("CARDPEN",1500);
    std::shared_ptr<Rest> a; while(!a&&!stop&&el()<lim){ a=pick(); if(!a)std::this_thread::sleep_for(std::chrono::milliseconds(100)); } if(!a)return; prepare(*a); const int h=a->Uh.size(),k=a->k,KK=k+1,MW=(h+31)/32,OW=(h+3)/4,CW=k/8+1;
    if(const char*e=card_open()){ fprintf(stderr,"%s\n",e); return; }
    Part B(h,k,CARD,ST,CARD); if(!B.build(2,k,120,(float)ETA,(int)PEN,25.f))return;
    auto instance=[&](Rest&l){ if(!l.C.empty())return; l.C.assign(h+h*MW+4*KK,0); l.nb.assign(h,{}); for(int i=0;i<h;i++){ l.C[i]=(uint32_t)l.Uh[i]|(uint32_t)l.Vh[i]<<16; for(int j=0;j<h;j++)if(l.may[l.Uh[i]][l.Vh[j]]){ l.nb[i].push_back(j); l.C[h+i*MW+j/32]|=1u<<(j%32); } }
      for(int m=0;m<=k;m++){ const int k2=(int)lrint(512*(l.h[m]?1.f:l.kap[m])),tz=(int)lrint(k2*(.5-l.tau[m])); uint32_t*o=&l.C[h+h*MW+m]; o[0]=k2; memcpy(o+KK,&tz,4); o[2*KK]=l.rest[m]|(l.h[m]?256:0); memcpy(o+3*KK,&l.tau[m],4); } };
    auto start=[&](Rest&l){ vector<uint32_t> s; vector<int> own(h),at(h),ord(h); for(int i=0;i<h;i++)ord[i]=i; for(int t=0;t<50;t++){ shuffle(ord.begin(),ord.end(),rg); fill(own.begin(),own.end(),-1); fill(at.begin(),at.end(),-1); bool ok=true;
        for(int i:ord){ vector<char> vis(h,0); auto aug=[&](auto&&self,int q)->bool{ int n=l.nb[q].size(),f=n?rg()%n:0; for(int z=0;z<n;z++){ int y=l.nb[q][(z+f)%n]; if(vis[y])continue; vis[y]=1; if(at[y]<0||self(self,at[y])){at[y]=q;own[q]=y;return true;} } return false; }; if(!aug(aug,i)){ok=false;break;} }
        if(!ok)continue; vector<int> n(KK,0); for(int i=0;i<h;i++){ n[(l.Uh[i]+l.Vh[own[i]])/2]++; n[abs(l.Uh[i]-l.Vh[own[i]])/2]++; } int bad=0; for(int m=0;m<=k;m++){ bad+=l.h[m]?abs(n[m]-l.rest[m]):max(0,n[m]-l.rest[m]); ok&=n[m]<15; } if(!ok)continue;
        s.assign(OW+CW+4+KK,0); for(int i=0;i<h;i++)s[i/4]|=(uint32_t)own[i]<<(i%4*8); for(int m=0;m<=k;m++)s[OW+m/8]|=(uint32_t)n[m]<<(m%8*4); s[OW+CW]=(uint32_t)rg()|1; s[OW+CW+1]=bad; const float T=TT; memcpy(&s[OW+CW+3],&T,4); memcpy(&s[OW+CW+4],l.g.data(),KK*4); return s; } return s; };
    vector<std::shared_ptr<Rest>> sl(CARD); vector<long> used(CARD,0); vector<uint32_t> act; int waste=0;
    while(!stop&&el()<lim){ for(int c=0;c<CARD;c++)if(!sl[c]){ auto l=pick(); if(!l)break; prepare(*l); if((int)l->Uh.size()!=h||l->k!=k){ if(++waste>1000)break; continue; } instance(*l); auto s=start(*l); if(s.empty()){cbad++;continue;} B.put(c,s,&l->C); sl[c]=l; used[c]=0; ctries++; }
      act.clear(); for(int c=0;c<CARD;c++)if(sl[c])act.push_back(c); if(act.empty()){ std::this_thread::sleep_for(std::chrono::milliseconds(50)); continue; }
      B.begin((int)act.size(),&act); const int n=B.end(); csteps+=B.O[1]; for(int c:act)used[c]+=ST;
      for(int i=0;i<n;i++){ auto q=B.hit(i); auto l=sl[q.first]; if(!l)continue; sl[q.first].reset(); vector<int> t(KK,0); for(int j=0;j<h;j++){ const int x=l->Uh[j],y=l->Vh[q.second[j]]; t[(x+y)/2]++; t[abs(x-y)/2]++; } bool ok=true; for(int m=0;m<=k;m++)ok&=l->h[m]?t[m]==l->rest[m]:t[m]<=l->rest[m]; if(!ok){cbad++;continue;}
        c_ok++; big_ok++; if(!l->hits++)distinct++; if(tune)continue; Pairs p; for(int j=0;j<h;j++)p.push_back({l->Uh[j],l->Vh[q.second[j]]}); if(!linked_ok(l->N,l->first,&p)){badmain++;continue;} std::lock_guard<std::mutex> g(em); ends.push_back({l,p}); }
      for(int c:act)if(sl[c]&&used[c]>=BUD)sl[c].reset(); } };
#if defined(CUDA)&&!defined(NOPEREBOR)
  auto card2=[&]{ const int CTOP=env("CTOP",24),RUNS=env("RUNS",8); const double CSPAN=env("CSPAN",62),CMAX=env("CMAX",5e5); std::map<Rest*,double> spent; /* only leftovers with a span up to CSPAN, and at most CMAX starts on each: the card has better things to do, it collects new ones at the same time */ if(const char*e=gp_open(CARD,CTOP)){ fprintf(stderr,"%s\n",e); return; } vector<std::shared_ptr<Rest>> cur; std::map<Rest*,std::pair<std::shared_ptr<Rest>,GpTask>> known; uint32_t q=seed*1000u; double cst=0;
    while(!stop&&el()<lim){ vector<std::shared_ptr<Rest>> now; { std::lock_guard<std::mutex> g(pool); for(size_t i=0;i<R.size()&&(int)now.size()<CTOP;i++)if(R[i]->sp<=CSPAN&&(spent[R[i].get()]<CMAX||R[i]->hits>0))now.push_back(R[i]); } if(now.empty()){ std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }
      if(now!=cur){ if(known.size()>300)known.clear(); vector<std::shared_ptr<Rest>> use; vector<GpTask> T; for(auto&l:now){ auto&k=known[l.get()]; if(!k.first){ prepare(*l); static Dfs2 d; d.init(*l,.001); k.first=l; k.second={d.n,d.hard,d.items,{},d.av0}; for(auto&o:d.ops)k.second.op.push_back({{o.it[0],o.it[1],o.it[2],o.it[3]},{o.bit[0],o.bit[1],o.bit[2],o.bit[3]},o.r,o.c,o.p}); } if(gp_fits(k.second)){use.push_back(l);T.push_back(k.second);} } cur=now; act_=use; if(T.empty()){ std::this_thread::sleep_for(std::chrono::milliseconds(200)); continue; } if(const char*e=gp_load(T)){ fprintf(stderr,"%s\n",e); return; } }
      if(act_.empty()){ std::this_thread::sleep_for(std::chrono::milliseconds(200)); continue; } vector<GpHit> H; long s0=0,n0=0; const double z=el(); if(const char*e=gp_batch(++q,RUNS,DLIM,DBETA,JIT,H,s0,n0)){ fprintf(stderr,"%s\n",e); return; } cst+=el()-z; ctries+=s0; csteps+=n0; for(auto&l:act_)spent[l.get()]+=(double)s0/act_.size();
      for(auto&h:H){ auto&l=act_[h.task]; const int n=l->Uh.size(); vector<int> t(l->k+1,0),used(n,0); bool good=true; uint64_t key=1469598103934665603ull; for(int r=0;r<n&&good;r++){ const int c=h.pick[r]; if(c<0||c>=n||used[c]++){good=false;break;} const int x=l->Uh[r],y=l->Vh[c]; t[(x+y)/2]++; t[abs(x-y)/2]++; key=(key^(c+1))*1099511628211ull; } for(int m=1;m<=l->k&&good;m++)good=l->h[m]?t[m]==l->rest[m]:t[m]<=l->rest[m]; if(!good){cbad++;continue;}
        { std::lock_guard<std::mutex> g(l->mx); if(!l->seen.insert(key).second){same++;continue;} } c_ok++; big_ok++; if(!l->hits++)distinct++; if(tune)continue; Pairs p; for(int r=0;r<n;r++)p.push_back({l->Uh[r],l->Vh[h.pick[r]]}); if(!linked_ok(l->N,l->first,&p)){badmain++;continue;} std::lock_guard<std::mutex> g(em); if(ends.size()<2000)ends.push_back({l,p}); } } };
#else
  auto card2=[&]{ fprintf(stderr,"DFS=2 on the card needs CUDA\n"); };
#endif
  auto work=[&](int w){ rg.seed(seed*1000003ull+w*7919ull+17); while(!stop&&el()<lim){ if(one_ending())continue; if(w>=T){ std::this_thread::sleep_for(std::chrono::milliseconds(5)); continue; } auto lp=pick(); if(!lp){ std::this_thread::sleep_for(std::chrono::milliseconds(200)); continue; } Rest&l=*lp; prepare(l); tries++;
      if(DFSM){ auto by=[&](auto*kind){ typedef std::remove_pointer_t<decltype(kind)> D_; static thread_local std::map<Rest*,std::pair<std::shared_ptr<Rest>,std::unique_ptr<D_>>> D; if(D.size()>30)D.clear(); auto&q=D[&l]; if(!q.second){q.first=lp;q.second=std::make_unique<D_>();q.second->init(l,.001); if constexpr(std::is_same_v<D_,Dfs2>){q.second->jit=JIT;cutoff+=q.second->cut;}}
          D_&d=*q.second; const double z=el(); while(!stop&&el()<lim&&el()-z<.1){ const bool ok=d.run(DBETA,DLIM); nodes+=d.nodes; starts++; if constexpr(std::is_same_v<D_,Dfs2>)lows[min(64,d.low)]++; if(!ok)continue; Pairs mid; for(int r=0;r<d.n;r++)mid.push_back({l.Uh[r],l.Vh[d.pick[r]]}); vector<int> t(l.k+1,0),used(d.n,0); for(auto&p:mid){t[(p.first+p.second)/2]++;t[abs(p.first-p.second)/2]++;} bool good=true; for(int r=0;r<d.n;r++)good&=!used[d.pick[r]]++; for(int m=1;m<=l.k;m++)good&=l.h[m]?t[m]==l.rest[m]:t[m]<=l.rest[m]; if(!good){cbad++;continue;}
            uint64_t key=1469598103934665603ull; for(int r=0;r<d.n;r++)key=(key^(d.pick[r]+1))*1099511628211ull; { std::lock_guard<std::mutex> g(l.mx); if(!l.seen.insert(key).second){same++;continue;} }      // the same main class again
            big_ok++; if(!l.hits++)distinct++; if(tune)continue; if(!linked_ok(l.N,l.first,&mid)){badmain++;continue;} endings(l,mid); } };
        if(DFSM==2)by((Dfs2*)nullptr); else by((Dfs*)nullptr); continue; }
      vector<float> g0; { std::lock_guard<std::mutex> q(l.mx); g0=l.g; }
      Eng F; F.init(l.Uh,l.Vh,l.N,l.rest,l.h,l.tau,g0,l.kap,TT,ETA,&l.may); vector<double> sum(l.N+1,0); int cnt=0; bool again=true;
      while(again&&!stop&&el()<lim){ again=false; long s=0;
        for(;s<BUD&&F.bad;s++){ if((s&1023)==0&&(stop||el()>=lim))break; F.step(); if(F.bad>0&&F.bad<=4&&F.try_finish_rec(F.bad<=near?deep:F.bad<=2?2:1))break; if(keep&&s>BUD/4&&s%400==0){ for(int m=1;m<=l.k;m++)sum[m]+=F.g[m]; cnt++; } }
        steps+=s; if(F.bad)break; big_ok++; if(!l.hits++)distinct++; if(!tune){ const Pairs mid=pairs_of(F); if(linked_ok(l.N,l.first,&mid))endings(l,mid); else badmain++; }
        if(tune?env("AGAIN",0)>0:more){ F.rebuild(); for(int q=0;q<200;q++)F.step(); steps+=200; again=true; } }       // MORE: the same chain goes on to another solution of the same leftover
      if(keep&&cnt>50){ std::lock_guard<std::mutex> q(l.mx); const double w=1./++l.learned; for(int m=1;m<=l.k;m++)l.g[m]=l.learned==1?sum[m]/cnt:(1-w)*l.g[m]+w*sum[m]/cnt; }   // KEEP: later attempts start from the multipliers learned on this leftover
    } };
  vector<std::thread> th; for(int i=0;i<(CARD?max(T,1):T);i++)th.emplace_back(work,i); if(CARD){ if(DFSM==2)th.emplace_back(card2); else th.emplace_back(card); } std::thread reader; if(follow)reader=std::thread([&]{ while(!stop&&el()<lim){ std::this_thread::sleep_for(std::chrono::milliseconds(300)); read(); } }); for(auto&t:th)t.join(); if(follow){ stop=true; reader.join(); } if(R.empty()){puts("NONE");return 1;}
  if(!vers.empty())fprintf(stderr,"links: dropped leftovers %ld of %zu, completed main classes %ld of %ld\n",(long)badleft,all,(long)badmain,(long)big_ok);
  if(DFSM)fprintf(stderr,"exact search: %ld starts, %.1f million nodes, %.2f M per s, main class completed %ld, the same again %ld, wrong %ld, pairs without a place %ld, thread seconds per completion %.2f\n",(long)starts,nodes/1e6,nodes/1e6/el(),(long)big_ok,(long)same,(long)cbad,(long)cutoff,T*el()/max(1L,(long)big_ok));
  if(DFSM==2){ long all=0,c=0; for(auto&x:lows)all+=x; string t; const double Q[6]={.5,.1,.01,.001,.0001,.00001}; for(int q=0;q<6;q++){ c=0; int i=0; for(;i<64;i++){c+=lows[i]; if(c>=Q[q]*all)break;} t+=" "+to_string(i); } fprintf(stderr,"pairs still open at the best moment of a start: median, best 1/10, 1/100, 1/1000, 1e-4, 1e-5:%s\n",t.c_str()); }
  if(CARD&&DFSM==2)fprintf(stderr,"exact search on the card: %d warps, %ld starts, %.1f million nodes, %.2f M per s, new completions %ld\n",CARD,(long)ctries,csteps/1e6,csteps/1e6/el(),(long)c_ok);
  else if(CARD)fprintf(stderr,"card: %d chains, attempts %ld, main class completed %ld, %.1f million moves, %.2f M per s, M moves per completion %.1f, wrong %ld | threads: %.1f million moves, %.2f M per s\n",CARD,(long)ctries,(long)c_ok,csteps/1e6,csteps/1e6/el(),csteps/1e6/max(1L,(long)c_ok),(long)cbad,steps/1e6,steps/1e6/el());
  if(tune){ int d=0; for(auto&x:R)d+=x->hits>0; fprintf(stderr,"completed %ld on %d of %zu leftovers, %.1f million moves, %.2f M moves per s, M moves per completion %.1f\n",(long)big_ok,d,min(R.size(),(size_t)top),steps/1e6,steps/1e6/el(),steps/1e6/max(1L,(long)big_ok)); return 0; }
  fprintf(stderr,"dostroyka: leftovers %zu, used %zu (span %.0f-%.0f), attempts %ld, main class completed %ld (on %ld leftovers), solutions %d, %.1f million moves in %.1f s, per solution %.1f\n",all,min(R.size(),(size_t)top),R[0]->sp,R[min(R.size(),(size_t)top)-1]->sp,(long)tries,(long)big_ok,(long)distinct,(int)found,steps/1e6,el(),steps/1e6/max(1,(int)found)); if(!found)puts("NONE"); return found?0:1; }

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
#include <unistd.h>
#include <malloc.h>


struct Split{ vector<float> ex; int ver=0; mutex rm; deque<vector<uint32_t>> ready; Otsev sieve;   // ready: starting pairs made in advance by the threads
  once_flag sieve_ready; Ostatok o; vector<int> Uh,Vh,Um,Vm,U2,V2; vector<float> g1; vector<vector<int>> nb; vector<int> want; vector<uint32_t> C; };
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
  const int MISS_LIM=envi("MISS",40);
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
  const int SBOR=envi("SBOR",0), READY=SBOR?envi("READY",3):0;   // SBOR=g: only collect good leftovers (for dostroyka, DUMP), with g groups of NC chains: the card runs one group while the processor looks after another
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
  int HM=255; while(HM*HM+16*HM+12*k+600>(long)card_memory()) HM--;     // row numbers are kept in a byte on the card, and the tables of a chain must fit its shared memory (64 KB on a Radeon 680M and an RTX 2080 Ti, 99 KB on an RTX 4090)
  const int hh=max((int)lrint(frac*U1.size()),(int)U1.size()-HM), H=(int)U1.size()-hh;  // so big boards (from about 1780) set a few more pairs aside
  if(H>255||hh<8||k>1000){ puts("TOO BIG"); return 2; }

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
    const int h=U.size(), OW=(h+3)/4, CW=k/8+1; vector<uint32_t> s; vector<int> own(h),at(h),ord(h);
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
      for(int i=0;i<h;i++) s[i/4]|=(uint32_t)own[i]<<(i%4*8);
      for(int m=0;m<=k;m++) s[OW+m/8]|=(uint32_t)n[m]<<(m%8*4);
      s[OW+CW]=(uint32_t)rg()|1; s[OW+CW+1]=bad; memcpy(&s[OW+CW+3],&T,4); memcpy(&s[OW+CW+4],g.data(),KK*4);
      return s;
    }
    return s;
  };
  auto soft=[&](float s,int c,float&kap,float&tau){ const double q=min<double>(s,c-.02), w=q*(1-q/c); kap=min(2.,.2/(2*max(w,.02))); tau=c-s; };
  auto mult=[&](const vector<float>&g,double T,float m,double sc){ vector<float> w(N+1,0); for(int i=1;i<=k;i++) w[i]=max(-m,min(m,(float)(-sc*T*g[i]))); return w; };

  mutex mx; condition_variable cv;
  deque<Hit> todo;
  vector<shared_ptr<Job>> jobs;
  vector<shared_ptr<Job>> active_jobs; // mirror of best currently running GPU jobs for idle CPU helpers
  deque<pair<shared_ptr<Job>,vector<int>>> ends;
  deque<shared_ptr<Split>> stock;
  vector<Res> back;
  double sp_hist[64]; int sp_n=0, sp_pos=0;
  int making=0, wanted=NC*max(1,SBOR), cpu_st2_busy=0, gpu_free_cnt=NC2; bool stop=false, hopeless=false; int nfound=0;
  atomic<long> cSplit{0},cFeas{0},cGood{0},cTest{0},cWrong{0},cCpu{0},cCard{0},fCpu{0},fCard{0},cEndInf{0},cEndFail{0},cSieve{0},cPure{0},cNoSplit{0};
  atomic<double> tSplit{0},tTest{0},tFin{0},tEnd{0};
  auto plus=[](atomic<double>&x,double d){ double o=x; while(!x.compare_exchange_weak(o,o+d)); };

  // The leftovers of stage 1 are biased: it holds the mean use of every magnitude at the value of the fractional solution over ALL states, but reports only the states without an excess, and these leave more of the large
  // magnitudes. On board 1133 the sum of the magnitudes left was 26250 +- 16 instead of 26080, so every leftover was impossible. AIM=1: the mean of the reported leftovers is measured and the aim of stage 1 is moved until it fits.
  const int AIM=envi("AIM",1), AIMN=envi("AIMN",400); const double AIMG=envd("AIMG",.5),AIMK=envd("AIMK",10); mutex am; vector<double> corr(KK,0.), dev(KK,0.); long devn=0; int ver=0,steps_=0; const int AIMMAX=envi("AIMMAX",25); double aimlast=0;   // the measured bias never vanishes, so the correction would grow for ever: after AIMMAX steps in all (kept in AIMFILE) it stays; twice as much kills the good leftovers
  // AIMFILE: the correction is kept there from run to run (it needs 20-30 steps to settle, half a minute); AIMFROM: another board's file to begin with when there is none yet, stretched to this size
  const char*aimfile=getenv("AIMFILE"); for(const char*f:{aimfile,(const char*)getenv("AIMFROM")}) if(AIM&&f) if(FILE*o=fopen(f,"r")){ int k0=0,st0=0; vector<double> c0; double x; if(fscanf(o,"%d %d",&k0,&st0)==2&&k0>10) while(fscanf(o,"%lf",&x)==1) c0.push_back(x); fclose(o); if((int)c0.size()==k0+1){ for(int m=1;m<=k;m++) corr[m]=c0[min(k0,max(1,(int)lrint((double)m*k0/k)))]; if(f==aimfile) steps_=st0; break; } }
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
    vector<float> next(KK,0), kap(KK,1.f), tau(KK,0), g(KK,0);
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
    cTest++; learn(S,rest); double z=el(); Ostatok so;
    if(SIEVE){ static thread_local Otsev::Work w; call_once(S.sieve_ready,[&]{ vector<char> can(k+1,0); for(int m=1;m<=k;m++) can[m]=!(S.want[m]&256); S.sieve.init(k,S.U2,S.V2,can,S.o.lu,S.o.lv,S.o.lm); });
      const double stop=.5*S.sieve.G; if(S.sieve.run(rest,w,60,stop)<stop){ cSieve++; if(w.pure) cPure++; plus(tTest,el()-z); return nullptr; } }
    const bool can=so.solve(k,S.U2,S.V2,rest,&S.o,[](int,int){return true;},5e-5,50,-10)&&so.lnN>10;
    plus(tTest,el()-z);
    if(!can) return nullptr;
    cFeas++; st=1;
    const double sp_lim = SPMAX > 0 ? SPMAX : max(50., 1.5*S.o.spread);
    if(so.spread >= sp_lim) return nullptr;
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
    if(SBOR) return nullptr;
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
    rg.seed(seed*2654435761ULL+97); const int NT=NC*SBOR; vector<unique_ptr<Part>> G; for(int g=0;g<SBOR;g++){ G.push_back(make_unique<Part>(H,k,NC,ST,NC*(ST/SKIP+2))); if(!G[g]->build(1,k,SKIP,(float)ETA1,PEN1,(float)GCLAMP)) return quit(3); }
    vector<Chain> ch(NT); long ids=0; double tWait=0,tStart=0,tHits=0,tFull=0; long late=0,fresh_=0,again=0,nh=0,drop=0,rounds=0; uint64_t mv=0;
    auto start=[&](int c,bool fresh){ Split&S=*ch[c].sp; vector<uint32_t> s; { lock_guard<mutex> q(S.rm); if(!S.ready.empty()){ s=move(S.ready.front()); S.ready.pop_front(); } } if(s.empty()){ late++; s=state(S.Um,S.Vm,S.nb,S.want,S.g1,(float)T1); } if(s.empty()) return false;
      G[c/NC]->put(c%NC,s,fresh?&S.C:0); ch[c].id=ids++; ch[c].miss=ch[c].pend=0; ch[c].quiet=0; (fresh?fresh_:again)++; return true; };
    auto give=[&](int c,shared_ptr<Split> S){ ch[c].sp=S; ch[c].dead=0; ch[c].split=0; return start(c,true); };
    { unique_lock<mutex> lk(mx); while((int)stock.size()<min(NT,NW)&&!hopeless&&el()<lim) cv.wait_for(lk,chrono::milliseconds(20)); if(stock.empty()){ lk.unlock(); puts("NONE"); return quit(1); } vector<shared_ptr<Split>> S(stock.begin(),stock.end()); stock.clear(); wanted=NW; lk.unlock();
      for(int c=0;c<NT;c++){ bool ok=false; for(size_t q=0;q<S.size()&&!ok;q++) ok=give(c,S[(c+q)%S.size()]); if(!ok){ puts("NO START"); return quit(3); } ch[c].renew=c>=(int)S.size(); } }
    const uint64_t SPLIT=1800000,QUIET=600000; const size_t ENOUGH=envi("ENOUGH",6*NW); const int PEND=10; const double t0_=el(); for(auto&g:G) g->begin();
    for(int g=0;el()<lim;g=(g+1)%SBOR){ Part&A=*G[g]; double z=el(); const int n=A.end(); tWait+=el()-z; mv+=A.O[1]; rounds++; z=el();
      vector<Res> R; { lock_guard<mutex> lk(mx); R.swap(back); } for(auto&q:R) if(ch[q.c].id==q.id){ Chain&c=ch[q.c]; c.pend--; c.miss=q.st?0:c.miss+1; }
      for(int c=g*NC;c<(g+1)*NC;c++){ ch[c].split+=ST; ch[c].quiet+=ST; }
      vector<Hit> nw; for(int i=0;i<n;i++){ auto q=A.hit(i); q.first+=g*NC; Chain&c=ch[q.first]; c.quiet=0; nh++; if(c.pend>=PEND){ drop++; continue; } c.pend++; nw.push_back({q.first,c.id,c.sp,move(q.second)}); }
      if(!nw.empty()){ { lock_guard<mutex> lk(mx); for(auto&h:nw) todo.push_back(move(h)); } cv.notify_all(); } tHits+=el()-z; z=el();
      int want=max(2,NT/16); for(int i=g*NC;i<(g+1)*NC;i++){ Chain&c=ch[i]; const bool deadb=c.miss>=MISS_LIM||c.quiet>QUIET; if(deadb) c.dead++; if(c.dead>=2||c.split>SPLIT) c.renew=true;
        if(c.renew){ shared_ptr<Split> S; { lock_guard<mutex> lk(mx); if(!stock.empty()){ S=stock.front(); stock.pop_front(); } } if(S&&give(i,S)){ c.renew=false; continue; } want++; } if(deadb) start(i,false); }
      { lock_guard<mutex> lk(mx); wanted=want; } tStart+=el()-z; z=el(); for(;el()<lim;){ { lock_guard<mutex> lk(mx); if(todo.size()<ENOUGH) break; } this_thread::sleep_for(chrono::microseconds(500)); } tFull+=el()-z; A.begin(); }
    for(auto&g:G) g->end(); const double tt=el(),run=tt-t0_; quit(0);
    fprintf(stderr,"collecting: pairs %d and %d, %d groups of %d chains, %d threads, %.1f s | %.2e moves/s, %.1f ms per round | hits %ld, dropped %ld, tested %ld (sieved %ld, %ld by old proofs), feasible %ld, good %ld | aim moved %d times, last bias %.0f | splits %ld (%ld impossible), starts %ld new %ld again, %ld not ready | the leading thread: waits for the card %.0f%%, starts %.0f%%, hits %.0f%%, waits for the tests %.0f%% | worker seconds: splits %.1f, tests %.1f of %.1f\n",
      H,hh,SBOR,NC,NW,tt,mv/run,1000*run/max(1L,rounds),nh,drop,(long)cTest,(long)cSieve,(long)cPure,(long)cFeas,(long)cGood,ver,aimlast,(long)cSplit,(long)cNoSplit,fresh_,again,late,100*tWait/run,100*tStart/run,100*tHits/run,100*tFull/run,(double)tSplit,(double)tTest,NW*tt); return cGood?0:1; }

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

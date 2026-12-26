// The three-stage search of chasti_peel.cpp (Gemini) with stage 1 on the graphics card (OpenGL 4.5 compute shader, method of karta2.cpp).
// Every chain on the card has its own random split of the odd labels. A chain never stops: each time all its violations vanish it writes its
// assignment to a list. Processor threads test these leftovers (ostatok.h), complete the good ones (stages 2a and 2b) and prepare new splits.
// args: seed seconds [chains=24 steps=800 workers=4 frac=0.32 T1=0(auto) T2a=0.72]    stdin and output as chasti_peel; MORE=1 keeps searching after a solution, VAR=v prints up to v endings of each
#define RG_KIND static thread_local
#define main peel_main
#include "chasti_peel.cpp"
#undef main
#include "ostatok.h"
#define GL_GLEXT_PROTOTYPES
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GL/glcorearb.h>
#include <atomic>
#include <condition_variable>
#include <cstring>
#include <deque>
#include <memory>
#include <mutex>
#include <string>
#include <thread>
#include <unistd.h>
static const char*SRC=R"(
layout(local_size_x=LS) in;
struct Inst{uint pq[H]; uint may[H*MW]; int K2[K+1]; int T0[K+1]; int cap[K+1]; float tau[K+1];};
layout(std430,binding=0) buffer St{uint st[];};            // per chain: own (4 per word), counts (8 per word), rng, violations, steps to skip, spare, multipliers
layout(std430,binding=1) readonly buffer Co{Inst co[];};   // per chain: its split
layout(std430,binding=2) buffer Ou{uint nhits; uint moves; uint hits[];};   // a hit: chain, own
shared uint tab[TW]; shared uint own[H]; shared uint uv[H]; shared uint hl[H]; shared int rem[H]; shared int a[K+1]; shared int e[K+1]; shared int K2[K+1]; shared int T0[K+1]; shared float acc[K+1]; shared float g[K+1]; shared uint at[LN]; shared uint may[H*MW];
shared uint key; shared uint win; shared int bad; shared uint seed; shared uint ch[8]; shared int dl[8];
uniform float T; uniform float eta; uniform uint steps;
const int BIAS=20000; float T256;
#define W gl_WorkGroupID.x
void put(uint i,uint q){own[i]=q;uint u=co[W].pq[i]&0xffffu,v=co[W].pq[q]>>16;uv[i]=u|v<<16;hl[i]=((u+v)>>1)|(uint(abs(int(u)-int(v)))>>1)<<16;at[v]=i;}
uint idx(uint I,uint J){ uint d=J>=I?J-I:J+H-I,f=H-d; return (d<f||(d==f&&I<J))?(d-1)*H+I:(f-1)*H+J; }
int viol(uint m){int q=co[W].cap[m];return (q&256)!=0?abs(e[m]-(q&255)):max(0,e[m]-q);} // bit 8: this magnitude must be exact
int full(uint I,uint J){ uint qi=own[I],qj=own[J]; if((((may[I*MW+(qj>>5)]>>(qj&31))&(may[J*MW+(qi>>5)]>>(qi&31)))&1u)==0) return 50000; // an unlikely pair: never
  uint p=uv[I],q=uv[J],h1=hl[I],h2=hl[J]; int ui=int(p&0xffffu),vi=int(p>>16),uj=int(q&0xffffu),vj=int(q>>16); uint w1=uint(ui+vj)>>1,w2=uint(abs(ui-vj))>>1,w3=uint(uj+vi)>>1,w4=uint(abs(uj-vi))>>1;
  uint l1=h1&0xffffu,l2=h1>>16,l3=h2&0xffffu,l4=h2>>16;
  #define SAME(x) (int(x==l1)+int(x==l2)+int(x==l3)+int(x==l4))
  int c=K2[w1]*(int(w1==w3)+int(w1==w4)-SAME(w1))+K2[w2]*(int(w2==w3)+int(w2==w4)-SAME(w2))-K2[w3]*SAME(w3)-K2[w4]*SAME(w4)+K2[l1]*(int(l1==l3)+int(l1==l4))+K2[l2]*(int(l2==l3)+int(l2==l4));
  return clamp(a[w1]+a[w2]+a[w3]+a[w4]+c+BIAS,0,40000); }
void setT(uint x,int v){uint s=(x&1)*16;int o=int((tab[x>>1]>>s)&0xffffu);atomicAdd(tab[x>>1],uint(v-o)<<s);}
void main(){
  uint L=gl_LocalInvocationID.x,base=W*SZ; uint nxt=st[base+OW+CW+2]; T256=256.0*T;
  for(uint i=L;i<LN;i+=LS)at[i]=255u; for(uint i=L;i<TW;i+=LS)tab[i]=0xC350C350u; for(uint i=L;i<H*MW;i+=LS)may[i]=co[W].may[i];
  for(uint m=L;m<=K;m+=LS){K2[m]=co[W].K2[m];T0[m]=co[W].T0[m];e[m]=int((st[base+OW+(m>>3)]>>((m&7)*4))&15u);acc[m]=0;g[m]=uintBitsToFloat(st[base+OW+CW+4+m]);a[m]=int(round(256*g[m]))+T0[m]+K2[m]*e[m];}
  if(L==0){seed=st[base+OW+CW];bad=int(st[base+OW+CW+1]);key=0xffffffffu;} barrier(); for(uint i=L;i<H;i+=LS)put(i,(st[base+(i>>2)]>>((i&3)*8))&255u); barrier();
  uint x=(seed^(L*0x9E3779B9u))*0x85EBCA6Bu|1u; bool build=true;
  for(uint s=0;s<steps;s++){
    if(build){ for(uint i=L;i<H;i+=LS)rem[i]=K2[hl[i]&0xffffu]+K2[hl[i]>>16]-a[hl[i]&0xffffu]-a[hl[i]>>16]; for(uint z=L;z<H*(H/2);z+=LS){uint i=z%H,j=i+z/H+1;if(j>=H)j-=H;if(idx(i,j)==z)setT(z,full(i,j));} barrier(); build=false; }
    int bv=1<<29; uint bz=0; { uint i=2*L,q=1; while(i>=H){i-=H;q++;}
      for(uint z=L;q<=H/2;z+=LS){ uint w=tab[z]; x^=x<<13;x^=x>>17;x^=x<<5; vec2 nz=T256*log(-log((vec2(x&0xffffu,x>>16)+0.5)*(1.0/65536.0)));
        uint j=i+q;if(j>=H)j-=H; int v=int(w&0xffffu)+rem[i]+rem[j]+int(nz.x); if(v<bv){bv=v;bz=i|j<<16;}
        uint i2=i+1,q2=q;if(i2>=H){i2=0;q2++;} if(q2<=H/2){ j=i2+q2;if(j>=H)j-=H; v=int(w>>16)+rem[i2]+rem[j]+int(nz.y); if(v<bv){bv=v;bz=i2|j<<16;} }
        i+=2*LS;while(i>=H){i-=H;q++;} } }
    atomicMin(key,(uint(clamp(bv+30000,0,4000000))<<9)|L); barrier(); if((key&511u)==L)win=bz; barrier();
    if(L==0){ uint I=win&0xffffu,J=win>>16,o1=hl[I],o2=hl[J],qi=own[I],qj=own[J]; put(I,qj);put(J,qi); uint w1=hl[I],w2=hl[J]; ch[0]=o1&0xffffu;ch[1]=o1>>16;ch[2]=o2&0xffffu;ch[3]=o2>>16;ch[4]=w1&0xffffu;ch[5]=w1>>16;ch[6]=w2&0xffffu;ch[7]=w2>>16;
      for(int q=0;q<8;q++){uint m=ch[q];bad-=viol(m);e[m]+=q<4?-1:1;bad+=viol(m);} for(int q=0;q<8;q++){uint m=ch[q];int na=int(round(256*g[m]))+T0[m]+K2[m]*e[m];dl[q]=na-a[m];a[m]=na;} key=0xffffffffu; }
    barrier(); uint I=win&0xffffu,J=win>>16;
    for(uint i=L;i<H;i+=LS){ rem[i]=K2[hl[i]&0xffffu]+K2[hl[i]>>16]-a[hl[i]&0xffffu]-a[hl[i]>>16]; int ui=int(uv[i]&0xffffu); if(i!=I&&i!=J) for(int q=0;q<8;q++) if(dl[q]!=0){ int m2=2*int(ch[q]); for(int f=0;f<3;f++){ int v=f==0?m2-ui:(f==1?ui-m2:ui+m2); if(v>0&&v<int(LN)){uint j=at[v]; if(j!=255u&&j!=i&&j!=I&&j!=J){uint t=idx(i,j);atomicAdd(tab[t>>1],uint(dl[q])<<((t&1)*16));}} } } }
    barrier(); for(uint j=L;j<H;j+=LS){ if(j!=I)setT(idx(I,j),full(I,j)); if(j!=J&&j!=I)setT(idx(J,j),full(J,j)); }
    if((s&3)==0) for(uint m=L;m<=K;m+=LS)acc[m]+=float(e[m])-co[W].tau[m];
    if(nxt>0)nxt--; else if(bad==0){ nxt=SKIP; if(L==0){ uint n=atomicAdd(nhits,1)*(OW+1); hits[n]=W; for(uint i=0;i<OW;i++){uint v=0;for(uint b=0;b<4;b++)if(i*4+b<H)v|=own[i*4+b]<<(b*8);hits[n+1+i]=v;} } }
    barrier();
    if((s+1)%400==0){ for(uint m=L;m<=K;m+=LS){g[m]=clamp(g[m]+0.02*eta*acc[m],-12.0,12.0);acc[m]=0;a[m]=int(round(256*g[m]))+T0[m]+K2[m]*e[m];} build=true; barrier(); } }
  if(L==0){ for(uint i=0;i<OW;i++){uint v=0;for(uint b=0;b<4;b++)if(i*4+b<H)v|=own[i*4+b]<<(b*8);st[base+i]=v;} for(uint i=0;i<CW;i++){uint v=0;for(uint b=0;b<8;b++)if(i*8+b<=K)v|=uint(min(e[i*8+b],15))<<(b*4);st[base+OW+i]=v;} st[base+OW+CW]=x;st[base+OW+CW+1]=uint(bad);st[base+OW+CW+2]=nxt;atomicAdd(moves,steps); }
  for(uint m=L;m<=K;m+=LS)st[base+OW+CW+4+m]=floatBitsToUint(g[m]);
})";

struct Split{ Ostatok o; vector<int> Uh,Vh,Um,Vm,U2,V2; vector<float> g1; vector<vector<int>> nb; vector<int> want; vector<uint32_t> C; };   // want: capacity, bit 8 if exact
struct Hit{ int c; long id; shared_ptr<Split> sp; vector<int> own; };
struct Res{ int c; long id; int st; };                                                                                                            // st: 0 useless, 1 can be completed, 2 solved
struct Chain{ shared_ptr<Split> sp; long id=-1; int dead=0,miss=0,pend=0; uint64_t split=0,quiet=0; bool renew=true; };

int main(int ac,char**av){
  if(ac<3)return 2; const uint64_t seed=strtoull(av[1],0,10); const double lim=atof(av[2]); auto arg=[&](int i,double d){return ac>i?atof(av[i]):d;};
  const int NC=arg(3,24),ST=max(400,(int)arg(4,800)/400*400),NW=arg(5,4); const double frac=arg(6,.32); double T1=arg(7,0); const double T2a=arg(8,.72),kap=.2; const int SKIP=120; const bool more=getenv("MORE"); const int VAR=getenv("VAR")?atoi(getenv("VAR")):1;
  int r;if(scanf("%d",&r)!=1)return 2;vector<int>u(r),v(r);int LM=0;for(int&x:u){if(scanf("%d",&x)!=1)return 2;LM=max(LM,x);}for(int&x:v){if(scanf("%d",&x)!=1)return 2;LM=max(LM,x);}
  int na=0;if(scanf("%d",&na)!=1)return 2;const int k=r+na/2,N=max(LM,k);vector<int> cap(N+1,0);for(int m=1;m<=k;m++)cap[m]=2;for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
  vector<int> pu[2],pv[2];for(int x:u)pu[x&1].push_back(x);for(int x:v)pv[x&1].push_back(x);if(pu[0].size()!=pv[0].size()){puts("BADPARITY");return 2;}
  const int big=pu[1].size()>=pu[0].size(),sm=!big; vector<int> U1=pu[big],V1=pv[big];
  if(T1<=0)T1=min(.50,max(.39,.55-(4*k+1-400)*.0006));
  const int hh=(int)lrint(frac*U1.size()),H=(int)U1.size()-hh,KK=k+1,OW=(H+3)/4,CW=k/8+1,MW=(H+31)/32,LN=2*k+2,SZ=OW+CW+4+KK,TE=H*(H/2),CS=H+H*MW+4*KK; if(H>255||H<8||k>1000){puts("TOO BIG");return 2;}
  { const int ce=(int)lrint(.805*k); auto by=[&](int a,int b){return abs(a-ce)<abs(b-ce);}; sort(U1.begin(),U1.end());sort(V1.begin(),V1.end());sort(U1.begin(),U1.end(),by);sort(V1.begin(),V1.end(),by); }
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};

  // --- processor side ---
  mutex mx; condition_variable cv; deque<Hit> todo; deque<shared_ptr<Split>> stock; vector<Res> back; int making=0,wanted=NC; bool stop=false,hopeless=false; int nfound=0;
  atomic<long> cSplit{0},cFeas{0},cGood{0},cTest{0},cWrong{0}; atomic<double> tSplit{0},tTest{0},tFin{0}; auto plus=[](atomic<double>&x,double d){double o=x;while(!x.compare_exchange_weak(o,o+d));};
  Ostatok base; base.solve(k,u,v,cap,nullptr,[](int,int){return true;},1e-6,60,-1e9); // the whole problem: the start of all later solves
  auto makeSplit=[&]()->shared_ptr<Split>{ auto S=make_shared<Split>(); set<int> A,B;
    for(int tr=0;;tr++){ if(tr==12)return nullptr; const int ps=min<int>(U1.size(),2*hh); vector<int> Up(U1.begin(),U1.begin()+ps),Vp(V1.begin(),V1.begin()+ps);sort(Up.begin(),Up.end());sort(Vp.begin(),Vp.end());
      for(int q=0;q<20;q++){ S->Uh.clear();S->Vh.clear();int c=0;for(int i=0;i<hh;i++){int a=(int)((long long)i*ps/hh),b=(int)((long long)(i+1)*ps/hh);int x=Up[a+rg()%max(1,b-a)],y=Vp[a+rg()%max(1,b-a)];S->Uh.push_back(x);S->Vh.push_back(y);c+=((x&3)==1)-((y&3)==1);} if(abs(c)<=2)break; }
      A=set<int>(S->Uh.begin(),S->Uh.end());B=set<int>(S->Vh.begin(),S->Vh.end()); vector<char> hu(r),hv(r);for(int i=0;i<r;i++){hu[i]=A.count(u[i]);hv[i]=B.count(v[i]);} if(S->o.solve(k,u,v,cap,&base,[&](int i,int j){return hu[i]==hv[j];},1e-6,60,-1e9))break; }
    vector<float> next(KK,0);vector<vector<char>> may(N+1,vector<char>(N+1,0));for(size_t e=0;e<S->o.p.size();e++){int x=u[S->o.eu[e]],y=v[S->o.ev[e]];float p=S->o.p[e];if(p>.001f)may[x][y]=1;if((x&1)!=big||A.count(x)){next[S->o.es[e]]+=p;next[S->o.ed[e]]+=p;}}
    double mean=0;int cnt=0;for(int m=1;m<=k;m++)if(cap[m]>0){mean+=S->o.lm[m];cnt++;}mean/=cnt;
    for(int x:U1)if(!A.count(x))S->Um.push_back(x);for(int x:V1)if(!B.count(x))S->Vm.push_back(x);sort(S->Um.begin(),S->Um.end());sort(S->Vm.begin(),S->Vm.end());
    S->U2=S->Uh;S->U2.insert(S->U2.end(),pu[sm].begin(),pu[sm].end());S->V2=S->Vh;S->V2.insert(S->V2.end(),pv[sm].begin(),pv[sm].end());
    S->g1.assign(KK,0);S->want.assign(KK,256);S->nb.assign(H,{});S->C.assign(CS,0); uint32_t*C=S->C.data();
    for(int i=0;i<H;i++){C[i]=(uint32_t)S->Um[i]|(uint32_t)S->Vm[i]<<16;for(int j=0;j<H;j++)if(may[S->Um[i]][S->Vm[j]]){S->nb[i].push_back(j);C[H+i*MW+j/32]|=1u<<(j%32);}}
    for(int m=0;m<=k;m++){ double kk=1;float tau=m?cap[m]:0; const float s=m?next[m]:0; const bool soft=m&&s>.05f&&cap[m]>0; if(soft){double q=min<double>(s,cap[m]-.02),w=q*(1-q/cap[m]);kk=min(2.,kap/(2*max(w,.02)));tau=cap[m]-s;}
      S->want[m]=(m?cap[m]:0)|(soft?0:256); S->g1[m]=m&&cap[m]>0?max(-12.f,min(12.f,(float)(-.7*T1*(S->o.lm[m]-mean)))):0; int k2=(int)lrint(512*kk),tz=(int)lrint(k2*(.5-tau)); uint32_t*o=C+H+H*MW+m;o[0]=k2;memcpy(o+KK,&tz,4);o[2*KK]=S->want[m];memcpy(o+3*KK,&tau,4); }
    return S; };
  auto finish=[&](Hit&h)->int{ Split&S=*h.sp; vector<int> rest(N+1,0);for(int m=1;m<=k;m++)rest[m]=cap[m]; for(int i=0;i<H;i++){int x=S.Um[i],y=S.Vm[h.own[i]];rest[(x+y)/2]--;rest[abs(x-y)/2]--;}
    for(int m=0;m<=k;m++)if(rest[m]<0||((S.want[m]&256)&&rest[m]!=0)){cWrong++;return 0;}                                                      // the card and the processor must agree
    cTest++; double z=el(); Ostatok so; const bool can=so.solve(k,S.U2,S.V2,rest,&S.o,[](int,int){return true;},5e-5,50,-10)&&so.lnN>10; plus(tTest,el()-z); if(!can)return 0; cFeas++;
    if(so.spread>=max(50.,1.5*S.o.spread))return 1;
    vector<vector<char>> may(N+1,vector<char>(N+1,0));vector<float> even(N+1,0),g(N+1,0);vector<int> du(N+1,0),dv(N+1,0);for(size_t e=0;e<so.p.size();e++){int x=S.U2[so.eu[e]],y=S.V2[so.ev[e]];float p=so.p[e];if(p>.001f){may[x][y]=1;du[x]++;dv[y]++;}if((x&1)!=big){even[so.es[e]]+=p;even[so.ed[e]]+=p;}}
    for(int x:S.Uh)if(!du[x])return 1;for(int y:S.Vh)if(!dv[y])return 1; {double mean=0;int cnt=0;for(int m=1;m<=k;m++)if(rest[m]>0){mean+=so.lm[m];cnt++;}mean/=max(1,cnt);for(int m=1;m<=k;m++)if(rest[m]>0)g[m]=so.lm[m]-mean;} cGood++; z=el();
    vector<char> ha(N+1,1),all(N+1,1);vector<float> ta(N+1,0),ka(N+1,1.f),one(N+1,1.f);
    for(int m=1;m<=k;m++){ if(even[m]>.05f&&rest[m]>0)ha[m]=0; ta[m]=rest[m]-(ha[m]?0.f:even[m]); if(!ha[m]){double q=min<double>(even[m],rest[m]-.02),w=q*(1-q/rest[m]);ka[m]=min(2.,.2/(2*max(w,.02)));} }
    for(int rt=0;rt<2&&el()<lim;rt++){ const double Tr=max(.35,T2a-(rt?.15:0)); auto mult=[&](double T){vector<float> w(N+1,0);for(int m=1;m<=k;m++)w[m]=max(-25.f,min(25.f,(float)(-.7*T*g[m])));return w;};
      Eng F;F.init(S.Uh,S.Vh,N,rest,ha,ta,mult(Tr),ka,Tr,.06,&may); for(long q=0;q<160000&&F.bad;q++){if((q&1023)==0&&el()>=lim)break;F.step();if(F.bad>0&&F.bad<=4&&F.try_finish_rec(F.bad<=2?2:1))break;} if(F.bad)continue;
      vector<int> r2(N+1,0);vector<float> t2(N+1,0);bool ok=true;for(int m=1;m<=k;m++){r2[m]=rest[m]-F.c[m];ok&=r2[m]>=0;t2[m]=r2[m];} if(!ok)continue;
      set<vector<int>> had; const vector<float> g2=mult(.9);                                                                                 // VAR=v: up to v different endings, because the pairs of some cannot be turned into queens
      for(int t=0;t<2*VAR&&(int)had.size()<VAR&&el()<lim;t++){ Eng G;G.init(pu[sm],pv[sm],N,r2,all,t2,g2,one,.9,.05,&may); for(long q=0;q<(had.empty()?600000:60000)&&G.bad;q++){if((q&1023)==0&&el()>=lim)break;G.step();if(G.bad>0&&G.bad<=2&&G.try_finish_rec(1))break;} if(G.bad){if(had.empty())break;continue;} if(!had.insert(G.own).second)continue;
        lock_guard<mutex> lk(mx); if(stop)return 2; if(had.size()==1){nfound++;if(getenv("STAT"))fprintf(stderr,"try %.1f %.1f 1 %.3f %d\n",so.lnN,so.spread,el()-z,rt);} printf("FOUND sec=%.2f card spl=%ld tests=%ld feas=%ld hlth=%ld end=%zu\n",el(),(long)cSplit,(long)cTest,(long)cFeas,(long)cGood,had.size());
        for(int i=0;i<H;i++)printf("%d %d\n",S.Um[i],S.Vm[h.own[i]]);for(int i=0;i<F.h;i++)printf("%d %d\n",F.X[i],F.Y[i]);for(int i=0;i<G.h;i++)printf("%d %d\n",G.X[i],G.Y[i]);puts("");fflush(stdout); }
      if(had.empty())continue; if(!more)_exit(0); plus(tFin,el()-z); return 2; }
    plus(tFin,el()-z); if(getenv("STAT")){lock_guard<mutex> lk(mx);fprintf(stderr,"try %.1f %.1f 0 %.3f 2\n",so.lnN,so.spread,el()-z);} return 1; };
  auto worker=[&](int w){ rg.seed(seed*7919+13+1000003ull*(w+1)); unique_lock<mutex> lk(mx);
    while(!stop){ const bool need=(int)stock.size()+making<wanted;
      if(need&&(todo.empty()||making<max(1,NW/2))){ making++;lk.unlock();double z=el();auto S=makeSplit();plus(tSplit,el()-z);cSplit++;lk.lock();making--;if(S)stock.push_back(S);else if(cSplit>2*NW&&stock.empty()&&nfound==0)hopeless=true;cv.notify_all();continue; }
      if(!todo.empty()){ Hit h=move(todo.front());todo.pop_front();lk.unlock();int st=finish(h);lk.lock();back.push_back({h.c,h.id,st});continue; }
      cv.wait_for(lk,chrono::milliseconds(20)); } };
  vector<thread> pool;for(int w=0;w<NW;w++)pool.emplace_back(worker,w); auto quit=[&](int code){{lock_guard<mutex> lk(mx);stop=true;}cv.notify_all();for(auto&t:pool)t.join();return code;};

  // --- the card ---
  EGLDisplay dp=eglGetPlatformDisplay(EGL_PLATFORM_SURFACELESS_MESA,EGL_DEFAULT_DISPLAY,0); if(!eglInitialize(dp,0,0)){puts("NO EGL");return quit(3);} eglBindAPI(EGL_OPENGL_API); EGLint ca[]={EGL_CONTEXT_MAJOR_VERSION,4,EGL_CONTEXT_MINOR_VERSION,5,EGL_NONE};
  EGLContext cx=eglCreateContext(dp,EGL_NO_CONFIG_KHR,EGL_NO_CONTEXT,ca); if(!cx||!eglMakeCurrent(dp,EGL_NO_SURFACE,EGL_NO_SURFACE,cx)){puts("NO CONTEXT");return quit(3);}
  string src="#version 450\n"; auto def=[&](const char*n,long x){src+=string("#define ")+n+" "+to_string(x)+"u\n";}; def("H",H);def("K",k);def("OW",OW);def("CW",CW);def("MW",MW);def("SZ",SZ);def("TW",(TE+1)/2);def("LN",LN);def("SKIP",SKIP); src+=string("#define LS ")+(getenv("LS")?getenv("LS"):"256")+"\n"+SRC;
  const char*cs=src.c_str();char log_[4000];GLint okc;GLuint sh_=glCreateShader(GL_COMPUTE_SHADER);glShaderSource(sh_,1,&cs,0);glCompileShader(sh_);glGetShaderiv(sh_,GL_COMPILE_STATUS,&okc);if(!okc){glGetShaderInfoLog(sh_,4000,0,log_);puts(log_);return quit(3);}
  GLuint pr=glCreateProgram();glAttachShader(pr,sh_);glLinkProgram(pr);glGetProgramiv(pr,GL_LINK_STATUS,&okc);if(!okc){glGetProgramInfoLog(pr,4000,0,log_);puts(log_);return quit(3);} glUseProgram(pr);
  const int HC=NC*(ST/SKIP+2); vector<uint32_t> O(2+(size_t)HC*(OW+1),0); GLuint b[3];glGenBuffers(3,b); const size_t bytes[3]={(size_t)NC*SZ*4,(size_t)NC*CS*4,O.size()*4}; for(int i=0;i<3;i++){glBindBufferBase(GL_SHADER_STORAGE_BUFFER,i,b[i]);glBufferData(GL_SHADER_STORAGE_BUFFER,bytes[i],i==2?O.data():0,GL_DYNAMIC_COPY);}
  glUniform1f(glGetUniformLocation(pr,"T"),(float)T1);glUniform1ui(glGetUniformLocation(pr,"steps"),ST);glUniform1f(glGetUniformLocation(pr,"eta"),.03f);
  mt19937_64 r0(seed*2654435761ULL+97); vector<Chain> ch(NC); long ids=0; vector<uint32_t> s(SZ);
  auto start=[&](int c){ Split&S=*ch[c].sp; vector<int> own(H,-1),at(H,-1),ord(H);for(int i=0;i<H;i++)ord[i]=i;                                 // a random matching of allowed pairs
    for(int t=0;t<50;t++){ shuffle(ord.begin(),ord.end(),r0);fill(own.begin(),own.end(),-1);fill(at.begin(),at.end(),-1);bool ok=true;
      for(int i:ord){vector<char> vis(H,0);auto aug=[&](auto&&self,int q)->bool{int n=S.nb[q].size(),f=n?r0()%n:0;for(int z=0;z<n;z++){int y=S.nb[q][(z+f)%n];if(vis[y])continue;vis[y]=1;if(at[y]<0||self(self,at[y])){at[y]=q;own[q]=y;return true;}}return false;};if(!aug(aug,i)){ok=false;break;}} if(!ok)continue;
      vector<int> n(KK,0);for(int i=0;i<H;i++){n[(S.Um[i]+S.Vm[own[i]])/2]++;n[abs(S.Um[i]-S.Vm[own[i]])/2]++;} int bad=0;for(int m=0;m<=k;m++){int q=S.want[m];bad+=(q&256)?abs(n[m]-(q&255)):max(0,n[m]-q);ok&=n[m]<15;} if(!ok)continue;
      fill(s.begin(),s.end(),0);for(int i=0;i<H;i++)s[i/4]|=(uint32_t)own[i]<<(i%4*8);for(int m=0;m<=k;m++)s[OW+m/8]|=(uint32_t)n[m]<<(m%8*4);s[OW+CW]=(uint32_t)r0()|1;s[OW+CW+1]=bad;memcpy(&s[OW+CW+4],S.g1.data(),KK*4);
      glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*SZ*4,SZ*4,s.data()); ch[c].id=ids++;ch[c].miss=ch[c].pend=0;ch[c].quiet=0; return true; } return false; };
  auto give=[&](int c,shared_ptr<Split> S){ ch[c].sp=S;ch[c].dead=0;ch[c].split=0; if(!start(c))return false; glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[1]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*CS*4,CS*4,S->C.data()); return true; };
  { unique_lock<mutex> lk(mx);while((int)stock.size()<min(NC,NW)&&!hopeless&&el()<lim)cv.wait_for(lk,chrono::milliseconds(20)); if(stock.empty()){lk.unlock();puts("NONE");return quit(1);} vector<shared_ptr<Split>> S(stock.begin(),stock.end());stock.clear(); // the first splits are shared until there are enough
    lk.unlock();for(int c=0;c<NC;c++){if(!give(c,S[c%S.size()])){puts("NO START");return quit(3);}ch[c].renew=c>=(int)S.size();} }
  const double tst=el(); const uint64_t SPLIT=arg(9,1.8e6),QUIET=arg(10,6e5); uint64_t mv=0;long nh=0,drop=0,restarts=0,rounds=0;double busy=0;
  while(el()<lim){ vector<Res> R; { lock_guard<mutex> lk(mx);R.swap(back); }
    for(auto&q:R)if(ch[q.c].id==q.id){Chain&c=ch[q.c];c.pend--;c.miss=q.st?0:c.miss+1;if(q.st==2)c.renew=true;}
    int want=2; for(int i=0;i<NC;i++){ Chain&c=ch[i]; const bool deadb=c.miss>=40||c.quiet>QUIET; if(deadb)c.dead++; if(c.dead>=2||c.split>SPLIT)c.renew=true;
      if(c.renew){ shared_ptr<Split> S;{lock_guard<mutex> lk(mx);if(!stock.empty()){S=stock.front();stock.pop_front();}} if(S&&give(i,S)){c.renew=false;continue;} want++; } if(deadb){start(i);restarts++;} }
    { lock_guard<mutex> lk(mx);wanted=want; }
    O[0]=O[1]=0;glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,8,O.data()); double q0=el();glDispatchCompute(NC,1,1);glMemoryBarrier(GL_ALL_BARRIER_BITS);glFinish();busy+=el()-q0;rounds++;
    glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,8,O.data()); const int n=min<int>(O[0],HC);mv+=O[1]; if(n)glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,8,(size_t)n*(OW+1)*4,O.data()+2); for(auto&c:ch){c.split+=ST;c.quiet+=ST;}
    vector<Hit> nw;for(int i=0;i<n;i++){const uint32_t*q=&O[2+(size_t)i*(OW+1)];Chain&c=ch[q[0]];c.quiet=0;nh++;if(c.pend>=3){drop++;continue;}c.pend++;Hit h{(int)q[0],c.id,c.sp,vector<int>(H)};for(int j=0;j<H;j++)h.own[j]=(q[1+j/4]>>(j%4*8))&255;nw.push_back(move(h));}
    if(!nw.empty()){ {lock_guard<mutex> lk(mx);for(auto&h:nw)todo.push_back(move(h));} cv.notify_all(); } }
  const double tt=el(); quit(0);
  fprintf(stderr,"card: H %d, %d chains, %d workers, start %.1f s, solutions %d in %.1f s | moves/s %.2e, %.0f ms per round, card busy %.0f%% | hits %ld, dropped %ld, tested %ld, feasible %ld, good %ld, WRONG %ld | splits %ld, restarts %ld | worker seconds: splits %.1f, tests %.1f, stage 2 %.1f of %.1f\n",
    H,NC,NW,tst,nfound,tt,mv/(tt-tst),1000*busy/max(1L,rounds),100*busy/(tt-tst),nh,drop,(long)cTest,(long)cFeas,(long)cGood,(long)cWrong,(long)cSplit,restarts,(double)tSplit,(double)tTest,(double)tFin,NW*tt);
  if(!nfound)puts("NONE"); return nfound?0:1; }

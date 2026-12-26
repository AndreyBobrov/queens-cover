// The three-stage search of chasti_peel.cpp (Gemini) with stages 1 and 2 on the graphics card (OpenGL 4.5 compute shader, method of karta2.cpp).
// Stage 1: every chain has its own random split of the odd labels and never stops; each time all violations vanish it writes its assignment to a list.
// Processor threads test these leftovers (ostatok.h) and prepare new splits. Stage 2: good leftovers go back to the card, a few chains each; a chain
// one exchange away from a solution takes it at once. The processor adds the even pairs, and does stage 2 itself when more leftovers wait than the card can take.
// args: seed seconds [chains=24 steps=800 workers=4 chains2=96 steps2=1600 T1=0(auto) T2=0.72 frac=0.32]; chains2=0: stage 2 on the processor only
// stdin and output as chasti_peel; MORE=1 keeps searching after a solution, VAR=v prints up to v endings of each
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
#include <malloc.h>
static const char*SRC=R"(
layout(local_size_x=LS) in;
struct Inst{uint pq[H]; uint may[H*MW]; int K2[K+1]; int T0[K+1]; int cap[K+1]; float tau[K+1];};
layout(std430,binding=0) buffer St{uint st[];};            // per chain: own (4 per word), counts (8 per word), rng, violations, steps to skip, temperature, multipliers
layout(std430,binding=1) readonly buffer Co{Inst co[];};   // per chain: its split
layout(std430,binding=2) buffer Ou{uint nhits; uint moves; uint hits[];};   // a hit: chain, own
shared uint tab[TW]; shared uint own[H]; shared uint uv[H]; shared uint hl[H]; shared int rem[H]; shared int a[K+1]; shared int e[K+1]; shared int K2[K+1]; shared int T0[K+1]; shared float acc[K+1]; shared float g[K+1]; shared uint at[LN]; shared uint may[H*MW];
shared uint key; shared uint win; shared int bad; shared uint seed; shared uint ch[8]; shared int dl[8];
uniform float eta; uniform uint steps;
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
void report(){ uint n=atomicAdd(nhits,1)*(OW+1); hits[n]=W; for(uint i=0;i<OW;i++){uint v=0;for(uint b=0;b<4;b++)if(i*4+b<H)v|=own[i*4+b]<<(b*8);hits[n+1+i]=v;} }
#if STAGE==2
shared uint fin;
bool solves(uint I,uint J){ int ui=int(uv[I]&0xffffu),vi=int(uv[I]>>16),uj=int(uv[J]&0xffffu),vj=int(uv[J]>>16); uint m[8]={hl[I]&0xffffu,hl[I]>>16,hl[J]&0xffffu,hl[J]>>16,uint(ui+vj)>>1,uint(abs(ui-vj))>>1,uint(uj+vi)>>1,uint(abs(uj-vi))>>1};
  if(max(m[4],m[6])>K||min(m[5],m[7])==0)return false; int b=bad;
  for(int q=0;q<8;q++){ bool first=true;int d=0;for(int p=0;p<8;p++)if(m[p]==m[q]){if(p<q)first=false;d+=p<4?-1:1;} if(first&&d!=0){int w=co[W].cap[m[q]],n=e[m[q]];b+=(w&256)!=0?abs(n+d-(w&255))-abs(n-(w&255)):max(0,n+d-w)-max(0,n-w);} }
  return b==0; }
#endif
void main(){
  uint L=gl_LocalInvocationID.x,base=W*SZ; uint nxt=st[base+OW+CW+2]; T256=256.0*uintBitsToFloat(st[base+OW+CW+3]);
  for(uint i=L;i<LN;i+=LS)at[i]=255u; for(uint i=L;i<TW;i+=LS)tab[i]=0xC350C350u; for(uint i=L;i<H*MW;i+=LS)may[i]=co[W].may[i];
  for(uint m=L;m<=K;m+=LS){K2[m]=co[W].K2[m];T0[m]=co[W].T0[m];e[m]=int((st[base+OW+(m>>3)]>>((m&7)*4))&15u);acc[m]=0;g[m]=uintBitsToFloat(st[base+OW+CW+4+m]);a[m]=int(round(256*g[m]))+T0[m]+K2[m]*e[m];}
  if(L==0){seed=st[base+OW+CW];bad=int(st[base+OW+CW+1]);key=0xffffffffu;
#if STAGE==2
    fin=0xffffffffu;
#endif
  } barrier(); for(uint i=L;i<H;i+=LS)put(i,(st[base+(i>>2)]>>((i&3)*8))&255u); barrier();
  uint x=(seed^(L*0x9E3779B9u))*0x85EBCA6Bu|1u; bool build=true,run=STAGE==1||bad!=0; uint done=0;
  for(uint s=0;s<steps&&run;s++){ done++;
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
#if STAGE==1
    if(nxt>0)nxt--; else if(bad==0){ nxt=SKIP; if(L==0)report(); }
#else
    if(bad==0){ if(L==0)report(); run=false; }
    else if(bad<=4){ barrier(); for(uint z=L;z<H*(H/2);z+=LS){uint i=z%H,j=i+z/H+1;if(j>=H)j-=H;if(solves(i,j))atomicMin(fin,i<<16|j);} barrier();         // one exchange away from a solution?
      if(fin!=0xffffffffu){ if(L==0){uint i=fin>>16,j=fin&0xffffu,q=own[i];own[i]=own[j];own[j]=q;bad=0;report();} run=false; } }
#endif
    barrier();
    if((s+1)%400==0){ for(uint m=L;m<=K;m+=LS){g[m]=clamp(g[m]+0.02*eta*acc[m],-12.0,12.0);acc[m]=0;a[m]=int(round(256*g[m]))+T0[m]+K2[m]*e[m];} build=true; barrier(); } }
  if(L==0){ for(uint i=0;i<OW;i++){uint v=0;for(uint b=0;b<4;b++)if(i*4+b<H)v|=own[i*4+b]<<(b*8);st[base+i]=v;} for(uint i=0;i<CW;i++){uint v=0;for(uint b=0;b<8;b++)if(i*8+b<=K)v|=uint(min(e[i*8+b],15))<<(b*4);st[base+OW+i]=v;} st[base+OW+CW]=x;st[base+OW+CW+1]=uint(bad);st[base+OW+CW+2]=nxt;atomicAdd(moves,done); }
  for(uint m=L;m<=K;m+=LS)st[base+OW+CW+4+m]=floatBitsToUint(g[m]);
})";

struct Split{ Ostatok o; vector<int> Uh,Vh,Um,Vm,U2,V2; vector<float> g1; vector<vector<int>> nb; vector<int> want; vector<uint32_t> C; };   // want: capacity, bit 8 if exact
struct Hit{ int c; long id; shared_ptr<Split> sp; vector<int> own; };
struct Job{ Hit h; vector<int> rest; vector<vector<char>> may; vector<char> hard; vector<float> tau,kap,g; vector<vector<int>> nb; vector<int> want,own2; vector<uint32_t> C; int slots=0; bool solved=false; };   // a leftover worth stage 2
struct Res{ int c; long id; int st; };                                                                                                            // st: 0 useless, 1 can be completed, 2 solved
struct Chain{ shared_ptr<Split> sp; long id=-1; int dead=0,miss=0,pend=0; uint64_t split=0,quiet=0; bool renew=true; };
struct Slot{ shared_ptr<Job> job; long steps=0; };
struct Part{ int H,OW,CW,MW,SZ,CS,n,steps,cap; GLuint pr=0,b[3]; vector<uint32_t> O;                                                                // one of the two card programs with its buffers
  Part(int h,int k,int n_,int st,int hits):H(h),OW((h+3)/4),CW(k/8+1),MW((h+31)/32),SZ(OW+CW+4+k+1),CS(h+h*MW+4*(k+1)),n(n_),steps(st),cap(hits),O(2+(size_t)hits*(OW+1),0){}
  bool build(int stage,int k,int skip,float eta){ string src="#version 450\n"; auto def=[&](const char*a,long x,const char*u="u"){src+=string("#define ")+a+" "+to_string(x)+u+"\n";}; def("STAGE",stage,"");def("H",H);def("K",k);def("OW",OW);def("CW",CW);def("MW",MW);def("SZ",SZ);def("TW",(H*(H/2)+1)/2);def("LN",2*k+2);def("SKIP",skip);const char*ls=getenv(stage==1?"LS1":"LS2");src+=string("#define LS ")+(ls?ls:stage==1?"256":"128")+"\n"+SRC;
    const char*cs=src.c_str();char log_[4000];GLint ok;GLuint s=glCreateShader(GL_COMPUTE_SHADER);glShaderSource(s,1,&cs,0);glCompileShader(s);glGetShaderiv(s,GL_COMPILE_STATUS,&ok);if(!ok){glGetShaderInfoLog(s,4000,0,log_);puts(log_);return false;}
    pr=glCreateProgram();glAttachShader(pr,s);glLinkProgram(pr);glGetProgramiv(pr,GL_LINK_STATUS,&ok);if(!ok){glGetProgramInfoLog(pr,4000,0,log_);puts(log_);return false;}
    glUseProgram(pr);glUniform1ui(glGetUniformLocation(pr,"steps"),steps);glUniform1f(glGetUniformLocation(pr,"eta"),eta);
    glGenBuffers(3,b);const size_t bytes[3]={(size_t)n*SZ*4,(size_t)n*CS*4,O.size()*4};for(int i=0;i<3;i++){vector<char> z(bytes[i],0);glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[i]);glBufferData(GL_SHADER_STORAGE_BUFFER,bytes[i],z.data(),GL_DYNAMIC_COPY);} return true; }
  void put(int c,const vector<uint32_t>&st,const vector<uint32_t>*C){ glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*SZ*4,SZ*4,st.data());if(C){glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[1]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*CS*4,CS*4,C->data());} }
  void begin(){ glUseProgram(pr);for(int i=0;i<3;i++)glBindBufferBase(GL_SHADER_STORAGE_BUFFER,i,b[i]);O[0]=O[1]=0;glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,8,O.data());glDispatchCompute(n,1,1);glMemoryBarrier(GL_ALL_BARRIER_BITS); }
  int end(){ glFinish();glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,8,O.data());const int h=min<int>(O[0],cap);if(h)glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,8,(size_t)h*(OW+1)*4,O.data()+2);return h; }
  pair<int,vector<int>> hit(int i){ const uint32_t*q=&O[2+(size_t)i*(OW+1)];vector<int> o(H);for(int j=0;j<H;j++)o[j]=(q[1+j/4]>>(j%4*8))&255;return {(int)q[0],o}; } };

int main(int ac,char**av){
  if(ac<3)return 2; mallopt(M_MMAP_THRESHOLD,1<<30);mallopt(M_TRIM_THRESHOLD,1<<30);                                                                  // the tests reuse their memory instead of asking the system each time
  const uint64_t seed=strtoull(av[1],0,10); const double lim=atof(av[2]); auto arg=[&](int i,double d){return ac>i?atof(av[i]):d;};
  const int NC=arg(3,24),ST=max(400,(int)arg(4,800)/400*400),NW=arg(5,4),NC2=arg(6,96),ST2=max(400,(int)arg(7,1600)/400*400); double T1=arg(8,0); const double T2=arg(9,.72),frac=arg(10,.32); const int SKIP=120;
  const long BUD=getenv("BUD")?atol(getenv("BUD")):160000; const int REP=getenv("REP")?atoi(getenv("REP")):2; const bool more=getenv("MORE"); const int VAR=getenv("VAR")?atoi(getenv("VAR")):1;   // stage 2 on the card: REP chains per leftover, BUD steps each
  int r;if(scanf("%d",&r)!=1)return 2;vector<int>u(r),v(r);int LM=0;for(int&x:u){if(scanf("%d",&x)!=1)return 2;LM=max(LM,x);}for(int&x:v){if(scanf("%d",&x)!=1)return 2;LM=max(LM,x);}
  int na=0;if(scanf("%d",&na)!=1)return 2;const int k=r+na/2,N=max(LM,k),KK=k+1;vector<int> cap(N+1,0);for(int m=1;m<=k;m++)cap[m]=2;for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
  vector<int> pu[2],pv[2];for(int x:u)pu[x&1].push_back(x);for(int x:v)pv[x&1].push_back(x);if(pu[0].size()!=pv[0].size()){puts("BADPARITY");return 2;}
  const int big=pu[1].size()>=pu[0].size(),sm=!big; vector<int> U1=pu[big],V1=pv[big]; if(T1<=0)T1=min(.50,max(.39,.55-(4*k+1-400)*.0006));
  const int hh=(int)lrint(frac*U1.size()),H=(int)U1.size()-hh; if(H>255||hh<8||k>1000){puts("TOO BIG");return 2;}
  { const int ce=(int)lrint(.805*k); auto by=[&](int a,int b){return abs(a-ce)<abs(b-ce);}; sort(U1.begin(),U1.end());sort(V1.begin(),V1.end());sort(U1.begin(),U1.end(),by);sort(V1.begin(),V1.end(),by); }
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};

  // --- common to both stages: the instance and a random starting state for the card
  auto instance=[&](const vector<int>&U,const vector<int>&V,const vector<vector<char>>&may,const vector<int>&want,const vector<float>&kap,const vector<float>&tau,vector<vector<int>>&nb){ const int h=U.size(),MW=(h+31)/32; vector<uint32_t> C(h+h*MW+4*KK,0); nb.assign(h,{});
    for(int i=0;i<h;i++){C[i]=(uint32_t)U[i]|(uint32_t)V[i]<<16;for(int j=0;j<h;j++)if(may[U[i]][V[j]]){nb[i].push_back(j);C[h+i*MW+j/32]|=1u<<(j%32);}}
    for(int m=0;m<=k;m++){const int k2=(int)lrint(512*kap[m]),tz=(int)lrint(k2*(.5-tau[m]));uint32_t*o=&C[h+h*MW+m];o[0]=k2;memcpy(o+KK,&tz,4);o[2*KK]=want[m];memcpy(o+3*KK,&tau[m],4);} return C; };
  auto state=[&](const vector<int>&U,const vector<int>&V,const vector<vector<int>>&nb,const vector<int>&want,const vector<float>&g,float T){ const int h=U.size(),OW=(h+3)/4,CW=k/8+1; vector<uint32_t> s; vector<int> own(h),at(h),ord(h);for(int i=0;i<h;i++)ord[i]=i;   // a random matching of allowed pairs
    for(int t=0;t<50;t++){ shuffle(ord.begin(),ord.end(),rg);fill(own.begin(),own.end(),-1);fill(at.begin(),at.end(),-1);bool ok=true;
      for(int i:ord){vector<char> vis(h,0);auto aug=[&](auto&&self,int q)->bool{int n=nb[q].size(),f=n?rg()%n:0;for(int z=0;z<n;z++){int y=nb[q][(z+f)%n];if(vis[y])continue;vis[y]=1;if(at[y]<0||self(self,at[y])){at[y]=q;own[q]=y;return true;}}return false;};if(!aug(aug,i)){ok=false;break;}} if(!ok)continue;
      vector<int> n(KK,0);for(int i=0;i<h;i++){n[(U[i]+V[own[i]])/2]++;n[abs(U[i]-V[own[i]])/2]++;} int bad=0;for(int m=0;m<=k;m++){const int q=want[m];bad+=(q&256)?abs(n[m]-(q&255)):max(0,n[m]-q);ok&=n[m]<15;} if(!ok)continue;
      s.assign(OW+CW+4+KK,0);for(int i=0;i<h;i++)s[i/4]|=(uint32_t)own[i]<<(i%4*8);for(int m=0;m<=k;m++)s[OW+m/8]|=(uint32_t)n[m]<<(m%8*4);s[OW+CW]=(uint32_t)rg()|1;s[OW+CW+1]=bad;memcpy(&s[OW+CW+3],&T,4);memcpy(&s[OW+CW+4],g.data(),KK*4);return s; } return s; };
  auto soft=[&](float s,int c,float&kap,float&tau){const double q=min<double>(s,c-.02),w=q*(1-q/c);kap=min(2.,.2/(2*max(w,.02)));tau=c-s;};
  auto mult=[&](const vector<float>&g,double T,float m){vector<float> w(N+1,0);for(int i=1;i<=k;i++)w[i]=max(-m,min(m,(float)(-.7*T*g[i])));return w;};

  // --- processor side ---
  mutex mx; condition_variable cv; deque<Hit> todo; deque<shared_ptr<Job>> jobs,ends; deque<shared_ptr<Split>> stock; vector<Res> back; int making=0,wanted=NC; bool stop=false,hopeless=false; int nfound=0;
  atomic<long> cSplit{0},cFeas{0},cGood{0},cTest{0},cWrong{0},cCpu{0},cCard{0},fCpu{0},fCard{0}; atomic<double> tSplit{0},tTest{0},tFin{0},tEnd{0}; auto plus=[](atomic<double>&x,double d){double o=x;while(!x.compare_exchange_weak(o,o+d));};
  Ostatok base; base.solve(k,u,v,cap,nullptr,[](int,int){return true;},1e-6,60,-1e9); // the whole problem: the start of all later solves
  auto makeSplit=[&]()->shared_ptr<Split>{ auto S=make_shared<Split>(); set<int> A,B;
    for(int tr=0;;tr++){ if(tr==12)return nullptr; const int ps=min<int>(U1.size(),2*hh); vector<int> Up(U1.begin(),U1.begin()+ps),Vp(V1.begin(),V1.begin()+ps);sort(Up.begin(),Up.end());sort(Vp.begin(),Vp.end());
      for(int q=0;q<20;q++){ S->Uh.clear();S->Vh.clear();int c=0;for(int i=0;i<hh;i++){int a=(int)((long long)i*ps/hh),b=(int)((long long)(i+1)*ps/hh);int x=Up[a+rg()%max(1,b-a)],y=Vp[a+rg()%max(1,b-a)];S->Uh.push_back(x);S->Vh.push_back(y);c+=((x&3)==1)-((y&3)==1);} if(abs(c)<=2)break; }
      A=set<int>(S->Uh.begin(),S->Uh.end());B=set<int>(S->Vh.begin(),S->Vh.end()); vector<char> hu(r),hv(r);for(int i=0;i<r;i++){hu[i]=A.count(u[i]);hv[i]=B.count(v[i]);} if(S->o.solve(k,u,v,cap,&base,[&](int i,int j){return hu[i]==hv[j];},1e-6,60,-1e9))break; }
    vector<float> next(KK,0),kap(KK,1.f),tau(KK,0),g(KK,0);vector<vector<char>> may(N+1,vector<char>(N+1,0));for(size_t e=0;e<S->o.p.size();e++){int x=u[S->o.eu[e]],y=v[S->o.ev[e]];float p=S->o.p[e];if(p>.001f)may[x][y]=1;if((x&1)!=big||A.count(x)){next[S->o.es[e]]+=p;next[S->o.ed[e]]+=p;}}
    double mean=0;int cnt=0;for(int m=1;m<=k;m++)if(cap[m]>0){mean+=S->o.lm[m];cnt++;}mean/=cnt;for(int m=1;m<=k;m++)if(cap[m]>0)g[m]=S->o.lm[m]-mean;
    for(int x:U1)if(!A.count(x))S->Um.push_back(x);for(int x:V1)if(!B.count(x))S->Vm.push_back(x);sort(S->Um.begin(),S->Um.end());sort(S->Vm.begin(),S->Vm.end());
    S->U2=S->Uh;S->U2.insert(S->U2.end(),pu[sm].begin(),pu[sm].end());S->V2=S->Vh;S->V2.insert(S->V2.end(),pv[sm].begin(),pv[sm].end());
    S->g1=mult(g,T1,12);S->want.assign(KK,256);for(int m=1;m<=k;m++){const bool sf=next[m]>.05f&&cap[m]>0;tau[m]=cap[m];if(sf)soft(next[m],cap[m],kap[m],tau[m]);S->want[m]=cap[m]|(sf?0:256);} S->C=instance(S->Um,S->Vm,may,S->want,kap,tau,S->nb); return S; };
  auto test=[&](Hit&h,int&st)->shared_ptr<Job>{ Split&S=*h.sp; st=0; vector<int> rest(N+1,0);for(int m=1;m<=k;m++)rest[m]=cap[m]; for(int i=0;i<H;i++){int x=S.Um[i],y=S.Vm[h.own[i]];rest[(x+y)/2]--;rest[abs(x-y)/2]--;}
    for(int m=0;m<=k;m++)if(rest[m]<0||((S.want[m]&256)&&rest[m]!=0)){cWrong++;return nullptr;}                                                 // the card and the processor must agree
    cTest++; double z=el(); Ostatok so; const bool can=so.solve(k,S.U2,S.V2,rest,&S.o,[](int,int){return true;},5e-5,50,-10)&&so.lnN>10; plus(tTest,el()-z); if(!can)return nullptr; cFeas++; st=1; if(so.spread>=max(50.,1.5*S.o.spread))return nullptr;
    auto J=make_shared<Job>(); J->may.assign(N+1,vector<char>(N+1,0));vector<float> even(N+1,0);vector<int> du(N+1,0),dv(N+1,0);for(size_t e=0;e<so.p.size();e++){int x=S.U2[so.eu[e]],y=S.V2[so.ev[e]];float p=so.p[e];if(p>.001f){J->may[x][y]=1;du[x]++;dv[y]++;}if((x&1)!=big){even[so.es[e]]+=p;even[so.ed[e]]+=p;}}
    for(int x:S.Uh)if(!du[x])return nullptr;for(int y:S.Vh)if(!dv[y])return nullptr; cGood++;
    J->g.assign(N+1,0);{double mean=0;int cnt=0;for(int m=1;m<=k;m++)if(rest[m]>0){mean+=so.lm[m];cnt++;}mean/=max(1,cnt);for(int m=1;m<=k;m++)if(rest[m]>0)J->g[m]=so.lm[m]-mean;}
    J->hard.assign(N+1,1);J->tau.assign(N+1,0);J->kap.assign(N+1,1.f);J->want.assign(KK,256);for(int m=1;m<=k;m++){J->tau[m]=rest[m];if(even[m]>.05f&&rest[m]>0){J->hard[m]=0;soft(even[m],rest[m],J->kap[m],J->tau[m]);}J->want[m]=rest[m]|(J->hard[m]?256:0);}
    J->rest=rest; if(NC2)J->C=instance(S.Uh,S.Vh,J->may,J->want,J->kap,J->tau,J->nb); J->h=move(h); return J; };
  auto byhand=[&](Job&J){ Split&S=*J.h.sp; double z=el(); cCpu++; bool ok=false; for(int rt=0;rt<2&&el()<lim&&!ok;rt++){ const double T=max(.35,T2-(rt?.15:0)); Eng F;F.init(S.Uh,S.Vh,N,J.rest,J.hard,J.tau,mult(J.g,T,25),J.kap,T,.06,&J.may);                  // stage 2 on the processor
      for(long q=0;q<160000&&F.bad;q++){if((q&1023)==0&&el()>=lim)break;F.step();if(F.bad>0&&F.bad<=4&&F.try_finish_rec(F.bad<=2?2:1))break;} if(!F.bad){J.own2=F.own;ok=true;} } plus(tFin,el()-z);fCpu+=ok;return ok; };
  auto endings=[&](Job&J){ Split&S=*J.h.sp; double z=el(); vector<int> r2=J.rest;for(int i=0;i<hh;i++){int x=S.Uh[i],y=S.Vh[J.own2[i]];r2[(x+y)/2]--;r2[abs(x-y)/2]--;} for(int m=0;m<=k;m++)if(r2[m]<0||((J.want[m]&256)&&r2[m]!=0)){cWrong++;return;}
    vector<float> t2(r2.begin(),r2.end()),one(N+1,1.f);const vector<char> all(N+1,1);const vector<float> g2=mult(J.g,.9,25); set<vector<int>> had;                                                            // VAR=v: up to v different endings, because the pairs of some cannot be turned into queens
    for(int t=0;t<2*VAR&&(int)had.size()<VAR&&el()<lim;t++){ Eng G;G.init(pu[sm],pv[sm],N,r2,all,t2,g2,one,.9,.05,&J.may); for(long q=0;q<(had.empty()?600000:60000)&&G.bad;q++){if((q&1023)==0&&el()>=lim)break;G.step();if(G.bad>0&&G.bad<=2&&G.try_finish_rec(1))break;} if(G.bad){if(had.empty())break;continue;} if(!had.insert(G.own).second)continue;
      lock_guard<mutex> lk(mx); if(stop)return; if(had.size()==1)nfound++; printf("FOUND sec=%.2f card spl=%ld tests=%ld feas=%ld hlth=%ld end=%zu\n",el(),(long)cSplit,(long)cTest,(long)cFeas,(long)cGood,had.size());
      for(int i=0;i<H;i++)printf("%d %d\n",S.Um[i],S.Vm[J.h.own[i]]);for(int i=0;i<hh;i++)printf("%d %d\n",S.Uh[i],S.Vh[J.own2[i]]);for(int i=0;i<G.h;i++)printf("%d %d\n",G.X[i],G.Y[i]);puts("");fflush(stdout); }
    plus(tEnd,el()-z); if(!had.empty()&&!more)_exit(0); if(!had.empty()){lock_guard<mutex> lk(mx);back.push_back({J.h.c,J.h.id,2});} };
  const size_t LINE=NC2?NC2/REP:0;                                                                                                              // leftovers waiting for the card; beyond this the processor helps
  auto worker=[&](int w){ rg.seed(seed*7919+13+1000003ull*(w+1)); unique_lock<mutex> lk(mx);
    while(!stop){ const bool need=(int)stock.size()+making<wanted;
      if(!ends.empty()){ auto J=ends.front();ends.pop_front();lk.unlock();endings(*J);lk.lock();continue; }
      if(need&&(todo.empty()||making<max(1,NW/2))){ making++;lk.unlock();double z=el();auto S=makeSplit();plus(tSplit,el()-z);cSplit++;lk.lock();making--;if(S)stock.push_back(S);else if(cSplit>2*NW&&stock.empty()&&nfound==0)hopeless=true;cv.notify_all();continue; }
      if(jobs.size()>LINE||(jobs.size()>(NC2?4:0)&&todo.empty())){ auto J=jobs.back();jobs.pop_back();lk.unlock();const bool ok=byhand(*J);if(ok)endings(*J);lk.lock();continue; }
      if(!todo.empty()){ Hit h=move(todo.front());todo.pop_front();lk.unlock();const int c=h.c;const long id=h.id;int st;auto J=test(h,st);lk.lock();back.push_back({c,id,st});if(J)jobs.push_back(J);continue; }
      cv.wait_for(lk,chrono::milliseconds(5)); } };
  vector<thread> pool;for(int w=0;w<NW;w++)pool.emplace_back(worker,w); auto quit=[&](int code){{lock_guard<mutex> lk(mx);stop=true;}cv.notify_all();for(auto&t:pool)t.join();return code;};

  // --- the card ---
  EGLDisplay dp=eglGetPlatformDisplay(EGL_PLATFORM_SURFACELESS_MESA,EGL_DEFAULT_DISPLAY,0); if(!eglInitialize(dp,0,0)){puts("NO EGL");return quit(3);} eglBindAPI(EGL_OPENGL_API); EGLint ca[]={EGL_CONTEXT_MAJOR_VERSION,4,EGL_CONTEXT_MINOR_VERSION,5,EGL_NONE};
  EGLContext cx=eglCreateContext(dp,EGL_NO_CONFIG_KHR,EGL_NO_CONTEXT,ca); if(!cx||!eglMakeCurrent(dp,EGL_NO_SURFACE,EGL_NO_SURFACE,cx)){puts("NO CONTEXT");return quit(3);}
  Part A(H,k,NC,ST,NC*(ST/SKIP+2)),B(hh,k,max(1,NC2),ST2,max(1,NC2)); if(!A.build(1,k,SKIP,.03f)||(NC2&&!B.build(2,k,SKIP,.06f)))return quit(3);
  rg.seed(seed*2654435761ULL+97); vector<Chain> ch(NC); vector<Slot> sl(NC2); long ids=0;
  auto start=[&](int c,bool fresh){ Split&S=*ch[c].sp; auto s=state(S.Um,S.Vm,S.nb,S.want,S.g1,(float)T1); if(s.empty())return false; A.put(c,s,fresh?&S.C:0); ch[c].id=ids++;ch[c].miss=ch[c].pend=0;ch[c].quiet=0;return true; };
  auto give=[&](int c,shared_ptr<Split> S){ ch[c].sp=S;ch[c].dead=0;ch[c].split=0;return start(c,true); };
  { unique_lock<mutex> lk(mx);while((int)stock.size()<min(NC,NW)&&!hopeless&&el()<lim)cv.wait_for(lk,chrono::milliseconds(20)); if(stock.empty()){lk.unlock();puts("NONE");return quit(1);} vector<shared_ptr<Split>> S(stock.begin(),stock.end());stock.clear(); // the first splits are shared until there are enough
    lk.unlock();for(int c=0;c<NC;c++){if(!give(c,S[c%S.size()])){puts("NO START");return quit(3);}ch[c].renew=c>=(int)S.size();} }
  const double tst=el(); const uint64_t SPLIT=1800000,QUIET=600000; const size_t ENOUGH=6*NW;const int PEND=5; /* leftovers kept waiting for the test, in all and per chain */ uint64_t mv1=0,mv2=0;long nh=0,drop=0,restarts=0,r1=0,r2=0;double b1=0,b2=0; vector<int> freeS;for(int i=0;i<NC2;i++)freeS.push_back(i);
  while(el()<lim){ vector<Res> R; size_t waiting; vector<shared_ptr<Job>> nj; { lock_guard<mutex> lk(mx);R.swap(back);waiting=todo.size();while(!jobs.empty()&&(nj.size()+1)*REP<=freeS.size()){nj.push_back(jobs.front());jobs.pop_front();} }
    for(auto&q:R)if(ch[q.c].id==q.id){Chain&c=ch[q.c];if(q.st<2)c.pend--;c.miss=q.st?0:c.miss+1;if(q.st==2)c.renew=true;}
    for(auto&J:nj){ cCard++; const auto g=mult(J->g,T2,12); for(int q=0;q<REP;q++){auto s=state(J->h.sp->Uh,J->h.sp->Vh,J->nb,J->want,g,(float)T2);if(s.empty())break;const int c=freeS.back();freeS.pop_back();B.put(c,s,&J->C);sl[c]={J,0};J->slots++;} }
    if(waiting<ENOUGH){ int want=2; for(int i=0;i<NC;i++){ Chain&c=ch[i]; const bool deadb=c.miss>=40||c.quiet>QUIET; if(deadb)c.dead++; if(c.dead>=2||c.split>SPLIT)c.renew=true;
        if(c.renew){ shared_ptr<Split> S;{lock_guard<mutex> lk(mx);if(!stock.empty()){S=stock.front();stock.pop_front();}} if(S&&give(i,S)){c.renew=false;continue;} want++; } if(deadb){start(i,false);restarts++;} }
      { lock_guard<mutex> lk(mx);wanted=want; } const double q0=el(); A.begin(); const int n=A.end(); b1+=el()-q0;r1++;mv1+=A.O[1]; for(auto&c:ch){c.split+=ST;c.quiet+=ST;}
      vector<Hit> nw;for(int i=0;i<n;i++){auto q=A.hit(i);Chain&c=ch[q.first];c.quiet=0;nh++;if(c.pend>=PEND){drop++;continue;}c.pend++;nw.push_back({q.first,c.id,c.sp,move(q.second)});} if(!nw.empty()){{lock_guard<mutex> lk(mx);for(auto&h:nw)todo.push_back(move(h));}cv.notify_all();} }
    if((int)freeS.size()<NC2){ const double q0=el(); B.begin(); const int n=B.end(); b2+=el()-q0;r2++;mv2+=B.O[1];
      for(int i=0;i<n;i++){auto q=B.hit(i);auto J=sl[q.first].job;if(!J||J->solved)continue;J->solved=true;J->own2=q.second;fCard++;{lock_guard<mutex> lk(mx);ends.push_back(J);}cv.notify_all();}
      for(int c=0;c<NC2;c++)if(sl[c].job){sl[c].steps+=ST2;if(sl[c].job->solved||sl[c].steps>=BUD){sl[c].job.reset();freeS.push_back(c);}} }
    else if(waiting>=ENOUGH)this_thread::sleep_for(chrono::milliseconds(1)); }
  const double tt=el(),run=tt-tst; quit(0);
  fprintf(stderr,"card: pairs %d and %d, %d + %d chains, %d workers, solutions %d in %.1f s | stage 1: %.2e moves/s, %.0f%% of the time, %.0f ms per round | stage 2: %.2e moves/s, %.0f%% of the time, %.0f ms per round | hits %ld, dropped %ld, tested %ld, feasible %ld, good %ld, stage 2 on the card %ld (solved %ld), by hand %ld (solved %ld), waiting %zu, WRONG %ld | splits %ld, restarts %ld | worker seconds: splits %.1f, tests %.1f, stage 2 %.1f, endings %.1f of %.1f\n",
    H,hh,NC,NC2,NW,nfound,tt,mv1/max(b1,1e-9),100*b1/run,1000*b1/max(1L,r1),mv2/max(b2,1e-9),100*b2/run,1000*b2/max(1L,r2),nh,drop,(long)cTest,(long)cFeas,(long)cGood,(long)cCard,(long)fCard,(long)cCpu,(long)fCpu,jobs.size(),(long)cWrong,(long)cSplit,restarts,(double)tSplit,(double)tTest,(double)tFin,(double)tEnd,NW*tt);
  if(!nfound)puts("NONE"); return nfound?0:1; }

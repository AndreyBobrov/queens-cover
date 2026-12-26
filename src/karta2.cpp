// The two-part search of chasti.cpp with the first, hard part on the graphics card (OpenGL 4.5 compute shader, method of karta.cpp).
// The card rearranges the pairs of the larger parity class until every far magnitude is exact and no near one is used too often. Every such result
// is completed at once on the processor by the small class (dvizhok.h).   Magnitudes must fit a byte: n <= 1021.
// args: seed seconds T1 eta groups steps T2 steps2 kappa.  stdin as chasti: r U.. V.. n A.. c u v .. g_1..g_k s_1..s_k     output: FOUND, pairs, empty line
#include "dvizhok.h"
#define GL_GLEXT_PROTOTYPES
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GL/glcorearb.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <string>
#include <vector>
#include <random>
#include <chrono>
#include <algorithm>
static const char*SRC=R"(
layout(local_size_x=LS) in;
layout(std430,binding=0) buffer St{uint st[];};            // per chain: own (4 per word), counts (8 per word), rng, cost, steps, multipliers
layout(std430,binding=1) readonly buffer Co{uint pq[H]; uint may[H*MW]; int K2[K+1]; int T0[K+1]; int cap[K+1]; float tau[K+1];} co;
layout(std430,binding=2) buffer Ou{uint nfound; uint moves; uint pad[62]; int accOut[];};
shared uint tab[TW]; shared uint own[H]; shared uint uv[H]; shared uint hl[H]; shared int rem[H]; shared int a[K+1]; shared int e[K+1]; shared int K2[K+1]; shared int T0[K+1]; shared float acc[K+1]; shared float g[K+1]; shared uint at[LN]; shared uint may[H*MW];
shared uint key; shared uint win; shared int bad; shared uint seed; shared uint ch[8]; shared int dl[8];
uniform float T; uniform float eta; uniform uint steps;
const int BIAS=20000; float T256;
uint same(uint x,uint pk){uint v=(x*0x01010101u)^pk;return uint(bitCount(~(((v&0x7F7F7F7Fu)+0x7F7F7F7Fu)|v|0x7F7F7F7Fu)));}
void put(uint i,uint q){own[i]=q;uint u=co.pq[i]&0xffffu,v=co.pq[q]>>16;uv[i]=u|v<<16;hl[i]=((u+v)>>1)|(uint(abs(int(u)-int(v)))>>1)<<8;at[v]=i;}
uint idx(uint I,uint J){ bool c=I>=HE; uint lo=c?HE:0,n=c?H-HE:HE,of=c?OF:0; uint i=I-lo,j=J-lo,d=j>=i?j-i:j+n-i,f=n-d; return (d<f||(d==f&&i<j))?of+(d-1)*n+i:of+(f-1)*n+j; }
int viol(uint m){int q=co.cap[m];return (q&256)!=0?abs(e[m]-(q&255)):max(0,e[m]-q);} // bit 8: this magnitude must be exact
int full(uint I,uint J){ uint qi=own[I],qj=own[J]; if((((may[I*MW+(qj>>5)]>>(qj&31))&(may[J*MW+(qi>>5)]>>(qi&31)))&1u)==0) return 50000; // an unlikely pair: never
  uint p=uv[I],q=uv[J],po=hl[I]|hl[J]<<16,h1=hl[I],h2=hl[J]; int ui=int(p&0xffffu),vi=int(p>>16),uj=int(q&0xffffu),vj=int(q>>16); uint w1=uint(ui+vj)>>1,w2=uint(abs(ui-vj))>>1,w3=uint(uj+vi)>>1,w4=uint(abs(uj-vi))>>1;
  uint l1=h1&255u,l2=h1>>8,l3=h2&255u,l4=h2>>8;
  int c=K2[w1]*(int(w1==w3)+int(w1==w4)-int(same(w1,po)))+K2[w2]*(int(w2==w3)+int(w2==w4)-int(same(w2,po)))-K2[w3]*int(same(w3,po))-K2[w4]*int(same(w4,po))+K2[l1]*(int(l1==l3)+int(l1==l4))+K2[l2]*(int(l2==l3)+int(l2==l4));
  return clamp(a[w1]+a[w2]+a[w3]+a[w4]+c+BIAS,0,40000); }
void setT(uint x,int v){uint s=(x&1)*16;int o=int((tab[x>>1]>>s)&0xffffu);atomicAdd(tab[x>>1],uint(v-o)<<s);}
void main(){
  uint L=gl_LocalInvocationID.x,base=gl_WorkGroupID.x*(OW+CW+3+K+1); uint age=st[base+OW+CW+2]; T256=256.0*T;
  for(uint i=L;i<LN;i+=LS)at[i]=255u; for(uint i=L;i<TW;i+=LS)tab[i]=0xC350C350u; for(uint i=L;i<H*MW;i+=LS)may[i]=co.may[i];
  for(uint m=L;m<=K;m+=LS){K2[m]=co.K2[m];T0[m]=co.T0[m];e[m]=int((st[base+OW+(m>>3)]>>((m&7)*4))&15u);acc[m]=0;g[m]=uintBitsToFloat(st[base+OW+CW+3+m]);a[m]=int(round(256*g[m]))+T0[m]+K2[m]*e[m];}
  if(L==0){seed=st[base+OW+CW];bad=int(st[base+OW+CW+1]);key=0xffffffffu;} barrier(); for(uint i=L;i<H;i+=LS)put(i,(st[base+(i>>2)]>>((i&3)*8))&255u); barrier();
  uint x=(seed^(L*0x9E3779B9u))*0x85EBCA6Bu|1u; uint done=0; bool run=bad!=0,build=true;
  for(uint s=0;s<steps&&run;s++){
    if(build){ for(uint i=L;i<H;i+=LS)rem[i]=K2[hl[i]&255u]+K2[hl[i]>>8]-a[hl[i]&255u]-a[hl[i]>>8]; for(uint c=0;c<2;c++){uint lo=c==0?0:HE,n=c==0?HE:H-HE;for(uint z=L;z<n*(n/2);z+=LS){uint i=z%n,j=i+z/n+1;if(j>=n)j-=n;uint t=idx(lo+i,lo+j);if(t==(c==0?0:OF)+z)setT(t,full(lo+i,lo+j));}} barrier(); build=false; }
    int bv=1<<29; uint bz=0;
    for(uint c=0;c<2;c++){ uint lo=c==0?0:HE,n=c==0?HE:H-HE,hf=n/2,of=(c==0?0:OF)/2; if(n<2)continue; uint i=2*L,q=1; while(i>=n){i-=n;q++;}
      for(uint z=of+L;q<=hf;z+=LS){ uint w=tab[z]; x^=x<<13;x^=x>>17;x^=x<<5; vec2 nz=T256*log(-log((vec2(x&0xffffu,x>>16)+0.5)*(1.0/65536.0)));
        uint j=i+q;if(j>=n)j-=n; int v=int(w&0xffffu)+rem[lo+i]+rem[lo+j]+int(nz.x); if(v<bv){bv=v;bz=(lo+i)|(lo+j)<<16;}
        uint i2=i+1,q2=q;if(i2>=n){i2=0;q2++;} if(q2<=hf){ j=i2+q2;if(j>=n)j-=n; v=int(w>>16)+rem[lo+i2]+rem[lo+j]+int(nz.y); if(v<bv){bv=v;bz=(lo+i2)|(lo+j)<<16;} }
        i+=2*LS;while(i>=n){i-=n;q++;} } }
    atomicMin(key,(uint(clamp(bv+30000,0,4000000))<<9)|L); barrier(); if((key&511u)==L)win=bz; barrier();
    if(L==0){ uint I=win&0xffffu,J=win>>16,o=hl[I]|hl[J]<<16,qi=own[I],qj=own[J]; put(I,qj);put(J,qi); uint w=hl[I]|hl[J]<<16; for(int q=0;q<8;q++){uint m=((q<4?o:w)>>((q&3)*8))&255u;int D=q<4?-1:1;bad-=viol(m);e[m]+=D;bad+=viol(m);ch[q]=m;}
      for(int q=0;q<8;q++){uint m=ch[q];int na=int(round(256*g[m]))+T0[m]+K2[m]*e[m];dl[q]=na-a[m];a[m]=na;} key=0xffffffffu; }
    barrier(); uint I=win&0xffffu,J=win>>16;
    for(uint i=L;i<H;i+=LS){ rem[i]=K2[hl[i]&255u]+K2[hl[i]>>8]-a[hl[i]&255u]-a[hl[i]>>8]; int ui=int(uv[i]&0xffffu); if(i!=I&&i!=J) for(int q=0;q<8;q++) if(dl[q]!=0){ int m2=2*int(ch[q]); for(int f=0;f<3;f++){ int v=f==0?m2-ui:(f==1?ui-m2:ui+m2); if(v>0&&v<int(LN)){uint j=at[v]; if(j!=255u&&j!=i&&j!=I&&j!=J){uint t=idx(i,j);atomicAdd(tab[t>>1],uint(dl[q])<<((t&1)*16));}} } } }
    barrier(); { bool c=I>=HE; uint lo=c?HE:0,hi_=c?H:HE; for(uint j=lo+L;j<hi_;j+=LS){ if(j!=I)setT(idx(I,j),full(I,j)); if(j!=J&&j!=I)setT(idx(J,j),full(J,j)); } }
    if((s&3)==0) for(uint m=L;m<=K;m+=LS)acc[m]+=float(e[m])-co.tau[m]; run=bad!=0; done++; barrier();
    if((s+1)%400==0){ float et=max(2*eta,1.0/(1.0+0.05*float(age+s/400)))/100.0; for(uint m=L;m<=K;m+=LS){g[m]=clamp(g[m]+et*acc[m],-12.0,12.0);acc[m]=0;a[m]=int(round(256*g[m]))+T0[m]+K2[m]*e[m];} build=true; barrier(); } }
  if(L==0){ for(uint i=0;i<OW;i++){uint v=0;for(uint b=0;b<4;b++)if(i*4+b<H)v|=own[i*4+b]<<(b*8);st[base+i]=v;} for(uint i=0;i<CW;i++){uint v=0;for(uint b=0;b<8;b++)if(i*8+b<=K)v|=uint(min(e[i*8+b],15))<<(b*4);st[base+OW+i]=v;} st[base+OW+CW]=x;st[base+OW+CW+1]=uint(bad);st[base+OW+CW+2]=age+steps/400;atomicAdd(moves,done); }
  for(uint m=L;m<=K;m+=LS)st[base+OW+CW+3+m]=floatBitsToUint(g[m]);
})";
int main(int ac,char**av){ uint64_t seed=strtoull(av[1],0,10); double lim=atof(av[2]); float T=atof(av[3]); double eta=atof(av[4]); int NG=atoi(av[5]),ST=atoi(av[6]); mt19937_64 rg(seed);
  double T2=atof(av[7]),kap=atof(av[9]); long st2=atol(av[8]); ::rg.seed(seed*7919+13);
  int r;if(scanf("%d",&r)!=1)return 2;vector<int>u(r),v(r);int LM=0;for(int&x:u){if(scanf("%d",&x)!=1)return 2;LM=max(LM,x);}for(int&x:v){if(scanf("%d",&x)!=1)return 2;LM=max(LM,x);}int na=0;if(scanf("%d",&na)!=1)return 2;const int k=r+na/2,N=max(LM,k);vector<int> cap(N+1,0);for(int m=1;m<=k;m++)cap[m]=2;for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
  int nc;if(scanf("%d",&nc)!=1)return 2;vector<vector<char>> may(N+1,vector<char>(N+1,0));vector<pair<int,int>> al(nc);for(auto&z:al){if(scanf("%d %d",&z.first,&z.second)!=2)return 2;may[z.first][z.second]=1;}vector<float> g0(N+1,0),s0(N+1,0),g(k+1,0);for(int m=1;m<=k;m++)if(scanf("%f",&g0[m])!=1)return 2;for(int m=1;m<=k;m++)if(scanf("%f",&s0[m])!=1)return 2;for(int m=1;m<=k;m++)g[m]=-T*g0[m];
  vector<int> pu[2],pv[2];for(int x:u)pu[x&1].push_back(x);for(int x:v)pv[x&1].push_back(x);if(pu[0].size()!=pv[0].size()){puts("BADPARITY");return 2;}const int big=pu[1].size()>=pu[0].size(),sm=!big;vector<int>&P=pu[big],&Q=pv[big];sort(P.begin(),P.end());sort(Q.begin(),Q.end()); if(k>255||P.size()>255){puts("TOO BIG");return 2;}
  const float SOFT=.05f; vector<int> k2(k+1,0),t0v(k+1,0),cp(k+1,256);vector<float> tau(k+1,0);for(int m=1;m<=k;m++){bool soft=s0[m]>SOFT&&cap[m]>0;double kk=1;tau[m]=cap[m];if(soft){double q=min<double>(s0[m],cap[m]-.02),w=q*(1-q/cap[m]);kk=min(2.,kap/(2*max(w,.02)));tau[m]=cap[m]-s0[m];}k2[m]=(int)lrint(512*kk);t0v[m]=(int)lrint(k2[m]*(.5-tau[m]));cp[m]=cap[m]|(soft?0:256);} auto violH=[&](int m,int c){return (cp[m]&256)?abs(c-(cp[m]&255)):max(0,c-cp[m]);};
  const int he=0,H=P.size(),OW=(H+3)/4,CW=k/8+1,MW=(H+31)/32,n1=H,OF=0,TE=n1*(n1/2),LN=2*k+2,SZ=OW+CW+3+k+1;
  EGLDisplay dp=eglGetPlatformDisplay(EGL_PLATFORM_SURFACELESS_MESA,EGL_DEFAULT_DISPLAY,0); if(!eglInitialize(dp,0,0)){puts("NO EGL");return 3;} eglBindAPI(EGL_OPENGL_API); EGLint ca[]={EGL_CONTEXT_MAJOR_VERSION,4,EGL_CONTEXT_MINOR_VERSION,5,EGL_NONE}; EGLContext cx=eglCreateContext(dp,EGL_NO_CONFIG_KHR,EGL_NO_CONTEXT,ca); if(!cx||!eglMakeCurrent(dp,EGL_NO_SURFACE,EGL_NO_SURFACE,cx)){puts("NO CONTEXT");return 3;}
  fprintf(stderr,"%s | %d chains\n",glGetString(GL_RENDERER),NG);
  string src="#version 450\n#define H "+to_string(H)+"u\n#define HE "+to_string(he)+"u\n#define K "+to_string(k)+"u\n#define OW "+to_string(OW)+"u\n#define CW "+to_string(CW)+"u\n#define MW "+to_string(MW)+"u\n#define TE "+to_string(TE)+"u\n#define TW "+to_string((TE+1)/2)+"u\n#define OF "+to_string(OF)+"u\n#define LS "+string(getenv("LS")?getenv("LS"):"256")+"\n#define LN "+to_string(LN)+"u\n"+SRC; const char*cs=src.c_str(); GLuint sh=glCreateShader(GL_COMPUTE_SHADER);glShaderSource(sh,1,&cs,0);glCompileShader(sh);GLint okc;glGetShaderiv(sh,GL_COMPILE_STATUS,&okc);if(!okc){char b[4000];glGetShaderInfoLog(sh,4000,0,b);puts(b);return 3;} GLuint pr=glCreateProgram();glAttachShader(pr,sh);glLinkProgram(pr);glGetProgramiv(pr,GL_LINK_STATUS,&okc);if(!okc){char b[4000];glGetProgramInfoLog(pr,4000,0,b);puts(b);return 3;} glUseProgram(pr);
  const int NC=NG; vector<uint32_t> S((size_t)NC*SZ); 
  // starting assignments use allowed pairs only: a greedy random matching with augmenting paths
  vector<vector<int>> nb(H); {vector<vector<int>> pu(2*k+2),pv(2*k+2);for(int i=0;i<H;i++){pu[P[i]].push_back(i);pv[Q[i]].push_back(i);}for(auto&z:al)for(int i:pu[z.first])for(int j:pv[z.second])nb[i].push_back(j);}
  auto start=[&](int c){ vector<int> own(H,-1),at(H,-1),ord(H);for(int i=0;i<H;i++)ord[i]=i;shuffle(ord.begin(),ord.end(),rg); for(int i:ord){vector<char> vis(H,0);auto aug=[&](auto&&self,int u)->bool{int n=nb[u].size(),f=n?rg()%n:0;for(int t=0;t<n;t++){int v=nb[u][(t+f)%n];if(vis[v])continue;vis[v]=1;if(at[v]<0||self(self,at[v])){at[v]=u;own[u]=v;return true;}}return false;};if(!aug(aug,i))return false;}
      vector<int> n(k+1,0);for(int i=0;i<H;i++){n[(P[i]+Q[own[i]])/2]++;n[abs(P[i]-Q[own[i]])/2]++;}int bad=0;for(int m=0;m<=k;m++){bad+=violH(m,n[m]);if(n[m]>14)return false;} uint32_t*s=&S[(size_t)c*SZ];fill(s,s+SZ,0);for(int i=0;i<H;i++)s[i/4]|=(uint32_t)own[i]<<(i%4*8);for(int m=0;m<=k;m++)s[OW+m/8]|=(uint32_t)n[m]<<(m%8*4);s[OW+CW]=(uint32_t)rg()|1;s[OW+CW+1]=bad;s[OW+CW+2]=20;for(int m=0;m<=k;m++){float z=0.7f*g[m];memcpy(&s[OW+CW+3+m],&z,4);}return true; };
  for(int c=0;c<NC;c++){int t=0;while(!start(c)&&++t<200);if(t>=200){puts("NO START");return 3;}}
  const int KK=k+1;vector<uint32_t> C(H+H*MW+4*KK,0);for(int i=0;i<H;i++)C[i]=(uint32_t)P[i]|(uint32_t)Q[i]<<16;for(int i=0;i<H;i++)for(int j:nb[i])C[H+i*MW+j/32]|=1u<<(j%32);for(int m=0;m<=k;m++){int o=H+H*MW;C[o+m]=k2[m];memcpy(&C[o+KK+m],&t0v[m],4);C[o+2*KK+m]=m?cp[m]:256;memcpy(&C[o+3*KK+m],&tau[m],4);} GLuint b[3];glGenBuffers(3,b);glBindBufferBase(GL_SHADER_STORAGE_BUFFER,0,b[0]);glBufferData(GL_SHADER_STORAGE_BUFFER,S.size()*4,S.data(),GL_DYNAMIC_COPY);glBindBufferBase(GL_SHADER_STORAGE_BUFFER,1,b[1]);glBufferData(GL_SHADER_STORAGE_BUFFER,C.size()*4,C.data(),GL_DYNAMIC_DRAW);glBindBufferBase(GL_SHADER_STORAGE_BUFFER,2,b[2]);vector<uint32_t> O(64+k+1,0);glBufferData(GL_SHADER_STORAGE_BUFFER,O.size()*4,O.data(),GL_DYNAMIC_COPY);
  glUniform1f(glGetUniformLocation(pr,"T"),T);glUniform1ui(glGetUniformLocation(pr,"steps"),ST);glUniform1f(glGetUniformLocation(pr,"eta"),(float)eta); auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; uint64_t tried=0,mv=0;int nf=0,rounds=0;double busy=0; vector<long> hist(40,0);long n1st=0;double t2=0;
  while(el()<lim){ double q0=el();glDispatchCompute(NG,1,1);glMemoryBarrier(GL_ALL_BARRIER_BITS);glFinish();busy+=el()-q0; rounds++;
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,O.size()*4,O.data());mv+=O[1];tried=mv; glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]);glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,S.size()*4,S.data()); vector<double> av(k+1,0);for(int m=0;m<=k;m++)av[m]=(double)(int)O[64+m]/max(1u,O[1]);
    for(int c=0;c<NC;c++){uint32_t*s=&S[(size_t)c*SZ];hist[min<uint32_t>(s[OW+CW+1],39)]++;if(s[OW+CW+1]!=0)continue; n1st++;vector<int> own(H);for(int i=0;i<H;i++)own[i]=(s[i/4]>>(i%4*8))&255; // first part done: fill the rest with the small class
      vector<int> rest(N+1,0);vector<float> tr(N+1,0),g2(N+1,0),one(N+1,1.f);vector<char> allh(N+1,1);bool ok=true;for(int m=1;m<=k;m++)rest[m]=cap[m];for(int i=0;i<H;i++){rest[(P[i]+Q[own[i]])/2]--;rest[abs(P[i]-Q[own[i]])/2]--;}for(int m=1;m<=k;m++){ok&=rest[m]>=0;tr[m]=rest[m];g2[m]=(float)(-.7*T2*g0[m]);} if(!ok){puts("WRONG");return 4;}
      double q0=el();Eng F;F.init(pu[sm],pv[sm],N,rest,allh,tr,g2,one,T2,.05,&may);for(long q=0;q<st2&&F.bad;q++)F.step();t2+=el()-q0; if(!F.bad){nf++;printf("FOUND it=%llu sec=%.2f low=%ld\n",(unsigned long long)tried,el(),n1st);for(int i=0;i<H;i++)printf("%d %d\n",P[i],Q[own[i]]);for(int i=0;i<F.h;i++)printf("%d %d\n",F.X[i],F.Y[i]);puts("");fflush(stdout);if(!getenv("MORE"))return 0;} start(c);glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*SZ*4,SZ*4,s);}
        fill(O.begin(),O.end(),0);glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,O.size()*4,O.data()); }
  fprintf(stderr,"solutions %d, first parts %ld in %.1f s, moves per second %.2e, %.3f s per dispatch, card busy %.0f%%; ln p(violations 0,1,..):",nf,n1st,el(),mv/el(),busy/rounds,100*busy/el());long tt=0;for(long h:hist)tt+=h;for(int i=0;i<12;i++)fprintf(stderr," %.1f",hist[i]?log((double)hist[i]/tt):-99.);fprintf(stderr,"\n"); }

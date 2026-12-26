// The search of skachki90.cpp (quarter-turn symmetry) on a graphics card; the method is that of karta.cpp.
// Split the labels L into pairs {u,v} of one parity so that (u+v)/2 and |u-v|/2 give every magnitude of M exactly once.
// Two pairs can exchange partners in two ways, z=0: {x,x'},{y,y'} and z=1: {x,y'},{y,x'}; the price table has a part for each.
// args: seed seconds T eta groups steps.  stdin: r L_1..L_r M_1..M_r c u v .. k g_1..g_k   (c allowed pairs and k multipliers from the fractional solution)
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
using namespace std;
static const char*SRC=R"(
layout(local_size_x=LS) in;
layout(std430,binding=0) buffer St{uint st[];};            // per chain: own (4 per word), counts (8 per word), rng, cost, steps, multipliers
layout(std430,binding=1) readonly buffer Co{uint pq[2*H]; uint may[2*H*MW]; float g[K+1];} co;
layout(std430,binding=2) buffer Ou{uint nfound; uint moves; uint pad[62]; int accOut[];};
shared uint tab[TW]; shared uint own[2*H]; shared uint uv[H]; shared uint hl[H]; shared int rem[H]; shared int a[K+1]; shared int e[K+1]; shared int acc[K+1]; shared float g[K+1]; shared uint at[LN]; shared uint may[2*H*MW];
shared uint key; shared uint win; shared int cost; shared uint seed; shared uint ch[8]; shared int dl[8];
uniform float T; uniform float eta; uniform uint steps;
const int BIAS=20000; float T256;
uint same(uint x,uint pk){uint v=(x*0x01010101u)^pk;return uint(bitCount(~(((v&0x7F7F7F7Fu)+0x7F7F7F7Fu)|v|0x7F7F7F7Fu)));}
void put(uint i,uint p,uint q){own[2*i]=p;own[2*i+1]=q;uint u=co.pq[p],v=co.pq[q];uv[i]=u|v<<16;hl[i]=((u+v)>>1)|(uint(abs(int(u)-int(v)))>>1)<<8;at[u]=2*i;at[v]=2*i+1;}
bool may2(uint p,uint q){return ((may[p*MW+(q>>5)]>>(q&31))&1u)!=0;}
uint idx(uint I,uint J){ bool c=I>=HE; uint lo=c?HE:0,n=c?H-HE:HE,of=c?OF:0; uint i=I-lo,j=J-lo,d=j>=i?j-i:j+n-i,f=n-d; return (d<f||(d==f&&i<j))?of+(d-1)*n+i:of+(f-1)*n+j; }
int full(uint I,uint J,uint z){ uint xi=own[2*I],yi=own[2*I+1],xj=own[2*J+z],yj=own[2*J+1-z]; if(!may2(xi,xj)||!may2(yi,yj)) return 50000; // an unlikely pair: never
  uint po=hl[I]|hl[J]<<16,h1=hl[I],h2=hl[J]; int a1=int(uv[I]&0xffffu),b1=int(uv[I]>>16),a2=int(z==0?uv[J]&0xffffu:uv[J]>>16),b2=int(z==0?uv[J]>>16:uv[J]&0xffffu); uint w1=uint(a1+a2)>>1,w2=uint(abs(a1-a2))>>1,w3=uint(b1+b2)>>1,w4=uint(abs(b1-b2))>>1;
  int c=int(w1==w3)+int(w1==w4)+int(w2==w3)+int(w2==w4)+int((h1&255u)==(h2&255u))+int((h1&255u)==(h2>>8))+int((h1>>8)==(h2&255u))+int((h1>>8)==(h2>>8))-int(same(w1,po)+same(w2,po)+same(w3,po)+same(w4,po));
  return clamp(a[w1]+a[w2]+a[w3]+a[w4]+512*c+BIAS,0,40000); }
void setT(uint x,int v){uint s=(x&1)*16;int o=int((tab[x>>1]>>s)&0xffffu);atomicAdd(tab[x>>1],uint(v-o)<<s);}
void main(){
  uint L=gl_LocalInvocationID.x,base=gl_WorkGroupID.x*(OW+CW+3+K+1); uint age=st[base+OW+CW+2]; T256=256.0*T;
  for(uint i=L;i<LN;i+=LS)at[i]=1023u; for(uint i=L;i<TW;i+=LS)tab[i]=0xC350C350u; for(uint i=L;i<2*H*MW;i+=LS)may[i]=co.may[i];
  for(uint m=L;m<=K;m+=LS){e[m]=int((st[base+OW+(m>>3)]>>((m&7)*4))&15u)-4;acc[m]=0;g[m]=uintBitsToFloat(st[base+OW+CW+3+m]);a[m]=int(round(256*(1+g[m])))+512*e[m];}
  if(L==0){seed=st[base+OW+CW];cost=int(st[base+OW+CW+1]);key=0xffffffffu;} barrier(); for(uint i=L;i<H;i+=LS)put(i,(st[base+(2*i>>2)]>>((2*i&3)*8))&255u,(st[base+((2*i+1)>>2)]>>(((2*i+1)&3)*8))&255u); barrier();
  uint x=(seed^(L*0x9E3779B9u))*0x85EBCA6Bu|1u; uint done=0; bool run=cost!=0,build=true;
  for(uint s=0;s<steps&&run;s++){
    if(build){ for(uint i=L;i<H;i+=LS)rem[i]=1024-a[hl[i]&255u]-a[hl[i]>>8]; for(uint c=0;c<2;c++){uint lo=c==0?0:HE,n=c==0?HE:H-HE;for(uint z=L;z<n*(n/2);z+=LS){uint i=z%n,j=i+z/n+1;if(j>=n)j-=n;uint t=idx(lo+i,lo+j);if(t==(c==0?0:OF)+z){setT(t,full(lo+i,lo+j,0));setT(TE+t,full(lo+i,lo+j,1));}}} barrier(); build=false; }
    int bv=1<<29; uint bz=0;
    for(uint c4=0;c4<4;c4++){ uint c=c4&1,zz=c4>>1; uint lo=c==0?0:HE,n=c==0?HE:H-HE,hf=n/2,of=((c==0?0:OF)+zz*TE)/2; if(n<2)continue; uint i=2*L,q=1; while(i>=n){i-=n;q++;}
      for(uint z=of+L;q<=hf;z+=LS){ uint w=tab[z]; x^=x<<13;x^=x>>17;x^=x<<5; vec2 nz=T256*log(-log((vec2(x&0xffffu,x>>16)+0.5)*(1.0/65536.0)));
        uint j=i+q;if(j>=n)j-=n; int v=int(w&0xffffu)+rem[lo+i]+rem[lo+j]+int(nz.x); if(v<bv){bv=v;bz=(lo+i)|(lo+j)<<15|zz<<30;}
        uint i2=i+1,q2=q;if(i2>=n){i2=0;q2++;} if(q2<=hf){ j=i2+q2;if(j>=n)j-=n; v=int(w>>16)+rem[lo+i2]+rem[lo+j]+int(nz.y); if(v<bv){bv=v;bz=(lo+i2)|(lo+j)<<15|zz<<30;} }
        i+=2*LS;while(i>=n){i-=n;q++;} } }
    atomicMin(key,(uint(clamp(bv+30000,0,4000000))<<9)|L); barrier(); if((key&511u)==L)win=bz; barrier();
    if(L==0){ uint I=win&0x7fffu,J=(win>>15)&0x7fffu,z=win>>30,o=hl[I]|hl[J]<<16,p1=own[2*I],p2=own[2*I+1],p3=own[2*J+z],p4=own[2*J+1-z]; put(I,p1,p3);put(J,p2,p4); uint w=hl[I]|hl[J]<<16; for(int q=0;q<8;q++){uint m=((q<4?o:w)>>((q&3)*8))&255u;int D=q<4?-1:1;cost+=1+2*D*e[m];e[m]+=D;ch[q]=m;}
      for(int q=0;q<8;q++){uint m=ch[q];int na=int(round(256*(1+g[m])))+512*e[m];dl[q]=na-a[m];a[m]=na;} key=0xffffffffu; }
    barrier(); uint I=win&0x7fffu,J=(win>>15)&0x7fffu;
    for(uint i=L;i<H;i+=LS) rem[i]=1024-a[hl[i]&255u]-a[hl[i]>>8];
    for(uint P=L;P<2*H;P+=LS){ uint i=P>>1; if(i==I||i==J) continue; int ui=int((P&1)==0?uv[i]&0xffffu:uv[i]>>16); for(int q=0;q<8;q++) if(dl[q]!=0){ int m2=2*int(ch[q]); for(int f=0;f<2;f++){ int v=f==0?m2-ui:ui+m2; if(v>ui&&v<int(LN)){uint w=at[v]; uint j=w>>1; if(w!=1023u&&j!=i&&j!=I&&j!=J){uint t=idx(i,j)+((P^w)&1)*TE;atomicAdd(tab[t>>1],uint(dl[q])<<((t&1)*16));}} } } }
    barrier(); { bool c=I>=HE; uint lo=c?HE:0,hi_=c?H:HE; for(uint j=lo+L;j<hi_;j+=LS){ if(j!=I){uint t=idx(I,j);setT(t,full(I,j,0));setT(TE+t,full(I,j,1));} if(j!=J&&j!=I){uint t=idx(J,j);setT(t,full(J,j,0));setT(TE+t,full(J,j,1));} } }
    if((s&3)==0) for(uint m=L;m<=K;m+=LS)acc[m]+=e[m]; run=cost!=0; done++; barrier();
    if((s+1)%400==0){ float et=max(2*eta,1.0/(1.0+0.05*float(age+s/400)))/100.0; for(uint m=L;m<=K;m+=LS){g[m]=clamp(g[m]+et*float(acc[m]),-12.0,12.0);acc[m]=0;a[m]=int(round(256*(1+g[m])))+512*e[m];} build=true; barrier(); } }
  if(L==0){ for(uint i=0;i<OW;i++){uint v=0;for(uint b=0;b<4;b++)if(i*4+b<2*H)v|=own[i*4+b]<<(b*8);st[base+i]=v;} for(uint i=0;i<CW;i++){uint v=0;for(uint b=0;b<8;b++)if(i*8+b<=K)v|=uint(e[i*8+b]+4)<<(b*4);st[base+OW+i]=v;} st[base+OW+CW]=x;st[base+OW+CW+1]=uint(cost);st[base+OW+CW+2]=age+steps/400;atomicAdd(moves,done); }
  for(uint m=L;m<=K;m+=LS)st[base+OW+CW+3+m]=floatBitsToUint(g[m]);
})";
int main(int ac,char**av){ uint64_t seed=strtoull(av[1],0,10); double lim=atof(av[2]); float T=atof(av[3]); double eta=atof(av[4]); int NG=atoi(av[5]),ST=atoi(av[6]); mt19937_64 rg(seed);
  int r; if(scanf("%d",&r)!=1) return 2; vector<int>P(r); for(int&x:P)if(scanf("%d",&x)!=1)return 2; vector<int> ms(r); int k=0; for(int&x:ms){if(scanf("%d",&x)!=1)return 2;k=max(k,x);} int nc=0; if(scanf("%d",&nc)!=1||!nc) return 2; vector<pair<int,int>> al(nc); for(auto&z:al)if(scanf("%d %d",&z.first,&z.second)!=2)return 2; int kg;if(scanf("%d",&kg)!=1)return 2;k=max(k,kg); vector<int> want(2*k+2,0); for(int x:ms)want[x]=1;
  vector<float> g(k+1,0); for(int m=1;m<=kg;m++){if(scanf("%f",&g[m])!=1)return 2;g[m]*=-T;} if(k>255||r>255||r%2){puts("TOO BIG");return 2;}
  auto by=[](int a,int b){return (a&1)!=(b&1)?(a&1)<(b&1):a<b;}; sort(P.begin(),P.end(),by); int ne=0;for(int x:P)ne+=!(x&1); if(ne&1){puts("BADPARITY");return 2;} const int he=ne/2,H=r/2,OW=(r+3)/4,CW=k/8+1,MW=(r+31)/32,n1=H-he,OF=(he*(he/2)+1)&~1,TE=(OF+n1*(n1/2)+1)&~1,LN=2*k+2,SZ=OW+CW+3+k+1;
  EGLDisplay dp=eglGetPlatformDisplay(EGL_PLATFORM_SURFACELESS_MESA,EGL_DEFAULT_DISPLAY,0); if(!eglInitialize(dp,0,0)){puts("NO EGL");return 3;} eglBindAPI(EGL_OPENGL_API); EGLint ca[]={EGL_CONTEXT_MAJOR_VERSION,4,EGL_CONTEXT_MINOR_VERSION,5,EGL_NONE}; EGLContext cx=eglCreateContext(dp,EGL_NO_CONFIG_KHR,EGL_NO_CONTEXT,ca); if(!cx||!eglMakeCurrent(dp,EGL_NO_SURFACE,EGL_NO_SURFACE,cx)){puts("NO CONTEXT");return 3;}
  fprintf(stderr,"%s | %d chains\n",glGetString(GL_RENDERER),NG);
  string src="#version 450\n#define H "+to_string(H)+"u\n#define HE "+to_string(he)+"u\n#define K "+to_string(k)+"u\n#define OW "+to_string(OW)+"u\n#define CW "+to_string(CW)+"u\n#define MW "+to_string(MW)+"u\n#define TE "+to_string(TE)+"u\n#define TW "+to_string(TE)+"u\n#define OF "+to_string(OF)+"u\n#define LS "+string(getenv("LS")?getenv("LS"):"256")+"\n#define LN "+to_string(LN)+"u\n"+SRC; const char*cs=src.c_str(); GLuint sh=glCreateShader(GL_COMPUTE_SHADER);glShaderSource(sh,1,&cs,0);glCompileShader(sh);GLint okc;glGetShaderiv(sh,GL_COMPILE_STATUS,&okc);if(!okc){char b[4000];glGetShaderInfoLog(sh,4000,0,b);puts(b);return 3;} GLuint pr=glCreateProgram();glAttachShader(pr,sh);glLinkProgram(pr);glGetProgramiv(pr,GL_LINK_STATUS,&okc);if(!okc){char b[4000];glGetProgramInfoLog(pr,4000,0,b);puts(b);return 3;} glUseProgram(pr);
  const int NC=NG; vector<uint32_t> S((size_t)NC*SZ); 
  // a chain starts from a random splitting into pairs that avoids unlikely pairs where possible
  vector<vector<char>> ok2(r,vector<char>(r,0)); {vector<int> ps(2*k+2,-1);for(int i=0;i<r;i++)ps[P[i]]=i;for(auto&z:al)if(z.first<2*k+2&&z.second<2*k+2){int a=ps[z.first],b=ps[z.second];if(a>=0&&b>=0&&a!=b)ok2[a][b]=ok2[b][a]=1;}}
  auto start=[&](int c){ vector<int> o; for(int par=0;par<2;par++){ int lo=par?ne:0,hi=par?r:ne; vector<int> pt(r,-1),q; for(int i=lo;i<hi;i++)q.push_back(i); if(q.empty())continue; int left=q.size(); // random repair: an unmatched label takes an allowed partner, whose old partner becomes unmatched
          for(int it=0;it<400000&&left;it++){int a=q[rg()%q.size()];if(pt[a]>=0)continue;int b=q[rg()%q.size()];if(!ok2[a][b])continue;if(pt[b]>=0){pt[pt[b]]=-1;left+=2;}pt[a]=b;pt[b]=a;left-=2;if(left<0)left=0;int cnt=0;if((it&63)==0){for(int z:q)cnt+=pt[z]<0;left=cnt;}}
          for(int z:q)if(pt[z]<0)return false; for(int z:q)if(z<pt[z]){o.push_back(z);o.push_back(pt[z]);} }
      vector<int> n(k+1,0);for(int m=0;m<=k;m++)n[m]=-want[m];int cost=0;for(int i=0;i<r;i+=2){int a=(P[o[i]]+P[o[i+1]])/2,b=abs(P[o[i]]-P[o[i+1]])/2;if(a>k)return false;n[a]++;n[b]++;}for(int m=0;m<=k;m++){cost+=n[m]*n[m];if(n[m]>10)return false;} uint32_t*s=&S[(size_t)c*SZ];fill(s,s+SZ,0);for(int i=0;i<r;i++)s[i/4]|=(uint32_t)o[i]<<(i%4*8);for(int m=0;m<=k;m++)s[OW+m/8]|=(uint32_t)(n[m]+4)<<(m%8*4);s[OW+CW]=(uint32_t)rg()|1;s[OW+CW+1]=cost;s[OW+CW+2]=20;for(int m=0;m<=k;m++){float z=0.7f*g[m];memcpy(&s[OW+CW+3+m],&z,4);}return true; };
  for(int c=0;c<NC;c++){int t=0;while(!start(c)&&++t<200);if(t>=200){puts("NO START");return 3;}}
  vector<uint32_t> C(r+r*MW+k+1,0);for(int i=0;i<r;i++)C[i]=P[i];for(int i=0;i<r;i++)for(int j=0;j<r;j++)if(ok2[i][j])C[r+i*MW+j/32]|=1u<<(j%32); GLuint b[3];glGenBuffers(3,b);glBindBufferBase(GL_SHADER_STORAGE_BUFFER,0,b[0]);glBufferData(GL_SHADER_STORAGE_BUFFER,S.size()*4,S.data(),GL_DYNAMIC_COPY);glBindBufferBase(GL_SHADER_STORAGE_BUFFER,1,b[1]);glBufferData(GL_SHADER_STORAGE_BUFFER,C.size()*4,C.data(),GL_DYNAMIC_DRAW);glBindBufferBase(GL_SHADER_STORAGE_BUFFER,2,b[2]);vector<uint32_t> O(64+k+1,0);glBufferData(GL_SHADER_STORAGE_BUFFER,O.size()*4,O.data(),GL_DYNAMIC_COPY);
  glUniform1f(glGetUniformLocation(pr,"T"),T);glUniform1ui(glGetUniformLocation(pr,"steps"),ST);glUniform1f(glGetUniformLocation(pr,"eta"),(float)eta); auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; uint64_t tried=0,mv=0;int nf=0,rounds=0;double busy=0; vector<long> hist(40,0);
  while(el()<lim){ glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[1]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(r+r*MW)*4,(k+1)*4,g.data());double q0=el();glDispatchCompute(NG,1,1);glMemoryBarrier(GL_ALL_BARRIER_BITS);glFinish();busy+=el()-q0; rounds++;
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,O.size()*4,O.data());mv+=O[1];tried=mv; glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]);glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,S.size()*4,S.data()); vector<double> av(k+1,0);for(int m=0;m<=k;m++)av[m]=(double)(int)O[64+m]/max(1u,O[1]);
    for(int c=0;c<NC;c++){uint32_t*s=&S[(size_t)c*SZ];hist[min<uint32_t>(s[OW+CW+1]/2,39)]++;if(s[OW+CW+1]==0){nf++;printf("FOUND it=%llu sec=%.2f low=0\n",(unsigned long long)tried,el());for(int i=0;i<r;i+=2)printf("%d %d\n",P[(s[i/4]>>(i%4*8))&255],P[(s[(i+1)/4]>>((i+1)%4*8))&255]);puts("");fflush(stdout);start(c);glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*SZ*4,SZ*4,s);}}
    fill(O.begin(),O.end(),0);glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,O.size()*4,O.data()); }
  fprintf(stderr,"solutions %d in %.1f s, moves per second %.2e, %.3f s per dispatch, card busy %.0f%%; ln p(cost 4,6,..):",nf,el(),mv/el(),busy/rounds,100*busy/el());long tt=0;for(long h:hist)tt+=h;for(int i=2;i<14;i++)fprintf(stderr," %.1f",hist[i]?log((double)hist[i]/tt):-99.);fprintf(stderr,"\n"); }

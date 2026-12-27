// The program for the graphics card, shared by karta4.cpp and dostroyka.cpp: many independent chains, each keeps the table of all swaps of two pairs and makes the best one under noise.
// STAGE 1: the outer pairs, goes on after a hit. STAGE 2: finishing a leftover, stops when the pairs fit. PEN1>=0: a pair of negligible weight costs that much, PEN1<0: it is forbidden.
// Written by Gemini (karta4.cpp, 26 December 2026), moved here unchanged except that stage 2 may use PEN1 too.
#pragma once
#define GL_GLEXT_PROTOTYPES
#include <EGL/egl.h>
#include <EGL/eglext.h>
#include <GL/glcorearb.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <utility>
#include <vector>
using namespace std;
static const char* SRC = R"(
layout(local_size_x=LS) in;
struct Inst{uint pq[H]; uint may[H*MW]; int K2[K+1]; int T0[K+1]; int cap[K+1]; float tau[K+1];};
layout(std430,binding=0) buffer St{uint st[];};
layout(std430,binding=1) readonly buffer Co{Inst co[];};
layout(std430,binding=2) buffer Ou{uint nhits; uint moves; uint hits[];};
layout(std430,binding=3) readonly buffer Mp{uint mapW[];};
shared uint tab[TW];
shared uint own[H];
shared uint uv[H];
shared uint hl[H];
shared int rem[H];
shared uint ea[K+1];     // low16: e[m], high16 (signed): a[m]
shared uint k2t0[K+1];   // low16: K2[m], high16 (signed): T0[m]
shared uint accp[ACW];   // two uint16 sums of e[m]
shared uint atp[ATW];    // four uint8 indices per word, indexed by v>>1
#if STAGE==2
shared float gs[K+1];
shared uint may[H*MW];
#endif
shared uint key; shared uint win; shared int bad; shared uint seed; shared uint ch[8]; shared int dl[8];
uniform float eta; uniform uint steps;
const int BIAS=20000; float T256;
uint GW;
#define W GW
int getE(uint m){ return int(ea[m]&0xffffu); }
int getA(uint m){ return int(ea[m])>>16; }
int getK2(uint m){ return int(k2t0[m]&0xffffu); }
int getT0(uint m){ return int(k2t0[m])>>16; }
void setEA(uint m,int ev,int av){ ea[m]=(uint(ev)&0xffffu)|(uint(av)<<16); }
void setAt(uint v,uint i){ uint hv=v>>1,sh=(hv&3u)*8u; atp[hv>>2]=(atp[hv>>2]&~(0xffu<<sh))|(i<<sh); }
uint getAt(uint v){ uint hv=v>>1; return (atp[hv>>2]>>((hv&3u)*8u))&0xffu; }
void put_noat(uint i,uint q){ own[i]=q; uint u=co[W].pq[i]&0xffffu,v=co[W].pq[q]>>16; uv[i]=u|v<<16; hl[i]=((u+v)>>1)|(uint(abs(int(u)-int(v)))>>1)<<16; }
void put(uint i,uint q){ put_noat(i,q); setAt(co[W].pq[q]>>16,i); }
uint idx(uint I,uint J){ uint d=J>=I?J-I:J+H-I,f=H-d; return (d<f||(d==f&&I<J))?(d-1)*H+I:(f-1)*H+J; }
int viol(uint m){ int q=co[W].cap[m],ev=getE(m); return (q&256)!=0?abs(ev-(q&255)):max(0,ev-q); }
int full(uint I,uint J){
  uint qi=own[I],qj=own[J];
#if STAGE==2
  uint m1=(may[I*MW+(qj>>5)]>>(qj&31))&1u, m2=(may[J*MW+(qi>>5)]>>(qi&31))&1u;
#else
  uint m1=(co[W].may[I*MW+(qj>>5)]>>(qj&31))&1u, m2=(co[W].may[J*MW+(qi>>5)]>>(qi&31))&1u;
#endif
#if PEN1<0
  if((m1&m2)==0u) return 50000;
  uint p=uv[I],q=uv[J];
  int ui=int(p&0xffffu),vi=int(p>>16),uj=int(q&0xffffu),vj=int(q>>16);
  uint w1=uint(ui+vj)>>1,w2=uint(abs(ui-vj))>>1,w3=uint(uj+vi)>>1,w4=uint(abs(uj-vi))>>1;
  int pen=0;
#else
  uint p=uv[I],q=uv[J];
  int ui=int(p&0xffffu),vi=int(p>>16),uj=int(q&0xffffu),vj=int(q>>16);
  uint w1=uint(ui+vj)>>1,w2=uint(abs(ui-vj))>>1,w3=uint(uj+vi)>>1,w4=uint(abs(uj-vi))>>1;
  if(max(w1,w3)>K||min(w2,w4)==0) return 50000;
  int pen=PEN1*(int(m1==0u)+int(m2==0u));
#endif
  uint h1=hl[I],h2=hl[J];
  uint l1=h1&0xffffu,l2=h1>>16,l3=h2&0xffffu,l4=h2>>16;
  #define SAME(x) (int(x==l1)+int(x==l2)+int(x==l3)+int(x==l4))
  int c=getK2(w1)*(int(w1==w3)+int(w1==w4)-SAME(w1))+getK2(w2)*(int(w2==w3)+int(w2==w4)-SAME(w2))-getK2(w3)*SAME(w3)-getK2(w4)*SAME(w4)+getK2(l1)*(int(l1==l3)+int(l1==l4))+getK2(l2)*(int(l2==l3)+int(l2==l4));
  return clamp(getA(w1)+getA(w2)+getA(w3)+getA(w4)+c+pen+BIAS,0,40000);
}
void setT(uint x,int v){ uint s=(x&1)*16; int o=int((tab[x>>1]>>s)&0xffffu); atomicAdd(tab[x>>1],uint(v-o)<<s); }
void report(){
  uint n=atomicAdd(nhits,1)*(OW+1);
  if(n<MAXO){
    hits[n]=W;
    for(uint i=0;i<OW;i++){ uint v=0; for(uint b=0;b<4;b++) if(i*4+b<H) v|=own[i*4+b]<<(b*8); hits[n+1+i]=v; }
  }
}
#if STAGE==2
shared uint fin;
bool solves(uint I,uint J){
  int ui=int(uv[I]&0xffffu),vi=int(uv[I]>>16),uj=int(uv[J]&0xffffu),vj=int(uv[J]>>16);
  uint m[8]={hl[I]&0xffffu,hl[I]>>16,hl[J]&0xffffu,hl[J]>>16,uint(ui+vj)>>1,uint(abs(ui-vj))>>1,uint(uj+vi)>>1,uint(abs(uj-vi))>>1};
  if(max(m[4],m[6])>K||min(m[5],m[7])==0) return false;
  int b=bad;
  for(int q=0;q<8;q++){
    bool first=true; int d=0;
    for(int p=0;p<8;p++) if(m[p]==m[q]){ if(p<q) first=false; d+=p<4?-1:1; }
    if(first&&d!=0){ int w=co[W].cap[m[q]],n=getE(m[q]); b+=(w&256)!=0?abs(n+d-(w&255))-abs(n-(w&255)):max(0,n+d-w)-max(0,n-w); }
  }
  return b==0;
}
#endif
void main(){
  GW=mapW[gl_WorkGroupID.x];
  uint L=gl_LocalInvocationID.x,base=W*SZ;
  uint nxt=st[base+OW+CW+2];
  T256=256.0*uintBitsToFloat(st[base+OW+CW+3]);
  for(uint i=L;i<ATW;i+=LS) atp[i]=0xffffffffu;
  for(uint i=L;i<TW;i+=LS) tab[i]=0xC350C350u;
  for(uint i=L;i<ACW;i+=LS) accp[i]=0u;
#if STAGE==2
  for(uint i=L;i<H*MW;i+=LS) may[i]=co[W].may[i];
#endif
  for(uint m=L;m<=K;m+=LS){
    int k2=co[W].K2[m],t0=co[W].T0[m];
    k2t0[m]=(uint(k2)&0xffffu)|(uint(t0)<<16);
    int ev=int((st[base+OW+(m>>3)]>>((m&7)*4))&15u);
    float gm=uintBitsToFloat(st[base+OW+CW+4+m]);
#if STAGE==2
    gs[m]=gm;
#endif
    int av=int(round(256.0*gm))+t0+k2*ev;
    setEA(m,ev,av);
  }
  if(L==0){
    seed=st[base+OW+CW]; bad=int(st[base+OW+CW+1]); key=0xffffffffu;
#if STAGE==2
    fin=0xffffffffu;
#endif
  }
  barrier();
  for(uint i=L;i<H;i+=LS) put_noat(i,(st[base+(i>>2)]>>((i&3)*8))&255u);
  barrier();
  if(L==0){ for(uint i=0;i<H;i++) setAt(uv[i]>>16,i); }
  barrier();
  uint x=(seed^(L*0x9E3779B9u))*0x85EBCA6Bu|1u;
  bool build=true,run=STAGE==1||bad!=0;
  uint done=0;
  for(uint s=0;s<steps&&run;s++){
    done++;
    if(build){
      for(uint i=L;i<H;i+=LS){ uint h1=hl[i]&0xffffu,l1=hl[i]>>16; rem[i]=getK2(h1)+getK2(l1)-getA(h1)-getA(l1); }
      for(uint z=L;z<H*(H/2);z+=LS){ uint i=z%H,j=i+z/H+1; if(j>=H)j-=H; if(idx(i,j)==z) setT(z,full(i,j)); }
      barrier(); build=false;
    }
    int bv=1<<29; uint bz=0;
    { uint i=2*L,q=1; while(i>=H){i-=H;q++;}
      for(uint z=L;q<=H/2;z+=LS){
        uint w=tab[z];
        x^=x<<13;x^=x>>17;x^=x<<5;
        vec2 nz=T256*log(-log((vec2(x&0xffffu,x>>16)+0.5)*(1.0/65536.0)));
        uint j=i+q; if(j>=H)j-=H;
        int v=int(w&0xffffu)+rem[i]+rem[j]+int(nz.x);
        if(v<bv){bv=v;bz=i|j<<16;}
        uint i2=i+1,q2=q; if(i2>=H){i2=0;q2++;}
        if(q2<=H/2){ j=i2+q2; if(j>=H)j-=H; v=int(w>>16)+rem[i2]+rem[j]+int(nz.y); if(v<bv){bv=v;bz=i2|j<<16;} }
        i+=2*LS; while(i>=H){i-=H;q++;}
      }
    }
    atomicMin(key,(uint(clamp(bv+30000,0,4000000))<<9)|L); barrier();
    if((key&511u)==L) win=bz;
    barrier();
    if(L==0){
      uint I=win&0xffffu,J=win>>16,o1=hl[I],o2=hl[J],qi=own[I],qj=own[J];
      put(I,qj); put(J,qi);
      uint w1=hl[I],w2=hl[J];
      ch[0]=o1&0xffffu;ch[1]=o1>>16;ch[2]=o2&0xffffu;ch[3]=o2>>16;
      ch[4]=w1&0xffffu;ch[5]=w1>>16;ch[6]=w2&0xffffu;ch[7]=w2>>16;
      for(int q=0;q<8;q++){ uint m=ch[q]; bad-=viol(m); int ev=getE(m)+(q<4?-1:1); setEA(m,ev,getA(m)); bad+=viol(m); }
      for(int q=0;q<8;q++){
        uint m=ch[q]; int ev=getE(m);
#if STAGE==2
        float gm=gs[m];
#else
        float gm=uintBitsToFloat(st[base+OW+CW+4+m]);
#endif
        int na=int(round(256.0*gm))+getT0(m)+getK2(m)*ev; dl[q]=na-getA(m); setEA(m,ev,na);
      }
      key=0xffffffffu;
    }
    barrier();
    uint I=win&0xffffu,J=win>>16;
    for(uint i=L;i<H;i+=LS){ uint h1=hl[i]&0xffffu,l1=hl[i]>>16; rem[i]=getK2(h1)+getK2(l1)-getA(h1)-getA(l1); }
#if STAGE==2
    for(uint iq=L;iq<H*8u;iq+=LS){
      uint i=iq>>3, q=iq&7u;
      if(i!=I&&i!=J&&dl[q]!=0){
        int ui=int(uv[i]&0xffffu), m2=2*int(ch[q]);
        for(int f=0;f<3;f++){
          int v=f==0?m2-ui:(f==1?ui-m2:ui+m2);
          if(v>0&&v<int(LN)){
            uint j=getAt(uint(v));
            if(j!=255u&&j!=i&&j!=I&&j!=J){ uint t=idx(i,j); atomicAdd(tab[t>>1],uint(dl[q])<<((t&1)*16)); }
          }
        }
      }
    }
    barrier();
    for(uint k2=L;k2<2u*H;k2+=LS){
      uint j=k2<H?k2:k2-H;
      if(k2<H){ if(j!=I) setT(idx(I,j),full(I,j)); }
      else { if(j!=J&&j!=I) setT(idx(J,j),full(J,j)); }
    }
#else
    for(uint i=L;i<H;i+=LS){
      int ui=int(uv[i]&0xffffu);
      if(i!=I&&i!=J) for(int q=0;q<8;q++) if(dl[q]!=0){
        int m2=2*int(ch[q]);
        for(int f=0;f<3;f++){
          int v=f==0?m2-ui:(f==1?ui-m2:ui+m2);
          if(v>0&&v<int(LN)){
            uint j=getAt(uint(v));
            if(j!=255u&&j!=i&&j!=I&&j!=J){ uint t=idx(i,j); atomicAdd(tab[t>>1],uint(dl[q])<<((t&1)*16)); }
          }
        }
      }
    }
    barrier();
    for(uint j=L;j<H;j+=LS){ if(j!=I)setT(idx(I,j),full(I,j)); if(j!=J&&j!=I)setT(idx(J,j),full(J,j)); }
#endif
    if((s&3)==0) for(uint p=L;p<ACW;p+=LS){ uint m0=2*p,m1=m0+1; uint v=uint(getE(m0))+(m1<=K?(uint(getE(m1))<<16):0u); accp[p]+=v; }
#if STAGE==1
    if(nxt>0)nxt--; else if(bad==0){ nxt=SKIP; if(L==0)report(); }
#else
    if(bad==0){ if(L==0)report(); run=false; }
    else if(bad<=4){
      barrier();
      for(uint z=L;z<H*(H/2);z+=LS){ uint i=z%H,j=i+z/H+1; if(j>=H)j-=H; if(solves(i,j)) atomicMin(fin,i<<16|j); }
      barrier();
      if(fin!=0xffffffffu){
        if(L==0){ uint i=fin>>16,j=fin&0xffffu,q=own[i]; own[i]=own[j]; own[j]=q; bad=0; report(); }
        run=false;
      }
    }
#endif
    barrier();
    if((s+1)%400==0){
      for(uint m=L;m<=K;m+=LS){
        uint ac=(accp[m>>1]>>((m&1)*16))&0xffffu;
        float diff=float(ac)-100.0*co[W].tau[m];
#if STAGE==2
        float gm=clamp(gs[m]+0.02*eta*diff,-GCLAMP,GCLAMP);
        gs[m]=gm;
#else
        float gm=uintBitsToFloat(st[base+OW+CW+4+m]);
        gm=clamp(gm+0.02*eta*diff,-GCLAMP,GCLAMP);
        st[base+OW+CW+4+m]=floatBitsToUint(gm);
#endif
        int ev=getE(m);
        setEA(m,ev,int(round(256.0*gm))+getT0(m)+getK2(m)*ev);
      }
      barrier();
      for(uint p=L;p<ACW;p+=LS) accp[p]=0u;
      build=true; barrier();
    }
  }
  if(L==0){
    for(uint i=0;i<OW;i++){ uint v=0; for(uint b=0;b<4;b++) if(i*4+b<H) v|=own[i*4+b]<<(b*8); st[base+i]=v; }
    for(uint i=0;i<CW;i++){ uint v=0; for(uint b=0;b<8;b++) if(i*8+b<=K) v|=uint(min(getE(i*8+b),15))<<(b*4); st[base+OW+i]=v; }
    st[base+OW+CW]=x; st[base+OW+CW+1]=uint(bad); st[base+OW+CW+2]=nxt; atomicAdd(moves,done);
  }
#if STAGE==2
  for(uint m=L;m<=K;m+=LS) st[base+OW+CW+4+m]=floatBitsToUint(gs[m]);
#endif
}
)";
struct Part{
  int H,OW,CW,MW,SZ,CS,n,steps,cap;
  GLuint pr=0,b[4];
  vector<uint32_t> O, mp;
  Part(int h,int k,int n_,int st,int hits):H(h),OW((h+3)/4),CW(k/8+1),MW((h+31)/32),SZ(OW+CW+4+k+1),CS(h+h*MW+4*(k+1)),n(n_),steps(st),cap(hits),O(2+(size_t)hits*(OW+1),0),mp(n_,0){
    for(int i=0;i<n_;i++) mp[i]=i;
  }
  bool build(int stage,int k,int skip,float eta,int pen1,float gclamp){
    string src="#version 450\n";
    auto def=[&](const char*a,long x,const char*u="u"){ src+=string("#define ")+a+" "+to_string(x)+u+"\n"; };
    int ln = 2*k+2, ln_half = (ln+1)/2, atw = (ln_half+3)/4, acw = (k+2)/2;
    int tw = (H*(H/2)+1)/2;
    def("STAGE",stage,""); def("H",H); def("K",k); def("OW",OW); def("CW",CW); def("MW",MW);
    def("SZ",SZ); def("TW",tw); def("LN",ln); def("ATW",atw); def("ACW",acw);
    def("SKIP",skip); def("PEN1",pen1,""); def("MAXO",(long)cap*(OW+1));
    src += "#define GCLAMP " + to_string(gclamp) + "\n";
    const char* ls = getenv(stage==1?"LS1":"LS2");
    src += string("#define LS ") + (ls ? ls : stage==1 ? "256" : "128") + "\n" + SRC;
    const char* cs = src.c_str(); char log_[4000]; GLint ok;
    GLuint s = glCreateShader(GL_COMPUTE_SHADER); glShaderSource(s,1,&cs,0); glCompileShader(s);
    glGetShaderiv(s,GL_COMPILE_STATUS,&ok); if(!ok){ glGetShaderInfoLog(s,4000,0,log_); fprintf(stderr,"%s\n",log_); return false; }
    pr = glCreateProgram(); glAttachShader(pr,s); glLinkProgram(pr);
    glGetProgramiv(pr,GL_LINK_STATUS,&ok); if(!ok){ glGetProgramInfoLog(pr,4000,0,log_); fprintf(stderr,"%s\n",log_); return false; }
    glUseProgram(pr); glUniform1ui(glGetUniformLocation(pr,"steps"),steps); glUniform1f(glGetUniformLocation(pr,"eta"),eta);
    glGenBuffers(4,b);
    const size_t bytes[4]={(size_t)n*SZ*4,(size_t)n*CS*4,O.size()*4,(size_t)n*4};
    for(int i=0;i<4;i++){ vector<char> z(bytes[i],0); glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[i]); glBufferData(GL_SHADER_STORAGE_BUFFER,bytes[i],z.data(),GL_DYNAMIC_COPY); }
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[3]); glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,(size_t)n*4,mp.data());
    return true;
  }
  void put(int c,const vector<uint32_t>&st,const vector<uint32_t>*C){
    glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]); glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*SZ*4,SZ*4,st.data());
    if(C){ glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[1]); glBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*CS*4,CS*4,C->data()); }
  }
  void begin(int n_active=-1, const vector<uint32_t>* active_list=nullptr){
    int nw = n_active >= 0 ? n_active : n;
    if(nw <= 0) return;
    glUseProgram(pr);
    if(active_list){ glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[3]); glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,(size_t)nw*4,active_list->data()); }
    for(int i=0;i<4;i++) glBindBufferBase(GL_SHADER_STORAGE_BUFFER,i,b[i]);
    O[0]=O[1]=0; glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]); glBufferSubData(GL_SHADER_STORAGE_BUFFER,0,8,O.data());
    glDispatchCompute(nw,1,1); glMemoryBarrier(GL_ALL_BARRIER_BITS);
  }
  int end(){
    glFinish(); glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[2]);
    glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,0,8,O.data());
    const int h=min<int>(O[0],cap);
    if(h) glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,8,(size_t)h*(OW+1)*4,O.data()+2);
    return h;
  }
  pair<int,vector<int>> hit(int i){
    const uint32_t* q=&O[2+(size_t)i*(OW+1)];
    vector<int> o(H);
    for(int j=0;j<H;j++) o[j]=(q[1+j/4]>>(j%4*8))&255;
    return {(int)q[0],o};
  }
  vector<uint32_t> get(int c){ vector<uint32_t> s(SZ); glBindBuffer(GL_SHADER_STORAGE_BUFFER,b[0]); glGetBufferSubData(GL_SHADER_STORAGE_BUFFER,(size_t)c*SZ*4,SZ*4,s.data()); return s; }   // for tests
};
// the context for the calling thread; nullptr, or what went wrong
static const char* card_open(){
  EGLDisplay dp=eglGetPlatformDisplay(EGL_PLATFORM_SURFACELESS_MESA,EGL_DEFAULT_DISPLAY,0); if(!eglInitialize(dp,0,0)) return "NO EGL"; eglBindAPI(EGL_OPENGL_API);
  EGLint ca[]={EGL_CONTEXT_MAJOR_VERSION,4,EGL_CONTEXT_MINOR_VERSION,5,EGL_NONE}; EGLContext cx=eglCreateContext(dp,EGL_NO_CONFIG_KHR,EGL_NO_CONTEXT,ca); return cx&&eglMakeCurrent(dp,EGL_NO_SURFACE,EGL_NO_SURFACE,cx)?nullptr:"NO CONTEXT"; }
static size_t card_memory(){ GLint v=0; glGetIntegerv(GL_MAX_COMPUTE_SHARED_MEMORY_SIZE,&v); return v>0?v:32768; }

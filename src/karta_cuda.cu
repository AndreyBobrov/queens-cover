// The chains of karta_shader.h for NVIDIA cards. One block of threads is one chain; its table of all swaps lies in shared memory (H*H bytes), therefore boards above about 1550 need more than the usual 48 KB:
// Turing (2080 Ti) allows 64 KB per block, Ada (4090) 99 KB. The steps are those of the OpenGL version, line by line.
// build: nvcc -O3 -std=c++17 -use_fast_math -c src/karta_cuda.cu -o build/karta_cuda.o       without a card: g++ -DEMU -x c++ (cuda_na_cpu.h plays the card on the processor, for tests)
#ifdef EMU
#include "cuda_na_cpu.h"
#else
#include <cuda_runtime.h>
#define FAST(name) extern __shared__ uint32_t name[]
#define LOG2(x) __log2f(x)
#endif
#include "karta_cuda.h"
#include <algorithm>
#include <cstring>
#include <cmath>
typedef uint32_t u32;
struct Par{ int stage,H,K,OW,CW,MW,SZ,CS,TW,LN,ATW,ACW,SKIP,PEN1,steps; u32 MAXO; float eta,gclamp; int o_tab,o_own,o_uv,o_hl,o_rem,o_ea,o_kt,o_ac,o_at,o_gs,o_may,words; };
#define FN __device__ __forceinline__
template<int STAGE,bool SOFT> struct Chain_{
  const Par&P; const u32 W; const u32*pq,*mayg; const int*K2,*T0,*cap; const float*tau; u32*sb,*ou;
  u32*sc,*tab,*own,*uv,*hl,*ea,*kt,*ac,*at,*may; int*rem; float*gs;              // sc: 0 key, 1 win, 2 bad, 3 seed, 4 fin, 8.. changed magnitudes, 16.. change of their value
  FN int getE(u32 m)const{ return int(ea[m]&0xffffu); }
  FN int getA(u32 m)const{ return int(ea[m])>>16; }
  FN int getK2(u32 m)const{ return int(kt[m]&0xffffu); }
  FN int getT0(u32 m)const{ return int(kt[m])>>16; }
  FN void setEA(u32 m,int e,int a){ ea[m]=(u32(e)&0xffffu)|(u32(a)<<16); }
  FN void setAt(u32 v,u32 i){ const u32 h=v>>1,s=(h&3u)*8u; at[h>>2]=(at[h>>2]&~(0xffu<<s))|(i<<s); }
  FN u32 getAt(u32 v)const{ const u32 h=v>>1; return (at[h>>2]>>((h&3u)*8u))&0xffu; }
  FN void put_noat(u32 i,u32 q){ own[i]=q; const u32 u=pq[i]&0xffffu,v=pq[q]>>16; uv[i]=u|v<<16; hl[i]=((u+v)>>1)|(u32(abs(int(u)-int(v)))>>1)<<16; }
  FN void put(u32 i,u32 q){ put_noat(i,q); setAt(pq[q]>>16,i); }
  FN u32 idx(u32 I,u32 J)const{ const u32 H=P.H,d=J>=I?J-I:J+H-I,f=H-d; return (d<f||(d==f&&I<J))?(d-1)*H+I:(f-1)*H+J; }
  FN int viol(u32 m)const{ const int q=cap[m],e=getE(m); return (q&256)?abs(e-(q&255)):max(0,e-q); }
  FN int full(u32 I,u32 J)const{
    const u32 qi=own[I],qj=own[J]; const u32*my=STAGE==2?may:mayg; const u32 m1=(my[I*P.MW+(qj>>5)]>>(qj&31))&1u,m2=(my[J*P.MW+(qi>>5)]>>(qi&31))&1u;
    if(!SOFT&&(m1&m2)==0u) return 50000;
    const u32 p=uv[I],q=uv[J]; const int ui=int(p&0xffffu),vi=int(p>>16),uj=int(q&0xffffu),vj=int(q>>16);
    const u32 w1=u32(ui+vj)>>1,w2=u32(abs(ui-vj))>>1,w3=u32(uj+vi)>>1,w4=u32(abs(uj-vi))>>1; int pen=0;
    if(SOFT){ if(max(w1,w3)>u32(P.K)||min(w2,w4)==0) return 50000; pen=P.PEN1*(int(m1==0u)+int(m2==0u)); }
    const u32 h1=hl[I],h2=hl[J],l1=h1&0xffffu,l2=h1>>16,l3=h2&0xffffu,l4=h2>>16;
    #define SAME(x) (int(x==l1)+int(x==l2)+int(x==l3)+int(x==l4))
    const int c=getK2(w1)*(int(w1==w3)+int(w1==w4)-SAME(w1))+getK2(w2)*(int(w2==w3)+int(w2==w4)-SAME(w2))-getK2(w3)*SAME(w3)-getK2(w4)*SAME(w4)+getK2(l1)*(int(l1==l3)+int(l1==l4))+getK2(l2)*(int(l2==l3)+int(l2==l4));
    #undef SAME
    return max(0,min(40000,getA(w1)+getA(w2)+getA(w3)+getA(w4)+c+pen+20000));
  }
  FN void setT(u32 x,int v){ const u32 s=(x&1)*16; const int o=int((tab[x>>1]>>s)&0xffffu); atomicAdd(&tab[x>>1],u32(v-o)<<s); }
  FN void report(){ const u32 n=atomicAdd(&ou[0],1u)*(P.OW+1); if(n<P.MAXO){ u32*h=ou+2+n; h[0]=W; for(int i=0;i<P.OW;i++){ u32 v=0; for(int b=0;b<4;b++) if(i*4+b<P.H) v|=own[i*4+b]<<(b*8); h[1+i]=v; } } }
  FN bool solves(u32 I,u32 J)const{
    const int ui=int(uv[I]&0xffffu),vi=int(uv[I]>>16),uj=int(uv[J]&0xffffu),vj=int(uv[J]>>16);
    const u32 m[8]={hl[I]&0xffffu,hl[I]>>16,hl[J]&0xffffu,hl[J]>>16,u32(ui+vj)>>1,u32(abs(ui-vj))>>1,u32(uj+vi)>>1,u32(abs(uj-vi))>>1};
    if(max(m[4],m[6])>u32(P.K)||min(m[5],m[7])==0) return false;
    int b=int(sc[2]);
    for(int q=0;q<8;q++){ bool first=true; int d=0; for(int p=0;p<8;p++) if(m[p]==m[q]){ if(p<q) first=false; d+=p<4?-1:1; }
      if(first&&d!=0){ const int w=cap[m[q]],n=getE(m[q]); b+=(w&256)?abs(n+d-(w&255))-abs(n-(w&255)):max(0,n+d-w)-max(0,n-w); } }
    return b==0;
  }
};
template<int STAGE,bool SOFT> __global__ void chain(Par P,u32*st,const u32*co,u32*ou,const u32*mapW){
  FAST(fast); const u32 L=threadIdx.x,LS=blockDim.x,W=mapW[blockIdx.x],H=P.H,K=P.K; const int KK=P.K+1; u32*sb=st+(size_t)W*P.SZ; const u32*cb=co+(size_t)W*P.CS; const int*ci=(const int*)(cb+H+H*P.MW);
  Chain_<STAGE,SOFT> c={P,W,cb,cb+H,ci,ci+KK,ci+2*KK,(const float*)(ci+3*KK),sb,ou,fast,fast+P.o_tab,fast+P.o_own,fast+P.o_uv,fast+P.o_hl,fast+P.o_ea,fast+P.o_kt,fast+P.o_ac,fast+P.o_at,fast+P.o_may,(int*)(fast+P.o_rem),(float*)(fast+P.o_gs)};
  u32*sc=c.sc,*ch=sc+8; int*dl=(int*)(sc+16); const int head=P.OW+P.CW,gg=head+4; u32 nxt=sb[head+2]; const float T256=256.0f*__uint_as_float(sb[head+3])*0.69314718f; const u32 half=H/2,all=H*half;
  auto remake=[&]{ for(u32 i=L;i<H;i+=LS){ const u32 h=c.hl[i]&0xffffu,l=c.hl[i]>>16; c.rem[i]=c.getK2(h)+c.getK2(l)-c.getA(h)-c.getA(l); } };
  for(u32 i=L;i<(u32)P.ATW;i+=LS) c.at[i]=0xffffffffu;
  for(u32 i=L;i<(u32)P.TW;i+=LS) c.tab[i]=0xC350C350u;
  for(u32 i=L;i<(u32)P.ACW;i+=LS) c.ac[i]=0u;
  if(STAGE==2) for(u32 i=L;i<H*P.MW;i+=LS) c.may[i]=c.mayg[i];
  for(u32 m=L;m<=K;m+=LS){ const int k2=c.K2[m],t0=c.T0[m]; c.kt[m]=(u32(k2)&0xffffu)|(u32(t0)<<16); const int e=int((sb[P.OW+(m>>3)]>>((m&7)*4))&15u); const float g=__uint_as_float(sb[gg+m]); if(STAGE==2) c.gs[m]=g; c.setEA(m,e,int(rintf(256.0f*g))+t0+k2*e); }
  if(L==0){ sc[3]=sb[head]; sc[2]=sb[head+1]; sc[0]=0xffffffffu; sc[4]=0xffffffffu; }
  __syncthreads();
  for(u32 i=L;i<H;i+=LS) c.put_noat(i,(sb[i>>2]>>((i&3)*8))&255u);
  __syncthreads();
  if(L==0) for(u32 i=0;i<H;i++) c.setAt(c.uv[i]>>16,i);
  __syncthreads();
  u32 x=(sc[3]^(L*0x9E3779B9u))*0x85EBCA6Bu|1u; bool build=true,run=STAGE==1||sc[2]!=0; u32 done=0;
  for(int s=0;s<P.steps&&run;s++){
    done++;
    if(build){ remake(); for(u32 z=L;z<all;z+=LS){ u32 i=z%H,j=i+z/H+1; if(j>=H)j-=H; if(c.idx(i,j)==z) c.setT(z,c.full(i,j)); } __syncthreads(); build=false; }
    int bv=1<<29; u32 bz=0;
    { u32 i=2*L,q=1; while(i>=H){i-=H;q++;}
      for(u32 z=L;q<=half;z+=LS){
        const u32 w=c.tab[z]; x^=x<<13;x^=x>>17;x^=x<<5;                          // two table entries and two Gumbel variables at a time
        const float n1=T256*LOG2(-0.69314718f*LOG2((float(x&0xffffu)+0.5f)*(1.0f/65536.0f))),n2=T256*LOG2(-0.69314718f*LOG2((float(x>>16)+0.5f)*(1.0f/65536.0f)));
        u32 j=i+q; if(j>=H)j-=H; int v=int(w&0xffffu)+c.rem[i]+c.rem[j]+int(n1); if(v<bv){bv=v;bz=i|j<<16;}
        u32 i2=i+1,q2=q; if(i2>=H){i2=0;q2++;} if(q2<=half){ j=i2+q2; if(j>=H)j-=H; v=int(w>>16)+c.rem[i2]+c.rem[j]+int(n2); if(v<bv){bv=v;bz=i2|j<<16;} }
        i+=2*LS; while(i>=H){i-=H;q++;}
      } }
    atomicMin(&sc[0],(u32(max(0,min(4000000,bv+30000)))<<9)|L); __syncthreads();
    if((sc[0]&511u)==L) sc[1]=bz;
    __syncthreads();
    if(L==0){ const u32 I=sc[1]&0xffffu,J=sc[1]>>16,o1=c.hl[I],o2=c.hl[J],qi=c.own[I],qj=c.own[J]; c.put(I,qj); c.put(J,qi); const u32 w1=c.hl[I],w2=c.hl[J];
      ch[0]=o1&0xffffu;ch[1]=o1>>16;ch[2]=o2&0xffffu;ch[3]=o2>>16;ch[4]=w1&0xffffu;ch[5]=w1>>16;ch[6]=w2&0xffffu;ch[7]=w2>>16; int bad=int(sc[2]);
      for(int q=0;q<8;q++){ const u32 m=ch[q]; bad-=c.viol(m); c.setEA(m,c.getE(m)+(q<4?-1:1),c.getA(m)); bad+=c.viol(m); } sc[2]=u32(bad);
      for(int q=0;q<8;q++){ const u32 m=ch[q]; const int e=c.getE(m); const float g=STAGE==2?c.gs[m]:__uint_as_float(sb[gg+m]); const int na=int(rintf(256.0f*g))+c.getT0(m)+c.getK2(m)*e; dl[q]=na-c.getA(m); c.setEA(m,e,na); }
      sc[0]=0xffffffffu; }
    __syncthreads();
    const u32 I=sc[1]&0xffffu,J=sc[1]>>16; remake();
    for(u32 y=L;y<H*8u;y+=LS){ const u32 i=y>>3,q=y&7u; if(i==I||i==J||dl[q]==0) continue; const int ui=int(c.uv[i]&0xffffu),m2=2*int(ch[q]);
      for(int f=0;f<3;f++){ const int v=f==0?m2-ui:(f==1?ui-m2:ui+m2); if(v>0&&v<P.LN){ const u32 j=c.getAt(u32(v)); if(j!=255u&&j!=i&&j!=I&&j!=J){ const u32 t=c.idx(i,j); atomicAdd(&c.tab[t>>1],u32(dl[q])<<((t&1)*16)); } } } }
    __syncthreads();
    for(u32 y=L;y<2u*H;y+=LS){ const u32 j=y<H?y:y-H; if(y<H){ if(j!=I) c.setT(c.idx(I,j),c.full(I,j)); } else if(j!=J&&j!=I) c.setT(c.idx(J,j),c.full(J,j)); }
    if((s&3)==0) for(u32 p=L;p<(u32)P.ACW;p+=LS){ const u32 m0=2*p,m1=m0+1; c.ac[p]+=u32(c.getE(m0))+(m1<=K?(u32(c.getE(m1))<<16):0u); }
    const int bad=int(sc[2]);
    if(STAGE==1){ if(nxt>0) nxt--; else if(bad==0){ nxt=P.SKIP; if(L==0) c.report(); } }
    else if(bad==0){ if(L==0) c.report(); run=false; }
    else if(bad<=4){ __syncthreads();
      for(u32 z=L;z<all;z+=LS){ u32 i=z%H,j=i+z/H+1; if(j>=H)j-=H; if(c.solves(i,j)) atomicMin(&sc[4],i<<16|j); }
      __syncthreads();
      if(sc[4]!=0xffffffffu){ __syncthreads(); if(L==0){ const u32 i=sc[4]>>16,j=sc[4]&0xffffu,q=c.own[i]; c.own[i]=c.own[j]; c.own[j]=q; sc[2]=0; c.report(); } run=false; } }
    __syncthreads();
    if((s+1)%400==0){
      for(u32 m=L;m<=K;m+=LS){ const float diff=float((c.ac[m>>1]>>((m&1)*16))&0xffffu)-100.0f*c.tau[m]; float g=(STAGE==2?c.gs[m]:__uint_as_float(sb[gg+m]))+0.02f*P.eta*diff; g=fmaxf(-P.gclamp,fminf(P.gclamp,g)); if(STAGE==2) c.gs[m]=g; else sb[gg+m]=__float_as_uint(g);
        const int e=c.getE(m); c.setEA(m,e,int(rintf(256.0f*g))+c.getT0(m)+c.getK2(m)*e); }
      __syncthreads(); for(u32 p=L;p<(u32)P.ACW;p+=LS) c.ac[p]=0u; build=true; __syncthreads(); }
  }
  if(L==0){ for(int i=0;i<P.OW;i++){ u32 v=0; for(int b=0;b<4;b++) if(i*4+b<P.H) v|=c.own[i*4+b]<<(b*8); sb[i]=v; } for(int i=0;i<P.CW;i++){ u32 v=0; for(int b=0;b<8;b++) if(i*8+b<=P.K) v|=u32(min(c.getE(i*8+b),15))<<(b*4); sb[P.OW+i]=v; }
    sb[head]=x; sb[head+1]=sc[2]; sb[head+2]=nxt; atomicAdd(&ou[1],done); }
  if(STAGE==2) for(u32 m=L;m<=K;m+=LS) sb[gg+m]=__float_as_uint(c.gs[m]);
}
// ---- the processor's side
#ifdef EMU
void emu_invoke(const void*f,void**a){ ((void(*)(Par,u32*,const u32*,u32*,const u32*))f)(*(Par*)a[0],*(u32**)a[1],*(u32**)a[2],*(u32**)a[3],*(u32**)a[4]); }
#endif
#define OK(x) do{ cudaError_t e_=(x); if(e_!=cudaSuccess){ fprintf(stderr,"CUDA: %s at line %d\n",cudaGetErrorString(e_),__LINE__); exit(3); } }while(0)
static int fast_limit=0;
const char* card_open(){ int n=0; if(cudaGetDeviceCount(&n)!=cudaSuccess||n<1) return "no NVIDIA card"; const char*g=getenv("GPU"); const int dev=g?atoi(g):0; if(cudaSetDevice(dev)!=cudaSuccess) return "the card does not answer"; OK(cudaDeviceGetAttribute(&fast_limit,cudaDevAttrMaxSharedMemoryPerBlockOptin,dev)); return nullptr; }
size_t card_memory(){ return fast_limit; }
// every Part has its own queue of commands and page-locked buffers, so that one Part can be filled while another one runs (the plain cudaMemcpy would wait for both)
struct Part::Dev{ Par P; u32*st=nullptr,*co=nullptr,*ou=nullptr,*mp=nullptr,*hst=nullptr,*hco=nullptr,*hou=nullptr,*hmp=nullptr; bool whole=false; const void*fn=nullptr; int LS=256; cudaStream_t q=0; size_t osize=0; };
Part::Part(int h,int k,int n_,int st,int hits):H(h),OW((h+3)/4),CW(k/8+1),MW((h+31)/32),SZ(OW+CW+4+k+1),CS(h+h*MW+4*(k+1)),n(n_),steps(st),cap(hits),O(2+(size_t)hits*(OW+1),0){}
Part::~Part(){ if(!d)return; cudaFree(d->st);cudaFree(d->co);cudaFree(d->ou);cudaFree(d->mp); cudaFreeHost(d->hst);cudaFreeHost(d->hco);cudaFreeHost(d->hou);cudaFreeHost(d->hmp); cudaStreamDestroy(d->q); delete d; }
bool Part::build(int stage,int k,int skip,float eta,int pen1,float gclamp){
  d=new Dev; Par&P=d->P; P={}; P.stage=stage;P.H=H;P.K=k;P.OW=OW;P.CW=CW;P.MW=MW;P.SZ=SZ;P.CS=CS;P.TW=(H*(H/2)+1)/2;P.LN=2*k+2;P.ATW=((P.LN+1)/2+3)/4;P.ACW=(k+2)/2;P.SKIP=skip;P.PEN1=pen1;P.steps=steps;P.MAXO=(u32)((long)cap*(OW+1));P.eta=eta;P.gclamp=gclamp;
  int o=24; auto take=[&](int w){ const int a=o; o+=w; return a; }; P.o_tab=take(P.TW);P.o_own=take(H);P.o_uv=take(H);P.o_hl=take(H);P.o_rem=take(H);P.o_ea=take(k+1);P.o_kt=take(k+1);P.o_ac=take(P.ACW);P.o_at=take(P.ATW);P.o_gs=take(stage==2?k+1:0);P.o_may=take(stage==2?H*MW:0);P.words=o;
  if((long)o*4>fast_limit){ fprintf(stderr,"a chain needs %d bytes of shared memory, the card gives %d\n",o*4,fast_limit); return false; }
  d->fn=stage==1?(pen1>=0?(const void*)chain<1,true>:(const void*)chain<1,false>):(pen1>=0?(const void*)chain<2,true>:(const void*)chain<2,false>);
  const char*ls=getenv(stage==1?"LS1":"LS2"); d->LS=ls?atoi(ls):stage==1?256:128; OK(cudaFuncSetAttribute(d->fn,cudaFuncAttributeMaxDynamicSharedMemorySize,o*4));
  OK(cudaStreamCreateWithFlags(&d->q,cudaStreamNonBlocking)); d->osize=O.size()*4; OK(cudaMalloc((void**)&d->st,(size_t)n*SZ*4)); OK(cudaMalloc((void**)&d->co,(size_t)n*CS*4)); OK(cudaMalloc((void**)&d->ou,d->osize)); OK(cudaMalloc((void**)&d->mp,(size_t)n*4)); /* everything through d->q: the plain cudaMemset goes on beside it and once wiped the first chain after it was filled */ OK(cudaMallocHost((void**)&d->hst,(size_t)n*SZ*4)); OK(cudaMallocHost((void**)&d->hco,(size_t)n*CS*4)); OK(cudaMallocHost((void**)&d->hou,d->osize)); OK(cudaMallocHost((void**)&d->hmp,(size_t)n*4)); OK(cudaMemsetAsync(d->st,0,(size_t)n*SZ*4,d->q)); OK(cudaMemsetAsync(d->co,0,(size_t)n*CS*4,d->q)); return true;
}
void Part::put(int c,const vector<u32>&s,const vector<u32>*C){ u32*h=d->hst+(size_t)c*SZ; memcpy(h,s.data(),(size_t)SZ*4); OK(cudaMemcpyAsync(d->st+(size_t)c*SZ,h,(size_t)SZ*4,cudaMemcpyHostToDevice,d->q)); if(C){ u32*g=d->hco+(size_t)c*CS; memcpy(g,C->data(),(size_t)CS*4); OK(cudaMemcpyAsync(d->co+(size_t)c*CS,g,(size_t)CS*4,cudaMemcpyHostToDevice,d->q)); } }   // only between end() and begin()
void Part::begin(int na,const vector<u32>*act){ const int nw=na>=0?na:n; if(nw<=0) return; if(act||!d->whole){ for(int i=0;i<nw;i++)d->hmp[i]=act?(*act)[i]:i; OK(cudaMemcpyAsync(d->mp,d->hmp,(size_t)nw*4,cudaMemcpyHostToDevice,d->q)); d->whole=!act&&nw==n; }
  OK(cudaMemsetAsync(d->ou,0,8,d->q)); void*a[5]={&d->P,&d->st,&d->co,&d->ou,&d->mp}; OK(cudaLaunchKernel(d->fn,dim3(nw),dim3(d->LS),a,(size_t)d->P.words*4,d->q)); OK(cudaMemcpyAsync(d->hou,d->ou,d->osize,cudaMemcpyDeviceToHost,d->q)); }
int Part::end(){ OK(cudaStreamSynchronize(d->q)); O[0]=d->hou[0]; O[1]=d->hou[1]; const int h=min<int>(O[0],cap); if(h) memcpy(O.data()+2,d->hou+2,(size_t)h*(OW+1)*4); return h; }
pair<int,vector<int>> Part::hit(int i){ const u32*q=&O[2+(size_t)i*(OW+1)]; vector<int> o(H); for(int j=0;j<H;j++) o[j]=(q[1+j/4]>>(j%4*8))&255; return {(int)q[0],o}; }
vector<u32> Part::get(int c){ vector<u32> s(SZ); OK(cudaStreamSynchronize(d->q)); OK(cudaMemcpy(s.data(),d->st+(size_t)c*SZ,(size_t)SZ*4,cudaMemcpyDeviceToHost)); return s; }

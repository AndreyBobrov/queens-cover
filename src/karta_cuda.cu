// The chains of karta_shader.h for NVIDIA cards.
// Stage 1 (default): table-free block-compacted symmetric-bitmatrix kernel (chain_bm1 V3-Plus):
// - Maintains s_bm = both_may & half_mask directly in shared memory (zero global loads in scan!).
// - 4-register mask cache between count/scan and pack (single pass over s_bm on H<=256!), 100% inter-warp load balance.
// - Fast ISETP.EQ.OR collision guard (skips sw1..sl2 arithmetic on ~95% of pairs).
// - SMEM per block: ~14.1 KB on 1401/1341 (4 blocks/SM), ~20.9 KB on 1993 (3 blocks/SM), ~25.5 KB on 2345 (2 blocks/SM), ~50.3 KB at H=512.
// - Supports H up to 512 (boards up to ~4000) with automatic 16-bit own packing for H > 255.
// Stage 2 (and OLDGPU=1 fallback for H<=255): original table-based kernel (chain<STAGE, SOFT>).
// build: nvcc -O3 -std=c++17 -use_fast_math -c src/karta_cuda.cu -o build/karta_cuda.o       without a card: g++ -DEMU -x c++
#ifdef EMU
#include "cuda_na_cpu.h"
struct bm_uint2 { uint32_t x, y; };
#define BM_UINT2 bm_uint2
#define MAKE_UINT2(a, b) bm_uint2{uint32_t(a), uint32_t(b)}
#define LDG(p) (*(p))
#define FFS(x) __builtin_ffs(int(x))
#define POPC(x) __builtin_popcount(x)
#else
#include <cuda_runtime.h>
#define FAST(name) extern __shared__ uint32_t name[]
#define LOG2(x) __log2f(x)
#define BM_UINT2 uint2
#define MAKE_UINT2(a, b) make_uint2(a, b)
#define LDG(p) __ldg(p)
#define FFS(x) __ffs(x)
#define POPC(x) __popc(x)
#endif
#include "karta_cuda.h"
#include <algorithm>
#include <cstring>
#include <cmath>
typedef uint32_t u32;
static const int BM_BUF_CAP    = 2560; // 2560 uint16_t = 5120 B (fits 4 blk/SM on 1401, 3 on 1993, 2 on 2345)

struct Par{
  int stage,H,K,OW,CW,MW,SZ,CS,TW,LN,ATW,ACW,SKIP,PEN1,steps; u32 MAXO; float eta,gclamp;
  int o_tab,o_own,o_uv,o_hl,o_rem,o_ea,o_kt,o_ac,o_at,o_gs,o_may,words;
  // Table-free Stage 1 (chain_bm1) layout (all offsets in 32-bit words)
  int H_PAD,K_PAD,bm_stride;
  int bm_o_cm,bm_o_uvhl,bm_o_rem,bm_o_own,bm_o_a,bm_o_e,bm_o_ac,bm_o_buf,bm_o_red,bm_words;
  int cr_o_mr,cr_o_mc,cr_o_k2,cr_o_t0,cr_o_cap,cr_o_tau,cr_stride;
};
#define FN __device__ __forceinline__

// ==================== ORIGINAL TABLE KERNEL (Stage 2 & OLDGPU=1 fallback, H <= 255) ====================
template<int STAGE,bool SOFT> struct Chain_{
  const Par&P; const u32 W; const u32*pq,*mayg; const int*K2,*T0,*cap; const float*tau; u32*sb,*ou;
  u32*sc,*tab,*own,*uv,*hl,*ea,*kt,*ac,*at,*may; int*rem; float*gs;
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
        const u32 w=c.tab[z]; x^=x<<13;x^=x>>17;x^=x<<5;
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

// ==================== TABLE-FREE STAGE-1 BLOCK-COMPACTED BITMATRIX KERNEL (V3-Plus, H up to 512) ====================
FN u32 bm_range_mask(int lo, int hi, int base) {
  const int a = max(0, lo - base), b = min(32, hi - base);
  if (a >= b) return 0u;
  return ((b - a == 32) ? 0xffffffffu : ((1u << (b - a)) - 1u)) << a;
}
FN u32 bm_half_word(int r, int H, int w) {
  const int half = H >> 1;
  const int len = ((H & 1) == 0 && r >= half) ? (half - 1) : half;
  const int a1 = r + 1, b1 = min(H, r + 1 + len), b2 = max(0, r + 1 + len - H);
  const int base = w << 5;
  return bm_range_mask(a1, b1, base) | bm_range_mask(0, b2, base);
}
FN bool bm_in_half(int r, int j, int H) {
  const int d = (j >= r) ? (j - r) : (j + H - r);
  const int half = H >> 1;
  const int len = ((H & 1) == 0 && r >= half) ? (half - 1) : half;
  return d >= 1 && d <= len;
}

template<int SOFTMODE>
__global__ void chain_bm1(Par P, u32* st, const u32* cr_pool, u32* ou, const u32* mapW) {
  FAST(fast);
  const u32 L = threadIdx.x, LS = blockDim.x;
  const u32 W = mapW[blockIdx.x];
  const u32 H = u32(P.H), K = u32(P.K), MW = u32(P.MW), H_PAD = u32(P.H_PAD);
  u32* sb = st + (size_t)W * P.SZ;
  const u32* cr = cr_pool + (size_t)W * P.cr_stride;
  const u32*      c_pq      = cr;
  const u32*      c_may_row = cr + P.cr_o_mr;
  const u32*      c_may_col = cr + P.cr_o_mc;
  const int16_t*  c_K2      = (const int16_t*)(cr + P.cr_o_k2);
  const int16_t*  c_T0      = (const int16_t*)(cr + P.cr_o_t0);
  const uint16_t* c_cap     = (const uint16_t*)(cr + P.cr_o_cap);
  const float*    c_tau     = (const float*)(cr + P.cr_o_tau);

  u32*      s_bm   = fast + P.bm_o_cm;
  BM_UINT2* s_uvhl = (BM_UINT2*)(fast + P.bm_o_uvhl);
  int*      s_rem  = (int*)(fast + P.bm_o_rem);
  uint16_t* s_own  = (uint16_t*)(fast + P.bm_o_own);
  int16_t*  s_a    = (int16_t*)(fast + P.bm_o_a);
  uint8_t*  s_e    = (uint8_t*)(fast + P.bm_o_e);
  uint16_t* s_ac   = (uint16_t*)(fast + P.bm_o_ac);
  uint16_t* s_buf  = (uint16_t*)(fast + P.bm_o_buf);
#ifndef EMU
  int*      s_red_v = (int*)(fast + P.bm_o_red);
  u32*      s_red_z = fast + P.bm_o_red + 16;
  u32*      s_scan  = fast + P.bm_o_red + 32;
  u32*      s_sc    = fast + P.bm_o_red + 48;
  const u32 wid = L >> 5, lane = L & 31u, nwarps = LS >> 5;
#else
  int*      s_red_v = (int*)(fast + P.bm_o_red);
  u32*      s_red_z = fast + P.bm_o_red + LS;
  u32*      s_scan  = fast + P.bm_o_red + 2u * LS;
  u32*      s_sc    = fast + P.bm_o_red + 3u * LS;
#endif

  const int head = P.OW + P.CW, gg = head + 4;
  const u32 seed0 = sb[head];
  int bad = int(sb[head + 1]);
  u32 nxt = sb[head + 2];
  const float T256 = 256.0f * __uint_as_float(sb[head + 3]) * 0.69314718f;

  for (u32 m = L; m <= K; m += LS) {
    const int k2 = int(LDG(&c_K2[m])), t0 = int(LDG(&c_T0[m]));
    const int e = int((sb[P.OW + (m >> 3)] >> ((m & 7u) * 4u)) & 15u);
    const float g = __uint_as_float(sb[gg + m]);
    s_e[m] = uint8_t(e);
    const int na = int(rintf(256.0f * g)) + t0 + k2 * e;
    s_a[m] = int16_t(max(-32000, min(32000, na)));
    s_ac[m] = 0;
  }

  if (SOFTMODE == 0) {
    for (u32 i = L; i < H; i += LS) {
      const u32 q = (H > 255u) ? ((sb[i >> 1] >> ((i & 1u) * 16u)) & 0xffffu)
                               : ((sb[i >> 2] >> ((i & 3u) * 8u)) & 0xffu);
      s_own[i] = uint16_t(q);
      const u32 u = LDG(&c_pq[i]) & 0xffffu;
      const u32 v = LDG(&c_pq[q]) >> 16;
      const u32 hi = (u + v) >> 1;
      const u32 lo = u32(abs(int(u) - int(v))) >> 1;
      s_uvhl[i] = MAKE_UINT2(u | (v << 16), hi | (lo << 16));
    }
    __syncthreads();
    for (u32 r = L; r < H; r += LS) {
      const u32 qr = u32(s_own[r]);
      for (u32 w = 0u; w < MW; w++) {
        const u32 hw = bm_half_word(int(r), int(H), int(w));
        u32 mc = LDG(&c_may_col[qr * MW + w]) & hw;
        u32 bm = 0u;
        while (mc) {
          const u32 b = u32(FFS(mc) - 1);
          mc &= mc - 1u;
          const u32 j = (w << 5) | b;
          const u32 qj = u32(s_own[j]);
          if ((LDG(&c_may_row[r * MW + (qj >> 5)]) >> (qj & 31u)) & 1u) bm |= (1u << b);
        }
        s_bm[w * H_PAD + r] = bm;
      }
      const u32 hl = s_uvhl[r].y;
      const u32 h = hl & 0xffffu, l = hl >> 16;
      s_rem[r] = int(LDG(&c_K2[h])) + int(LDG(&c_K2[l])) - int(s_a[h]) - int(s_a[l]);
    }
    __syncthreads();
  } else {
    uint16_t* inv_own = (uint16_t*)s_uvhl;
    for (u32 i = L; i < H; i += LS) {
      const u32 q = (H > 255u) ? ((sb[i >> 1] >> ((i & 1u) * 16u)) & 0xffffu)
                               : ((sb[i >> 2] >> ((i & 3u) * 8u)) & 0xffu);
      s_own[i] = uint16_t(q);
      inv_own[q] = uint16_t(i);
    }
    __syncthreads();
    for (u32 r = L; r < H; r += LS) {
      for (u32 w = 0u; w < MW; w++) s_bm[w * H_PAD + r] = 0u;
      for (u32 w = 0u; w < MW; w++) {
        u32 m = LDG(&c_may_row[r * MW + w]);
        while (m) {
          const u32 b = u32(FFS(m) - 1);
          m &= m - 1u;
          const u32 j = u32(inv_own[(w << 5) | b]);
          s_bm[(j >> 5) * H_PAD + r] |= (1u << (j & 31u));
        }
      }
    }
    __syncthreads();
    for (u32 i = L; i < H; i += LS) {
      const u32 q = u32(s_own[i]);
      const u32 u = LDG(&c_pq[i]) & 0xffffu;
      const u32 v = LDG(&c_pq[q]) >> 16;
      const u32 hi = (u + v) >> 1;
      const u32 lo = u32(abs(int(u) - int(v))) >> 1;
      s_uvhl[i] = MAKE_UINT2(u | (v << 16), hi | (lo << 16));
      s_rem[i] = int(LDG(&c_K2[hi])) + int(LDG(&c_K2[lo])) - int(s_a[hi]) - int(s_a[lo]);
    }
    __syncthreads();
  }

  auto pack_own = [&](u32* dst) {
    if (H > 255u) {
      for (int i = 0; i < P.OW; i++) {
        u32 v = u32(s_own[2 * i]);
        if (2 * i + 1 < int(H)) v |= u32(s_own[2 * i + 1]) << 16;
        dst[i] = v;
      }
    } else {
      for (int i = 0; i < P.OW; i++) {
        u32 v = 0u;
        for (int b = 0; b < 4; b++) if (i * 4 + b < int(H)) v |= u32(s_own[i * 4 + b]) << (b * 8);
        dst[i] = v;
      }
    }
  };
  auto report_bm1 = [&]() {
    const u32 n = atomicAdd(&ou[0], 1u) * u32(P.OW + 1);
    if (n < P.MAXO) {
      u32* h = ou + 2 + n;
      h[0] = W;
      pack_own(h + 1);
    }
  };

  u32 x = (seed0 ^ (L * 0x9E3779B9u)) * 0x85EBCA6Bu | 1u;
  u32 done = 0u;
  const u32 stride = u32(P.bm_stride);

  for (int s = 0; s < P.steps; s++) {
    done++;
    int bv = 1 << 29;
    u32 bz = 0xffffffffu;

    auto eval_ij = [&](u32 i, int ui, int vi, u32 l1, u32 l2, int ri, u32 j, int pen) {
      const BM_UINT2 uvh2 = s_uvhl[j];
      const int uj = int(uvh2.x & 0xffffu), vj = int(uvh2.x >> 16);
      const u32 w1 = u32(ui + vj) >> 1;
      const u32 w2 = u32(abs(ui - vj)) >> 1;
      const u32 w3 = u32(uj + vi) >> 1;
      const u32 w4 = u32(abs(uj - vi)) >> 1;
      if (SOFTMODE > 0 && pen > 0) {
        if (max(w1, w3) > K || min(w2, w4) == 0u) return;
      }
      const u32 l3 = uvh2.y & 0xffffu, l4 = uvh2.y >> 16;
      int v = int(s_a[w1]) + int(s_a[w2]) + int(s_a[w3]) + int(s_a[w4]) + ri + s_rem[j] + pen;
      const bool hit = (w1==w4) | (w1==l2) | (w1==l4)
                     | (w2==w3) | (w2==w4) | (w2==l1) | (w2==l2) | (w2==l3) | (w2==l4)
                     | (w3==l2) | (w3==l4)
                     | (w4==l1) | (w4==l2) | (w4==l3) | (w4==l4)
                     | (l1==l4) | (l2==l3) | (l2==l4);
      if (hit) {
        const int sw1 = int(w1==w3) + int(w1==w4) - int(w1==l2) - int(w1==l4);
        const int sw2 = int(w2==w3) + int(w2==w4) - int(w2==l1) - int(w2==l2) - int(w2==l3) - int(w2==l4);
        const int sw3 = -(int(w3==l2) + int(w3==l4));
        const int sw4 = -(int(w4==l1) + int(w4==l2) + int(w4==l3) + int(w4==l4));
        const int sl1 = int(l1==l3) + int(l1==l4);
        const int sl2 = int(l2==l3) + int(l2==l4);
        if (sw1) v += int(LDG(&c_K2[w1])) * sw1;
        if (sw2) v += int(LDG(&c_K2[w2])) * sw2;
        if (sw3) v += int(LDG(&c_K2[w3])) * sw3;
        if (sw4) v += int(LDG(&c_K2[w4])) * sw4;
        if (sl1) v += int(LDG(&c_K2[l1])) * sl1;
        if (sl2) v += int(LDG(&c_K2[l2])) * sl2;
      }
      x ^= x << 13; x ^= x >> 17; x ^= x << 5;
      const float u = (float(x & 0x3fffffu) + 0.5f) * (1.0f / 4194304.0f);
      v += int(T256 * LOG2(-0.69314718f * LOG2(u)));
      const u32 key = i | (j << 16);
      if (v < bv || (v == bv && key < bz)) { bv = v; bz = key; }
    };

    if (SOFTMODE == 0) {
      const u32 bkt = (stride > 1u) ? (u32(s) % stride) : 0u;
      const u32 r_beg = (stride > 1u) ? ((bkt * H) / stride) : 0u;
      const u32 r_end = (stride > 1u) ? (((bkt + 1u) * H) / stride) : H;
      const u32 chunk_rows = (H <= 200u) ? 96u : (H <= 280u) ? 64u : (H <= 360u) ? 48u : 32u;
      for (u32 r0 = r_beg; r0 < r_end; r0 += chunk_rows) {
        const u32 r1 = min(r0 + chunk_rows, r_end);
        const u32 rc = r1 - r0;
        u32 cnt = 0u, m0 = 0u, m1 = 0u, m2 = 0u, m3 = 0u, m4 = 0u;
        {
          u32 dr = L, w = 0u, it = 0u;
          while (dr >= rc) { dr -= rc; w++; }
          while (w < MW) {
            const u32 a0 = s_bm[w * H_PAD + (r0 + dr)];
            if (it == 0u) m0 = a0;
            else if (it == 1u) m1 = a0;
            else if (it == 2u) m2 = a0;
            else if (it == 3u) m3 = a0;
            else if (it == 4u) m4 = a0;
            cnt += u32(POPC(a0));
            it++;
            dr += LS;
            while (dr >= rc) { dr -= rc; w++; }
          }
        }
#ifndef EMU
        u32 winc = cnt;
        #pragma unroll
        for (int off = 1; off < 32; off <<= 1) {
          const u32 up = __shfl_up_sync(0xffffffffu, winc, off);
          if (lane >= u32(off)) winc += up;
        }
        if (lane == 31u) s_scan[wid] = winc;
        __syncthreads();
        u32 wbase = 0u, total = 0u;
        for (u32 q = 0u; q < nwarps; q++) {
          const u32 v = s_scan[q];
          if (q < wid) wbase += v;
          total += v;
        }
        u32 pos = wbase + (winc - cnt);
#else
        s_scan[L] = cnt;
        __syncthreads();
        u32 pos = 0u, total = 0u;
        for (u32 q = 0u; q < LS; q++) {
          const u32 v = s_scan[q];
          if (q < L) pos += v;
          total += v;
        }
#endif
        if (total > 0u) {
          if (total <= u32(BM_BUF_CAP)) {
            if (cnt > 0u) {
              u32 dr = L, w = 0u, it = 0u;
              while (dr >= rc) { dr -= rc; w++; }
              while (w < MW) {
                u32 a0 = (it == 0u) ? m0 : (it == 1u) ? m1 : (it == 2u) ? m2 : (it == 3u) ? m3 : (it == 4u) ? m4 : s_bm[w * H_PAD + (r0 + dr)];
                const u32 base = w << 5;
                while (a0) {
                  const u32 j = base | u32(FFS(a0) - 1);
                  a0 &= a0 - 1u;
                  s_buf[pos++] = uint16_t(dr | (j << 7));
                }
                it++;
                dr += LS;
                while (dr >= rc) { dr -= rc; w++; }
              }
            }
            __syncthreads();
            for (u32 idx = L; idx < total; idx += LS) {
              const u32 pr = u32(s_buf[idx]);
              const u32 i = r0 + (pr & 127u);
              const u32 j = pr >> 7;
              const BM_UINT2 uvh1 = s_uvhl[i];
              eval_ij(i, int(uvh1.x & 0xffffu), int(uvh1.x >> 16), uvh1.y & 0xffffu, uvh1.y >> 16, s_rem[i], j, 0);
            }
          } else {
            u32 dr = L, w = 0u, it = 0u;
            while (dr >= rc) { dr -= rc; w++; }
            while (w < MW) {
              const u32 r = r0 + dr;
              u32 a0 = (it == 0u) ? m0 : (it == 1u) ? m1 : (it == 2u) ? m2 : (it == 3u) ? m3 : (it == 4u) ? m4 : s_bm[w * H_PAD + r];
              if (a0) {
                const BM_UINT2 uvh1 = s_uvhl[r];
                const int ui = int(uvh1.x & 0xffffu), vi = int(uvh1.x >> 16), ri = s_rem[r];
                const u32 l1 = uvh1.y & 0xffffu, l2 = uvh1.y >> 16;
                const u32 base = w << 5;
                while (a0) {
                  const u32 j = base | u32(FFS(a0) - 1);
                  a0 &= a0 - 1u;
                  eval_ij(r, ui, vi, l1, l2, ri, j, 0);
                }
              }
              it++;
              dr += LS;
              while (dr >= rc) { dr -= rc; w++; }
            }
          }
        }
        if (r1 < r_end) __syncthreads();
      }
    } else {
      u32 r = L, w = 0u;
      while (r >= H) { r -= H; w++; }
      while (w < MW) {
        const u32 hw = bm_half_word(int(r), int(H), int(w));
        if (hw) {
          const u32 qi = u32(s_own[r]);
          const u32 cm = s_bm[w * H_PAD + r];
          const u32 mc = LDG(&c_may_col[qi * MW + w]);
          u32 a0 = cm & mc & hw;
          u32 a1 = (cm ^ mc) & hw;
          u32 a2 = (SOFTMODE >= 2) ? ((~(cm | mc)) & hw) : 0u;
          if (a0 | a1 | a2) {
            const BM_UINT2 uvh1 = s_uvhl[r];
            const int ui = int(uvh1.x & 0xffffu), vi = int(uvh1.x >> 16), ri = s_rem[r];
            const u32 l1 = uvh1.y & 0xffffu, l2 = uvh1.y >> 16;
            const u32 base = w << 5;
            while (a0) { const u32 j = base | u32(FFS(a0) - 1); a0 &= a0 - 1u; eval_ij(r, ui, vi, l1, l2, ri, j, 0); }
            while (a1) { const u32 j = base | u32(FFS(a1) - 1); a1 &= a1 - 1u; eval_ij(r, ui, vi, l1, l2, ri, j, P.PEN1); }
            if (SOFTMODE >= 2) {
              while (a2) { const u32 j = base | u32(FFS(a2) - 1); a2 &= a2 - 1u; eval_ij(r, ui, vi, l1, l2, ri, j, 2 * P.PEN1); }
            }
          }
        }
        r += LS;
        while (r >= H) { r -= H; w++; }
      }
    }

#ifndef EMU
    #pragma unroll
    for (int off = 16; off > 0; off >>= 1) {
      const int ov = __shfl_xor_sync(0xffffffffu, bv, off);
      const u32 oz = __shfl_xor_sync(0xffffffffu, bz, off);
      if (ov < bv || (ov == bv && oz < bz)) { bv = ov; bz = oz; }
    }
    if (nwarps > 1u) {
      if (lane == 0u) { s_red_v[wid] = bv; s_red_z[wid] = bz; }
      __syncthreads();
    }
    if (L == 0u) {
      u32 best_z = bz;
      if (nwarps > 1u) {
        int best_v = s_red_v[0]; best_z = s_red_z[0];
        for (u32 q = 1u; q < nwarps; q++) {
          const int ov = s_red_v[q]; const u32 oz = s_red_z[q];
          if (ov < best_v || (ov == best_v && oz < best_z)) { best_v = ov; best_z = oz; }
        }
      }
      s_sc[1] = best_z;
#else
    s_red_v[L] = bv; s_red_z[L] = bz;
    __syncthreads();
    if (L == 0u) {
      int best_v = s_red_v[0]; u32 best_z = s_red_z[0];
      for (u32 q = 1u; q < LS; q++) {
        const int ov = s_red_v[q]; const u32 oz = s_red_z[q];
        if (ov < best_v || (ov == best_v && oz < best_z)) { best_v = ov; best_z = oz; }
      }
      s_sc[1] = best_z;
#endif
      if (best_z != 0xffffffffu) {
        const u32 I = best_z & 0xffffu, J = best_z >> 16;
        const uint16_t qi = s_own[I], qj = s_own[J];
        s_own[I] = qj; s_own[J] = qi;
        const BM_UINT2 uvh1 = s_uvhl[I], uvh2 = s_uvhl[J];
        const int ui = int(uvh1.x & 0xffffu), vi = int(uvh2.x >> 16);
        const int uj = int(uvh2.x & 0xffffu), vj = int(uvh1.x >> 16);
        const u32 w1 = u32(ui + vi) >> 1, w2 = u32(abs(ui - vi)) >> 1;
        const u32 w3 = u32(uj + vj) >> 1, w4 = u32(abs(uj - vj)) >> 1;
        s_uvhl[I] = MAKE_UINT2(u32(ui) | (u32(vi) << 16), w1 | (w2 << 16));
        s_uvhl[J] = MAKE_UINT2(u32(uj) | (u32(vj) << 16), w3 | (w4 << 16));
        const u32 ch[8] = { uvh1.y & 0xffffu, uvh1.y >> 16, uvh2.y & 0xffffu, uvh2.y >> 16, w1, w2, w3, w4 };
        #pragma unroll
        for (int q = 0; q < 8; q++) {
          const u32 m = ch[q];
          const int capm = int(LDG(&c_cap[m]));
          const int e_old = int(s_e[m]);
          const int d = (q < 4) ? -1 : 1;
          const int e_new = e_old + d;
          s_e[m] = uint8_t(e_new);
          s_a[m] = int16_t(int(s_a[m]) + d * int(LDG(&c_K2[m])));
          bad += (capm & 256) ? (abs(e_new - (capm & 255)) - abs(e_old - (capm & 255)))
                              : (max(0, e_new - capm) - max(0, e_old - capm));
        }
        if (nxt > 0u) nxt--;
        else if (bad == 0) { nxt = u32(P.SKIP); report_bm1(); }
      }
    }
    __syncthreads();

    const u32 win = s_sc[1];
    if (win == 0xffffffffu) {
      if (stride == 1u) break;
      continue;
    }
    const u32 I = win & 0xffffu, J = win >> 16;
    const u32 wi = I >> 5, bi = I & 31u, wj = J >> 5, bj = J & 31u;
    const u32 mi = 1u << bi, mj = 1u << bj;

    if (SOFTMODE == 0) {
      const u32 qi_new = u32(s_own[I]), qj_new = u32(s_own[J]);
#ifndef EMU
      for (u32 w = wid; w < MW; w += nwarps) {
        const u32 j = (w << 5) | lane;
        bool bI_in = false, bJ_in = false;
        if (j < H) {
          const u32 qk = u32(s_own[j]);
          const u32 qkw = qk >> 5, qkb = qk & 31u;
          const u32 bI = (j != I) ? (((LDG(&c_may_row[I * MW + qkw]) >> qkb) & (LDG(&c_may_col[qi_new * MW + w]) >> lane)) & 1u) : 0u;
          const u32 bJ = (j != J) ? (((LDG(&c_may_row[J * MW + qkw]) >> qkb) & (LDG(&c_may_col[qj_new * MW + w]) >> lane)) & 1u) : 0u;
          const bool hI = (j != I) && bm_in_half(int(I), int(j), int(H));
          const bool hJ = (j != J) && bm_in_half(int(J), int(j), int(H));
          bI_in = (bI != 0u) && hI;
          bJ_in = (bJ != 0u) && hJ;
          if (j != I && j != J) {
            if (wi == wj) {
              if (!hI || !hJ) {
                u32 v = s_bm[wi * H_PAD + j];
                if (!hI) v = (v & ~mi) | (bI ? mi : 0u);
                if (!hJ) v = (v & ~mj) | (bJ ? mj : 0u);
                s_bm[wi * H_PAD + j] = v;
              }
            } else {
              if (!hI) { u32 v = s_bm[wi * H_PAD + j]; s_bm[wi * H_PAD + j] = (v & ~mi) | (bI ? mi : 0u); }
              if (!hJ) { u32 v = s_bm[wj * H_PAD + j]; s_bm[wj * H_PAD + j] = (v & ~mj) | (bJ ? mj : 0u); }
            }
          }
          const u32 hl = s_uvhl[j].y;
          const u32 h = hl & 0xffffu, l = hl >> 16;
          s_rem[j] = int(LDG(&c_K2[h])) + int(LDG(&c_K2[l])) - int(s_a[h]) - int(s_a[l]);
        }
        const u32 wordI = __ballot_sync(0xffffffffu, bI_in);
        const u32 wordJ = __ballot_sync(0xffffffffu, bJ_in);
        if (lane == 0u) {
          s_bm[w * H_PAD + I] = wordI;
          s_bm[w * H_PAD + J] = wordJ;
        }
      }
#else
      for (u32 j = L; j < H; j += LS) {
        if (j != I && j != J) {
          const u32 qk = u32(s_own[j]), qkw = qk >> 5, qkb = qk & 31u, jw = j >> 5, jb = j & 31u;
          const bool hI = bm_in_half(int(I), int(j), int(H));
          const bool hJ = bm_in_half(int(J), int(j), int(H));
          const u32 bI = ((LDG(&c_may_row[I * MW + qkw]) >> qkb) & (LDG(&c_may_col[qi_new * MW + jw]) >> jb)) & 1u;
          const u32 bJ = ((LDG(&c_may_row[J * MW + qkw]) >> qkb) & (LDG(&c_may_col[qj_new * MW + jw]) >> jb)) & 1u;
          if (wi == wj) {
            if (!hI || !hJ) {
              u32 v = s_bm[wi * H_PAD + j];
              if (!hI) v = (v & ~mi) | (bI ? mi : 0u);
              if (!hJ) v = (v & ~mj) | (bJ ? mj : 0u);
              s_bm[wi * H_PAD + j] = v;
            }
          } else {
            if (!hI) { u32 v = s_bm[wi * H_PAD + j]; s_bm[wi * H_PAD + j] = (v & ~mi) | (bI ? mi : 0u); }
            if (!hJ) { u32 v = s_bm[wj * H_PAD + j]; s_bm[wj * H_PAD + j] = (v & ~mj) | (bJ ? mj : 0u); }
          }
        }
        const u32 hl = s_uvhl[j].y;
        const u32 h = hl & 0xffffu, l = hl >> 16;
        s_rem[j] = int(LDG(&c_K2[h])) + int(LDG(&c_K2[l])) - int(s_a[h]) - int(s_a[l]);
      }
      for (u32 w = L; w < MW; w += LS) {
        u32 wordI = 0u, wordJ = 0u;
        for (u32 b = 0u; b < 32u; b++) {
          const u32 j = (w << 5) | b;
          if (j >= H) break;
          const u32 qk = u32(s_own[j]), qkw = qk >> 5, qkb = qk & 31u;
          if (j != I && bm_in_half(int(I), int(j), int(H))) {
            if (((LDG(&c_may_row[I * MW + qkw]) >> qkb) & (LDG(&c_may_col[qi_new * MW + w]) >> b)) & 1u) wordI |= (1u << b);
          }
          if (j != J && bm_in_half(int(J), int(j), int(H))) {
            if (((LDG(&c_may_row[J * MW + qkw]) >> qkb) & (LDG(&c_may_col[qj_new * MW + w]) >> b)) & 1u) wordJ |= (1u << b);
          }
        }
        s_bm[w * H_PAD + I] = wordI;
        s_bm[w * H_PAD + J] = wordJ;
      }
#endif
    } else {
      for (u32 row = L; row < H; row += LS) {
        if (wi == wj) {
          const u32 v = s_bm[wi * H_PAD + row];
          if (((v >> bi) ^ (v >> bj)) & 1u) s_bm[wi * H_PAD + row] = v ^ (mi | mj);
        } else {
          const u32 va = s_bm[wi * H_PAD + row];
          const u32 vb = s_bm[wj * H_PAD + row];
          if (((va >> bi) ^ (vb >> bj)) & 1u) {
            s_bm[wi * H_PAD + row] = va ^ mi;
            s_bm[wj * H_PAD + row] = vb ^ mj;
          }
        }
        const u32 hl = s_uvhl[row].y;
        const u32 h = hl & 0xffffu, l = hl >> 16;
        s_rem[row] = int(LDG(&c_K2[h])) + int(LDG(&c_K2[l])) - int(s_a[h]) - int(s_a[l]);
      }
    }

    if ((s & 3) == 0) {
      for (u32 m = L; m <= K; m += LS) s_ac[m] += uint16_t(s_e[m]);
    }
    if ((s + 1) % 400 == 0) {
      __syncthreads();
      for (u32 m = L; m <= K; m += LS) {
        const float diff = float(s_ac[m]) - 100.0f * LDG(&c_tau[m]);
        float g = __uint_as_float(sb[gg + m]) + 0.02f * P.eta * diff;
        g = fmaxf(-P.gclamp, fminf(P.gclamp, g));
        sb[gg + m] = __float_as_uint(g);
        s_ac[m] = 0;
        const int na = int(rintf(256.0f * g)) + int(LDG(&c_T0[m])) + int(LDG(&c_K2[m])) * int(s_e[m]);
        s_a[m] = int16_t(max(-32000, min(32000, na)));
      }
      __syncthreads();
      for (u32 row = L; row < H; row += LS) {
        const u32 hl = s_uvhl[row].y;
        const u32 h = hl & 0xffffu, l = hl >> 16;
        s_rem[row] = int(LDG(&c_K2[h])) + int(LDG(&c_K2[l])) - int(s_a[h]) - int(s_a[l]);
      }
    }
    __syncthreads();
  }

  if (L == 0u) {
    pack_own(sb);
    for (int i = 0; i < P.CW; i++) {
      u32 v = 0u;
      for (int b = 0; b < 8; b++) if (i * 8 + b <= int(K)) v |= u32(min(int(s_e[i * 8 + b]), 15)) << (b * 4);
      sb[P.OW + i] = v;
    }
    sb[head] = (x ^ (done * 0x9E3779B9u)) | 1u;
    sb[head + 1] = u32(bad);
    sb[head + 2] = nxt;
    atomicAdd(&ou[1], done);
  }
}

// ---- the processor's side
#ifdef EMU
void emu_invoke(const void*f,void**a){ ((void(*)(Par,u32*,const u32*,u32*,const u32*))f)(*(Par*)a[0],*(u32**)a[1],*(u32**)a[2],*(u32**)a[3],*(u32**)a[4]); }
#endif
#define OK(x) do{ cudaError_t e_=(x); if(e_!=cudaSuccess){ fprintf(stderr,"CUDA: %s at line %d\n",cudaGetErrorString(e_),__LINE__); exit(3); } }while(0)
static int fast_limit=0;
const char* card_open(){ int n=0; if(cudaGetDeviceCount(&n)!=cudaSuccess||n<1) return "no NVIDIA card"; const char*g=getenv("GPU"); const int dev=g?atoi(g):0; if(cudaSetDevice(dev)!=cudaSuccess) return "the card does not answer"; OK(cudaDeviceGetAttribute(&fast_limit,cudaDevAttrMaxSharedMemoryPerBlockOptin,dev)); return nullptr; }
size_t card_memory(){ return fast_limit; }

static int bm1_smem_words(int H, int k, int LS) {
  const int H_PAD = (H + 3) & ~3, K_PAD = (k + 4) & ~3, MW = (H + 31) / 32;
#ifdef EMU
  const int red_words = 3 * LS + 16;
#else
  (void)LS;
  const int red_words = 64;
#endif
  int o = 0;
  auto take = [&](int w, int al = 1) { o = (o + al - 1) & ~(al - 1); const int a = o; o += w; return a; };
  take(MW * H_PAD, 4);
  take(2 * H_PAD, 2);
  take(H_PAD, 1);
  take(H_PAD / 2, 1);
  take(K_PAD / 2, 1);
  take(K_PAD / 4, 1);
  take(K_PAD / 2, 1);
  take(BM_BUF_CAP / 2, 2);
  take(red_words, 2);
  return (o + 3) & ~3;
}

static int bm1_default_ls(int H) {
  const char* ls = getenv("LS1");
#ifdef EMU
  (void)H;
  return ls ? max(32, min(512, atoi(ls))) : 64;
#else
  return ls ? max(32, min(512, (atoi(ls) + 31) & ~31)) : (H > 220 ? 256 : 128);
#endif
}

int card_max_H(int k) {
  const bool old_gpu = getenv("OLDGPU") && atoi(getenv("OLDGPU")) != 0;
  if (old_gpu) {
    int hm = 255;
    while (hm > 0 && hm * hm + 16 * hm + 12 * k + 600 > fast_limit) hm--;
    return hm;
  }
  int hm = 512;
  while (hm > 0 && (long)bm1_smem_words(hm, k, bm1_default_ls(hm)) * 4 > fast_limit) hm--;
  return hm;
}

int card_opt_mult(int H, int k) {
  const bool old_gpu = getenv("OLDGPU") && atoi(getenv("OLDGPU")) != 0;
  if (old_gpu) return 1;
#ifdef EMU
  (void)H; (void)k;
  return 1;
#else
  const int LS = bm1_default_ls(H);
  const int smem = bm1_smem_words(H, k, LS) * 4;
  if (smem <= 0 || smem > fast_limit) return 1;
  OK(cudaFuncSetAttribute(chain_bm1<0>, cudaFuncAttributeMaxDynamicSharedMemorySize, smem));
  int bsm = 1;
  OK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&bsm, chain_bm1<0>, LS, smem));
  return max(1, min(4, bsm));
#endif
}

struct Part::Dev{
  Par P; u32*st=nullptr,*co=nullptr,*ou=nullptr,*mp=nullptr,*hst=nullptr,*hco=nullptr,*hou=nullptr,*hmp=nullptr;
  bool whole=false, use_bm1=false; const void*fn=nullptr; int LS=128; cudaStream_t q=0; size_t osize=0;
};
Part::Part(int h,int k,int n_,int st,int hits):H(h),OW(h>255?(h+1)/2:(h+3)/4),CW(k/8+1),MW((h+31)/32),SZ(OW+CW+4+k+1),CS(h+h*MW+4*(k+1)),n(n_),steps(st),cap(hits),O(2+(size_t)hits*(OW+1),0){}
Part::~Part(){ if(!d)return; cudaFree(d->st);cudaFree(d->co);cudaFree(d->ou);cudaFree(d->mp); cudaFreeHost(d->hst);cudaFreeHost(d->hco);cudaFreeHost(d->hou);cudaFreeHost(d->hmp); cudaStreamDestroy(d->q); delete d; }

bool Part::build(int stage,int k,int skip,float eta,int pen1,float gclamp){
  d=new Dev; Par&P=d->P; P={};
  P.stage=stage;P.H=H;P.K=k;P.OW=OW;P.CW=CW;P.MW=MW;P.SZ=SZ;P.CS=CS;
  P.TW=(H*(H/2)+1)/2;P.LN=2*k+2;P.ATW=((P.LN+1)/2+3)/4;P.ACW=(k+2)/2;
  P.SKIP=skip;P.PEN1=pen1;P.steps=steps;P.MAXO=(u32)((long)cap*(OW+1));P.eta=eta;P.gclamp=gclamp;

  const bool old_gpu = getenv("OLDGPU") && atoi(getenv("OLDGPU")) != 0;
  const bool use_bm1 = (stage == 1 && !old_gpu && H >= 4 && H <= 512);

  if (use_bm1) {
    d->use_bm1 = true;
    d->LS = bm1_default_ls(H);
    const int H_PAD = (H + 3) & ~3, K_PAD = (k + 4) & ~3;
    P.H_PAD = H_PAD; P.K_PAD = K_PAD;
    const char* str_e = getenv("BM_STRIDE");
    P.bm_stride = str_e ? max(1, min(16, atoi(str_e))) : 2;
#ifdef EMU
    const int red_words = 3 * d->LS + 16;
#else
    const int red_words = 64;
#endif
    int o = 0; auto take = [&](int w, int al = 1) { o = (o + al - 1) & ~(al - 1); const int a = o; o += w; return a; };
    P.bm_o_cm   = take(MW * H_PAD, 4);
    P.bm_o_uvhl = take(2 * H_PAD, 2);
    P.bm_o_rem  = take(H_PAD, 1);
    P.bm_o_own  = take(H_PAD / 2, 1);
    P.bm_o_a    = take(K_PAD / 2, 1);
    P.bm_o_e    = take(K_PAD / 4, 1);
    P.bm_o_ac   = take(K_PAD / 2, 1);
    P.bm_o_buf  = take(BM_BUF_CAP / 2, 2);
    P.bm_o_red  = take(red_words, 2);
    P.bm_words  = (o + 3) & ~3;
    P.words     = P.bm_words;
    if ((long)P.bm_words * 4 > fast_limit) {
      fprintf(stderr, "BM1 chain needs %d bytes of shared memory, the card gives %d\n", P.bm_words * 4, fast_limit);
      return false;
    }

    int co_o = 0; auto ctake = [&](int w, int al = 1) { co_o = (co_o + al - 1) & ~(al - 1); const int a = co_o; co_o += w; return a; };
    ctake(H, 4); // c_pq at offset 0
    P.cr_o_mr  = ctake(H * MW, 4);
    P.cr_o_mc  = ctake(H * MW, 4);
    P.cr_o_k2  = ctake(K_PAD / 2, 2);
    P.cr_o_t0  = ctake(K_PAD / 2, 2);
    P.cr_o_cap = ctake(K_PAD / 2, 2);
    P.cr_o_tau = ctake(k + 1, 2);
    P.cr_stride = (co_o + 3) & ~3;

    const char* sm_env = getenv("BM_SOFT");
    const int softmode = (pen1 < 0) ? 0 : (sm_env ? max(0, min(2, atoi(sm_env))) : 0);
    d->fn = (softmode == 0) ? (const void*)chain_bm1<0>
          : (softmode == 1) ? (const void*)chain_bm1<1>
                            : (const void*)chain_bm1<2>;
    OK(cudaFuncSetAttribute(d->fn, cudaFuncAttributeMaxDynamicSharedMemorySize, P.bm_words * 4));
    OK(cudaStreamCreateWithFlags(&d->q, cudaStreamNonBlocking));
    d->osize = O.size() * 4;
    OK(cudaMalloc((void**)&d->st, (size_t)n * SZ * 4));
    OK(cudaMalloc((void**)&d->co, (size_t)n * P.cr_stride * 4));
    OK(cudaMalloc((void**)&d->ou, d->osize));
    OK(cudaMalloc((void**)&d->mp, (size_t)n * 4));
    OK(cudaMallocHost((void**)&d->hst, (size_t)n * SZ * 4));
    OK(cudaMallocHost((void**)&d->hco, (size_t)n * P.cr_stride * 4));
    OK(cudaMallocHost((void**)&d->hou, d->osize));
    OK(cudaMallocHost((void**)&d->hmp, (size_t)n * 4));
    OK(cudaMemsetAsync(d->st, 0, (size_t)n * SZ * 4, d->q));
    OK(cudaMemsetAsync(d->co, 0, (size_t)n * P.cr_stride * 4, d->q));
    return true;
  }

  if (H > 255) { fprintf(stderr, "table kernel supports H <= 255, got %d\n", H); return false; }
  int o=24; auto take=[&](int w){ const int a=o; o+=w; return a; }; P.o_tab=take(P.TW);P.o_own=take(H);P.o_uv=take(H);P.o_hl=take(H);P.o_rem=take(H);P.o_ea=take(k+1);P.o_kt=take(k+1);P.o_ac=take(P.ACW);P.o_at=take(P.ATW);P.o_gs=take(stage==2?k+1:0);P.o_may=take(stage==2?H*MW:0);P.words=o;
  if((long)o*4>fast_limit){ fprintf(stderr,"a chain needs %d bytes of shared memory, the card gives %d\n",o*4,fast_limit); return false; }
  d->fn=stage==1?(pen1>=0?(const void*)chain<1,true>:(const void*)chain<1,false>):(pen1>=0?(const void*)chain<2,true>:(const void*)chain<2,false>);
  const char*ls=getenv(stage==1?"LS1":"LS2"); d->LS=ls?atoi(ls):stage==1?256:128; OK(cudaFuncSetAttribute(d->fn,cudaFuncAttributeMaxDynamicSharedMemorySize,o*4));
  OK(cudaStreamCreateWithFlags(&d->q,cudaStreamNonBlocking)); d->osize=O.size()*4; OK(cudaMalloc((void**)&d->st,(size_t)n*SZ*4)); OK(cudaMalloc((void**)&d->co,(size_t)n*CS*4)); OK(cudaMalloc((void**)&d->ou,d->osize)); OK(cudaMalloc((void**)&d->mp,(size_t)n*4)); OK(cudaMallocHost((void**)&d->hst,(size_t)n*SZ*4)); OK(cudaMallocHost((void**)&d->hco,(size_t)n*CS*4)); OK(cudaMallocHost((void**)&d->hou,d->osize)); OK(cudaMallocHost((void**)&d->hmp,(size_t)n*4)); OK(cudaMemsetAsync(d->st,0,(size_t)n*SZ*4,d->q)); OK(cudaMemsetAsync(d->co,0,(size_t)n*CS*4,d->q)); return true;
}

void Part::put(int c,const vector<u32>&s,const vector<u32>*C){
  u32*h=d->hst+(size_t)c*SZ; memcpy(h,s.data(),(size_t)SZ*4);
  OK(cudaMemcpyAsync(d->st+(size_t)c*SZ,h,(size_t)SZ*4,cudaMemcpyHostToDevice,d->q));
  if(!C) return;
  if(d->use_bm1){
    const Par& P = d->P;
    const int KK = P.K + 1;
    u32* dst = d->hco + (size_t)c * P.cr_stride;
    memset(dst, 0, (size_t)P.cr_stride * 4);
    const u32* src = C->data();
    memcpy(dst, src, (size_t)H * 4);
    u32* mr = dst + P.cr_o_mr;
    u32* mc = dst + P.cr_o_mc;
    for (int i = 0; i < H; i++) {
      const int iw = i >> 5;
      const u32 ibit = 1u << (i & 31);
      for (int w = 0; w < MW; w++) {
        u32 m = src[H + i * MW + w];
        mr[i * MW + w] = m;
        while (m) {
          const int b = __builtin_ctz(m);
          m &= m - 1u;
          const int q = (w << 5) | b;
          if (q < H) mc[q * MW + iw] |= ibit;
        }
      }
    }
    const int* ci = (const int*)(src + H + H * MW);
    int16_t*  dk2  = (int16_t*)(dst + P.cr_o_k2);
    int16_t*  dt0  = (int16_t*)(dst + P.cr_o_t0);
    uint16_t* dcap = (uint16_t*)(dst + P.cr_o_cap);
    float*    dtau = (float*)(dst + P.cr_o_tau);
    for (int m = 0; m <= P.K; m++) {
      dk2[m]  = int16_t(ci[m]);
      dt0[m]  = int16_t(ci[KK + m]);
      dcap[m] = uint16_t(ci[2 * KK + m]);
      memcpy(&dtau[m], &ci[3 * KK + m], 4);
    }
    OK(cudaMemcpyAsync(d->co + (size_t)c * P.cr_stride, dst, (size_t)P.cr_stride * 4, cudaMemcpyHostToDevice, d->q));
    return;
  }
  u32*g=d->hco+(size_t)c*CS; memcpy(g,C->data(),(size_t)CS*4);
  OK(cudaMemcpyAsync(d->co+(size_t)c*CS,g,(size_t)CS*4,cudaMemcpyHostToDevice,d->q));
}   // only between end() and begin()

void Part::begin(int na,const vector<u32>*act){ const int nw=na>=0?na:n; if(nw<=0) return; if(act||!d->whole){ for(int i=0;i<nw;i++)d->hmp[i]=act?(*act)[i]:i; OK(cudaMemcpyAsync(d->mp,d->hmp,(size_t)nw*4,cudaMemcpyHostToDevice,d->q)); d->whole=!act&&nw==n; }
  OK(cudaMemsetAsync(d->ou,0,8,d->q)); void*a[5]={&d->P,&d->st,&d->co,&d->ou,&d->mp}; OK(cudaLaunchKernel(d->fn,dim3(nw),dim3(d->LS),a,(size_t)d->P.words*4,d->q)); OK(cudaMemcpyAsync(d->hou,d->ou,d->osize,cudaMemcpyDeviceToHost,d->q)); }
int Part::end(){ OK(cudaStreamSynchronize(d->q)); O[0]=d->hou[0]; O[1]=d->hou[1]; const int h=min<int>(O[0],cap); if(h) memcpy(O.data()+2,d->hou+2,(size_t)h*(OW+1)*4); return h; }
pair<int,vector<int>> Part::hit(int i){
  const u32*q=&O[2+(size_t)i*(OW+1)]; vector<int> o(H);
  if(H>255) for(int j=0;j<H;j++) o[j]=(q[1+(j>>1)]>>((j&1)*16))&0xffff;
  else      for(int j=0;j<H;j++) o[j]=(q[1+(j>>2)]>>((j&3)*8))&255;
  return {(int)q[0],o};
}
vector<u32> Part::get(int c){ vector<u32> s(SZ); OK(cudaStreamSynchronize(d->q)); OK(cudaMemcpy(s.data(),d->st+(size_t)c*SZ,(size_t)SZ*4,cudaMemcpyDeviceToHost)); return s; }

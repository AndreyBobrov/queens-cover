// Exact search for the main class of a leftover, second version (DFS=2 in dostroyka.cpp): 5-10 times faster than perebor_ostatka.h on boards 1121-1173, and it completes leftovers of 1441, where that one found nothing.
// The method and the first program (perebor_fast.cpp) are by Google Gemini, 27 December 2026; here it is made a part of dostroyka, with larger tables (what finds no place is counted in cut).
//  - every row, column and magnitude keeps its living pairs as the bits of one 64-bit word; what has exactly as many pairs left as it needs takes them all at once, in a cascade;
//  - every second pair the probabilities of the living pairs are balanced again (8 rounds of scaling of rows, columns and magnitudes, starting from those of the parent node);
//  - the next item is the one whose best pair is the surest (plus a little noise, JIT), the branch is "this pair" or "never this pair";
//  - short starts: LIM dead ends each, then anew with other noise.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>
struct Dfs2{
  __attribute__((always_inline)) static float hi(float a,float b){ return a>b?a:b; }      // std::max is left as a call in a file as long as dostroyka.cpp, a third of the speed
  __attribute__((always_inline)) static float lo(float a,float b){ return a<b?a:b; }
  struct O{ uint16_t it[4]; uint8_t bit[4]; uint16_t r,c; float p; };
  int n=0,items=0,hard=0,left=0,low=0,step=2,sweeps=8,deep=0; long nodes=0,dead=0,limit=40,cut=0; float beta=8,jit=.025f; uint32_t s1=1,s2=1;
  enum{NI=1024,NO=8192,NQ=1<<18}; vector<O> ops; vector<array<uint16_t,64>> opts; vector<int8_t> av0; vector<uint64_t> mask0; vector<int> pick;
  const O*op=nullptr; const array<uint16_t,64>*opt=nullptr; uint64_t mask[NI]; int8_t av[NI]; float sum[NI],fac[NI],q[NO],al_q[NO]; uint16_t al_e[NO],killed[NO],taken[NI]; int prop[4*NO+NI],nk=0,nt=0,nq=0; vector<uint16_t> old_e; vector<float> old_q;
  __attribute__((always_inline)) static float unit(uint32_t s,int e){ uint32_t h=(s^(uint32_t(e)*0x9E3779B9u))*0x85EBCA6Bu; h^=h>>13; h*=0xC2B2AE35u; h^=h>>16; return (float(h&0x3fffffu)+.5f)/4194304.f; }
  // items: 0..n-1 rows, n..2n-1 columns, then the magnitudes that the main class must fill exactly, then the others
  template<class Rest_> void init(const Rest_&l,double minp){ n=l.Uh.size(); vector<int> id(l.N+1,-1); av0.assign(2*n,1); auto mag=[&](int m){ if(id[m]<0){id[m]=av0.size();av0.push_back(l.rest[m]);} return id[m]; };
    for(int m=1;m<=l.k;m++)if(l.h[m]&&l.rest[m]>0)mag(m); hard=av0.size(); struct C{ float p; int r,c,a,b; }; vector<C> all;
    for(int r=0;r<n;r++)for(int c=0;c<n;c++){ const int u=l.Uh[r],v=l.Vh[c]; const float p=l.p[u][v]; if(!l.may[u][v]||p<minp)continue; const int a=(u+v)/2,b=abs(u-v)/2; if(a==b||l.rest[a]<1||l.rest[b]<1)continue; all.push_back({p,r,c,mag(a),mag(b)}); }
    items=av0.size(); if(items>NI){ cut=all.size(); all.clear(); items=hard=2*n; } vector<int> cnt(items,0); vector<char> in(all.size(),0); vector<int> o(all.size()); for(size_t i=0;i<o.size();i++)o[i]=i; sort(o.begin(),o.end(),[&](int a,int b){return all[a].p>all[b].p;});   // an item holds 64 pairs: the likeliest stay
    int put_in=0; for(int i:o){ const C&x=all[i]; const int t[4]={x.r,n+x.c,x.a,x.b}; bool ok=put_in<NO; for(int z:t)ok&=cnt[z]<64; if(!ok){cut++;continue;} for(int z:t)cnt[z]++; in[i]=1; put_in++; }
    ops.clear(); opts.assign(items,{}); mask0.assign(items,0); fill(cnt.begin(),cnt.end(),0); for(size_t i=0;i<all.size();i++)if(in[i]){ const C&x=all[i]; O e; const int t[4]={x.r,n+x.c,x.a,x.b}; for(int z=0;z<4;z++){ e.it[z]=t[z]; e.bit[z]=cnt[t[z]]; opts[t[z]][cnt[t[z]]++]=ops.size(); mask0[t[z]]|=1ull<<e.bit[z]; } e.r=x.r;e.c=x.c;e.p=min(.999999f,max(1e-7f,x.p)); ops.push_back(e); }
    op=ops.data(); opt=opts.data(); old_e.resize(NQ); old_q.resize(NQ); pick.assign(n,-1); }
  int prom=0; long deep_=2000;                                                  // a start that came down to prom open pairs gets deep_ dead ends instead of limit
  bool over()const{ return dead>=(low<=prom?deep_:limit); }
  bool alive(int e)const{ return mask[op[e].it[0]]>>op[e].bit[0]&1; }
  bool kill(int e,int&t){ if(!alive(e))return true; const O&o=op[e]; killed[nk++]=e; bool ok=true; for(int z=0;z<4;z++){ const int i=o.it[z]; mask[i]&=~(1ull<<o.bit[z]); if(i<hard&&av[i]>0){ const int c=__builtin_popcountll(mask[i]); if(c<av[i])ok=false; else if(c==av[i])prop[t++]=i; } } return ok; }
  bool put(int e,int&t){ if(!alive(e))return false; const O&o=op[e]; taken[nt++]=e; pick[o.r]=o.c; left--; killed[nk++]=e; for(int z=0;z<4;z++){ mask[o.it[z]]&=~(1ull<<o.bit[z]); av[o.it[z]]--; }
    for(int z=2;z<4;z++){ const int i=o.it[z]; if(i<hard&&av[i]>0){ const int c=__builtin_popcountll(mask[i]); if(c<av[i])return false; if(c==av[i])prop[t++]=i; } }
    for(int z=0;z<4;z++){ const int i=o.it[z]; if(!av[i])for(uint64_t m=mask[i];m;m&=m-1)if(!kill(opt[i][__builtin_ctzll(m)],t))return false; } return true; }
  bool cascade(int t){ for(int h=0;h<t;h++){ const int i=prop[h]; if(av[i]<=0)continue; uint64_t m=mask[i]; const int c=__builtin_popcountll(m); if(c<av[i])return false; if(c>av[i])continue; for(;m;m&=m-1)if(!put(opt[i][__builtin_ctzll(m)],t))return false; } return true; }
  void undo(int k0,int t0){ while(nt>t0){ const O&o=op[taken[--nt]]; pick[o.r]=-1; left++; for(int i:o.it)av[i]++; } while(nk>k0){ const O&o=op[killed[--nk]]; for(int z=0;z<4;z++)mask[o.it[z]]|=1ull<<o.bit[z]; } }
  void undo_q(int t){ const uint16_t*e=old_e.data(); const float*x=old_q.data(); while(nq>t){ nq--; q[e[nq]]=x[nq]; } }
  void balance(){ int m=0; uint16_t*oe=old_e.data()+nq; float*oq=old_q.data()+nq; for(int r=0;r<n;r++){ sum[r]=0; if(av[r]>0)for(uint64_t w=mask[r];w;w&=w-1){ const int e=opt[r][__builtin_ctzll(w)]; oe[m]=e; oq[m]=q[e]; al_e[m]=e; sum[r]+=al_q[m]=hi(q[e],1e-6f); m++; } } nq+=m;
    const O*o=op; const uint16_t*E=al_e; float*Q=al_q,*S=sum,*F=fac; for(int s=0;s<sweeps;s++){
      for(int i=0;i<n;i++)F[i]=S[i]>1e-12f?1/S[i]:1; fill(S+n,S+2*n,0.f); for(int i=0;i<m;i++){ const O&x=o[E[i]]; S[x.it[1]]+=Q[i]*=F[x.it[0]]; }
      for(int i=n;i<2*n;i++)F[i]=S[i]>1e-12f?1/S[i]:1; fill(S+2*n,S+items,0.f); for(int i=0;i<m;i++){ const O&x=o[E[i]]; Q[i]*=F[x.it[1]]; S[x.it[2]]+=Q[i]; S[x.it[3]]+=Q[i]; }
      for(int i=2*n;i<items;i++){ const float a=av[i]; if(a<=0)F[i]=1; else if(i<hard)F[i]=S[i]>1e-12f?lo(10.f,hi(.1f,sqrtf(a/S[i]))):1; else F[i]=S[i]>a?hi(.1f,sqrtf(a/S[i])):1; }
      fill(S,S+n,0.f); for(int i=0;i<m;i++){ const O&x=o[E[i]]; Q[i]=lo(.995f,Q[i]*F[x.it[2]]*F[x.it[3]]); S[x.it[0]]+=Q[i]; } }
    for(int i=0;i<m;i++)q[E[i]]=Q[i]; }
  bool rec(int last){ if(!left){ for(int i=2*n;i<hard;i++)if(av[i])return false; return true; } nodes++; low=min(low,left); if(over())return false; const int q0=nq; if(last-left>=step&&left>=8&&nq+(int)ops.size()<NQ){ balance(); last=left; }
    int bi=-1; float bs=1e30f; for(int i=0;i<hard;i++){ const int a=av[i]; if(a<=0)continue; const int d=__builtin_popcountll(mask[i])-a+1; if(d<=0){ dead++; undo_q(q0); return false; } float s=0,b=0; for(uint64_t m=mask[i];m;m&=m-1){ const float x=q[opt[i][__builtin_ctzll(m)]]; s+=x; b=hi(b,x); } const float sure=lo(1.f,(s>1e-12f?b/s:1.f/(d+a-1))*a),sc=1-sure+.01f*d+(jit>0?jit*unit(s2,i):0); if(sc<bs){bs=sc;bi=i;} }
    bool ok=false; if(bi>=0){ int e=-1; float b=-1e30f; for(uint64_t m=mask[bi];m;m&=m-1){ const int f=opt[bi][__builtin_ctzll(m)]; const float x=lo(.995f,hi(1e-6f,q[f])),s=beta*logf(x/(1-x))-logf(-logf(unit(s1,f))); if(s>b){b=s;e=f;} }
      const int k0=nk,t0=nt; int t=0; if(put(e,t)&&cascade(t))ok=rec(last); else dead++; if(!ok){ undo(k0,t0); if(!over()){ t=0; if(kill(e,t)&&cascade(t))ok=rec(last); else dead++; } if(!ok)undo(k0,t0); } }
    if(!ok)undo_q(q0); return ok; }
  bool run(double b,long lim){ beta=b;limit=lim; nodes=dead=0; nk=nt=nq=0; left=low=n; copy(av0.begin(),av0.end(),av); copy(mask0.begin(),mask0.end(),mask); pick.assign(n,-1); for(size_t e=0;e<ops.size();e++)q[e]=ops[e].p; s1=rg();s2=rg(); int t=0; for(int i=0;i<hard;i++){ const int c=__builtin_popcountll(mask[i]); if(c<av[i])return false; if(c==av[i])prop[t++]=i; } return cascade(t)&&rec(left); }
};

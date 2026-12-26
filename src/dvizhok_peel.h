// Written by Gemini (Google) on 26 December 2026 at the request of the repository owner; checked and measured independently before it was added here.
// Engine based directly on src/dvizhok.h (preserving vectorized row() loop) + half-triangle rebuild()
// + AVX2 padded saturating-add scan in step() + exact targeted depth-1/depth-2 finisher try_finish_rec().
#pragma once
#pragma GCC optimize("O3,fast-math")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <chrono>
#include <random>
#include <algorithm>
#include <immintrin.h>
using namespace std; typedef int16_t sh; 
#ifndef RG_KIND
#define RG_KIND static
#endif
RG_KIND mt19937_64 rg;                     // karta3.cpp makes it one per thread
static const int U=256; static const sh INF=31500;

struct Eng{
  int h,N,W; double T,eta;
  vector<int> P,Q,X,Y,c,A,K2,cap; vector<char> hard; vector<float> tau,g; vector<double> acc;
  vector<sh> hi,lo,R,tmp,S,noise; vector<int> own,at; vector<vector<pair<sh,sh>>> both;
  const vector<vector<char>>*may; int bad=0,ns=0; uint64_t it=0;

  void init(const vector<int>&p,const vector<int>&q,int n,const vector<int>&cp,const vector<char>&hd,const vector<float>&ta,const vector<float>&g0,const vector<float>&kap,double t,double e,const vector<vector<char>>*m){
    P=p;Q=q;h=P.size();N=n;W=(h+15)&~15;T=t;eta=e;may=m;cap=cp;hard=hd;tau=ta;g=g0;
    X.assign(W,0);Y=X;c.assign(N+1,0);A=c;K2=c;acc.assign(N+1,0);
    hi.assign(W,0);lo=hi;R.assign(W,0);tmp=hi;S.assign((size_t)W*h,INF);
    own.resize(h);at.resize(h);both.assign(N+1,{});it=0;ns=0;
    for(int z=0;z<=N;z++)K2[z]=(int)lrint(2*U*(hard[z]?1.0:kap[z]));
    for(int i=0;i<h;i++)for(int j=0;j<h;j++)if((*may)[P[i]][Q[j]]){
      both[(P[i]+Q[j])>>1].push_back({(sh)i,(sh)j});
      both[abs(P[i]-Q[j])>>1].push_back({(sh)i,(sh)j});
    }
    noise.resize((1<<15)+4096+W);uniform_real_distribution<double> un(1e-12,1);
    for(auto&x:noise)x=(sh)lrint(max(-4000.,min(4000.,U*T*log(-log(un(rg))))));
    restart();
  }
  void restart(){
    for(int i=0;i<h;i++)own[i]=i;
    shuffle(own.begin(),own.end(),rg);
    for(int t=0;t<60*h;t++){int i=rg()%h,j=rg()%h;auto ok=[&](int a,int b){return (int)(*may)[P[a]][Q[own[b]]];};if(ok(i,j)+ok(j,i)>=ok(i,i)+ok(j,j))swap(own[i],own[j]);}
    fill(c.begin(),c.end(),0);for(int i=0;i<h;i++){put(i,own[i]);c[hi[i]]++;c[lo[i]]++;}
    bad=0;for(int m=0;m<=N;m++)bad+=viol(m);rebuild();
  }
  int viol(int m)const{return hard[m]?abs(c[m]-cap[m]):max(0,c[m]-cap[m]);}
  void put(int i,int q){own[i]=q;at[q]=i;int x=P[i],y=Q[q];X[i]=x;Y[i]=y;hi[i]=(x+y)>>1;lo[i]=abs(x-y)>>1;}
  int aof(int m)const{return (int)lrintf(K2[m]*(c[m]-tau[m]+.5f)+U*g[m]);}
  void setR(){const int*a=A.data(),*k=K2.data();for(int i=0;i<h;i++)R[i]=(sh)(k[hi[i]]+k[lo[i]]-a[hi[i]]-a[lo[i]]);}
  void row(int i, bool upper_only = false){
    const int xi=X[i],yi=Y[i],hs=hi[i],ls=lo[i];
    const int*a=A.data(),*k=K2.data(),*Pi=Y.data(),*Qi=X.data();
    const sh*Hp=hi.data(),*Lp=lo.data();sh*o=tmp.data();const int kh=k[hs],kl=k[ls];
    int j_start = upper_only ? i + 1 : 0;
    #pragma GCC ivdep
    for(int j=j_start;j<h;j++){
      int w1=(xi+Pi[j])>>1,w2=abs(xi-Pi[j])>>1,w3=(yi+Qi[j])>>1,w4=abs(yi-Qi[j])>>1,H=Hp[j],l=Lp[j];
      int v=a[w1]+a[w2]+a[w3]+a[w4]+k[w1]*((w1==w3)+(w1==w4)-(w1==hs)-(w1==ls)-(w1==H)-(w1==l))+k[w2]*((w2==w3)+(w2==w4)-(w2==hs)-(w2==ls)-(w2==H)-(w2==l))-k[w3]*((w3==hs)+(w3==ls)+(w3==H)+(w3==l))-k[w4]*((w4==hs)+(w4==ls)+(w4==H)+(w4==l))+kh*((hs==H)+(hs==l))+kl*((ls==H)+(ls==l));
      o[j]=(sh)max(-19000,min(19000,v));
    }
    const char*mi=(*may)[xi].data();
    for(int j=j_start;j<h;j++)o[j]+=1500*(!mi[Pi[j]]+!(*may)[Qi[j]][yi]);
    sh* Si = &S[(size_t)i*W];
    for(int j=i+1;j<h;j++)Si[j]=o[j];
    if(!upper_only) for(int j=0;j<i;j++)S[(size_t)j*W+i]=o[j];
  }
  void rebuild(){
    for(int m=0;m<=N;m++)A[m]=aof(m);
    setR();
    for(int i=0;i<h;i++){
      sh* Si = &S[(size_t)i*W];
      for(int j=0;j<=i;j++) Si[j] = INF;
      row(i, true);
      for(int j=h;j<W;j++) Si[j] = INF;
    }
  }
  void step(){
    const sh*nz=&noise[(rg()>>20)&((1<<15)-1)],*Rp=R.data();
    int bv=1<<30,bi=0;
#ifdef __AVX2__
    const __m256i vinf = _mm256_set1_epi16(32767);
    for(int i=0;i+1<h;i++){
      const sh*s=&S[(size_t)i*W],*n=nz+((i*61)&4095);
      __m256i vm = vinf;
      for(int j=(i+1)&~15;j<W;j+=16){
        __m256i vv = _mm256_adds_epi16(_mm256_adds_epi16(_mm256_loadu_si256((const __m256i*)(s+j)), _mm256_loadu_si256((const __m256i*)(Rp+j))), _mm256_loadu_si256((const __m256i*)(n+j)));
        vm = _mm256_min_epi16(vm, vv);
      }
      __m128i m128 = _mm_min_epi16(_mm256_castsi256_si128(vm), _mm256_extracti128_si256(vm, 1));
      m128 = _mm_min_epi16(m128, _mm_shuffle_epi32(m128, _MM_SHUFFLE(1,0,3,2)));
      m128 = _mm_min_epi16(m128, _mm_shuffle_epi32(m128, _MM_SHUFFLE(2,3,0,1)));
      m128 = _mm_min_epi16(m128, _mm_shufflelo_epi16(m128, _MM_SHUFFLE(2,3,0,1)));
      int q = (int)(sh)_mm_extract_epi16(m128, 0) + R[i];
      if(q < bv){ bv = q; bi = i; }
    }
#else
    for(int i=0;i+1<h;i++){const sh*s=&S[(size_t)i*W],*n=nz+((i*61)&4095);sh m=32000;for(int j=i+1;j<h;j++){sh v=(sh)(s[j]+Rp[j]+n[j]);m=v<m?v:m;}int q=m+R[i];if(q<bv){bv=q;bi=i;}}
#endif
    int bj=bi+1,m=1<<30;{const sh*s=&S[(size_t)bi*W],*n=nz+((bi*61)&4095);for(int j=bi+1;j<h;j++){int v=(int)s[j]+Rp[j]+n[j];if(v<m){m=v;bj=j;}}}
    const int i=bi,j=bj,x=X[i],u=Y[j],y=X[j],v=Y[i],qi=own[i],qj=own[j];
    const int ch[8]={hi[i],lo[i],hi[j],lo[j],(x+u)>>1,abs(x-u)>>1,(y+v)>>1,abs(y-v)>>1};
    for(int q=0;q<8;q++){int M=ch[q];bad-=viol(M);c[M]+=q<4?-1:1;bad+=viol(M);}
    put(i,qj);put(j,qi);
    for(int q=0;q<8;q++){const int M=ch[q],na=aof(M),dl=na-A[M];if(!dl)continue;A[M]=na;for(auto&p:both[M]){int ci=p.first,di=at[p.second];if(ci==di)continue;S[(size_t)min(ci,di)*W+max(ci,di)]+=(sh)dl;}}
    row(i);row(j);setR();
    if((++it&3)==0){for(int M=0;M<=N;M++)acc[M]+=c[M]-tau[M];if(++ns==100){for(int M=0;M<=N;M++){g[M]=min(12.f,max(-12.f,g[M]+(float)(2*eta*acc[M]/ns)));acc[M]=0;}ns=0;rebuild();}}
  }

  bool try_finish_rec(int depth) {
    if (bad == 0) return true;
    if (depth <= 0 || bad > 4) return false;
    int M0 = -1, mode = 0;
    for (int m = 1; m <= N; m++) { if (hard[m] && c[m] < cap[m]) { M0 = m; mode = 1; break; } }
    if (M0 < 0) { for (int m = 1; m <= N; m++) { if (c[m] > cap[m]) { M0 = m; mode = 2; break; } } }
    if (M0 < 0) return false;
    auto test_swap = [&](int i, int j) -> bool {
      if (i == j) return false;
      int qi = own[i], qj = own[j];
      int x = X[i], u = Y[j], y = X[j], v = Y[i];
      int nw1 = (x + u) >> 1, nw2 = abs(x - u) >> 1, nw3 = (y + v) >> 1, nw4 = abs(y - v) >> 1;
      if (nw1 > N || nw3 > N || nw2 == 0 || nw4 == 0 || nw1 == nw2 || nw3 == nw4) return false;
      const int ch[8] = {hi[i], lo[i], hi[j], lo[j], nw1, nw2, nw3, nw4};
      int old_bad = bad;
      for (int q = 0; q < 8; q++) { int M = ch[q]; bad -= viol(M); c[M] += q < 4 ? -1 : 1; bad += viol(M); }
      if (bad == 0) { put(i, qj); put(j, qi); return true; }
      if (depth > 1 && bad <= 3) {
        put(i, qj); put(j, qi);
        if (try_finish_rec(depth - 1)) return true;
        put(i, qi); put(j, qj);
      }
      for (int q = 0; q < 8; q++) c[ch[q]] -= q < 4 ? -1 : 1;
      bad = old_bad;
      return false;
    };
    if (mode == 1) {
      for (const auto& p : both[M0]) if (test_swap(p.first, at[p.second])) return true;
    } else {
      for (int i = 0; i < h; i++) {
        if (hi[i] != M0 && lo[i] != M0) continue;
        for (int j = 0; j < h; j++) if (test_swap(i, j)) return true;
      }
    }
    return false;
  }
};

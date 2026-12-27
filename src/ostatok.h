// A fast test whether a leftover can still be completed: the maximum-entropy model of ocenka.cpp / run_ocenka (every pair independently with probability p,
// all labels and magnitudes right on average), solved by Newton's method. Faster than run_ocenka for three reasons: the difference labels are eliminated
// first (a third fewer unknowns in the dense part), a few cheap scaling sweeps from the known multipliers give the start, and a hopeless
// leftover is dropped as soon as the bound shows it: the dual value f only falls, and at the optimum it equals the entropy.
#pragma once
#include <vector>
#include <cmath>
#include <cstring>
#include <algorithm>
#ifdef __AVX2__
#include <immintrin.h>
#endif
#ifndef OSTATOK_MU
#define OSTATOK_MU 1e-6                                                           // softening; a start whose span grows when this shrinks is impossible
#endif
struct Ostatok{
  double lnN=-1e9,res=1e9,spread=0; int iters=0; bool early=false,early_sp=false;                       // results
  std::vector<double> tu,tv; bool zero=false;                                           // how often each label is used on average (empty: once); zero: labels and magnitude 0 take part
  std::vector<double> lu,lv,lm;                                                         // multipliers by label / magnitude (also the start of the next solve)
  std::vector<int> eu,ev,es,ed; std::vector<double> p;                                   // pairs (indices into U, V; magnitudes) and probabilities
private:
  template<class F> struct WsT{
    std::vector<F> C,S,pan,nz_a;
    std::vector<const F*> nz_p;
    std::vector<size_t> roff;
  };
  template<class F> static void schur_and_chol(int nu,int nv,int n,int npad,size_t stot,double mu,
      const int*eU,const int*eV,const int*eS,const int*eD,int E,
      const double*pv,const double*wv,std::vector<double>&gu,std::vector<double>&gb,
      std::vector<double>&g0,std::vector<double>&D,double&ld,WsT<F>&ws){
    F*C=ws.C.data(),*S=ws.S.data(),*pan=ws.pan.data(); const size_t*roff=ws.roff.data();
    std::memset(C,0,(size_t)nu*npad*sizeof(F));
    std::memset(S,0,stot*sizeof(F));
    for(int e=0;e<E;e++){
      const int i=eU[e],j=eV[e],s=nv+eS[e],d=nv+eD[e];
      const double y=wv[e]; const F yf=(F)y;
      F*c=&C[(size_t)i*npad]; c[j]+=yf; c[s]+=yf; c[d]+=yf;
      S[roff[j]+j]+=yf; S[roff[s]+s]+=yf; S[roff[d]+d]+=yf;
      S[roff[s]+j]+=yf; S[roff[d]+j]+=yf; S[roff[std::max(s,d)]+std::min(s,d)]+=s==d?(F)(2*y):yf;
    }
    g0=gb; ld=0;
    for(int i=0;i<nu;i++){
      ld+=log(D[i]); const F h=(F)(1.0/sqrt(D[i])); gu[i]*=(double)h;
      F*c=&C[(size_t)i*npad];
#ifdef __AVX2__
      if constexpr (sizeof(F)==4){
        const __m256 hv=_mm256_set1_ps(h);
        for(int q=0;q<npad;q+=8) _mm256_storeu_ps(c+q,_mm256_mul_ps(_mm256_loadu_ps(c+q),hv));
      } else {
        const __m256d hv=_mm256_set1_pd(h);
        for(int q=0;q<npad;q+=4) _mm256_storeu_pd(c+q,_mm256_mul_pd(_mm256_loadu_pd(c+q),hv));
      }
#else
      for(int q=0;q<n;q++) c[q]*=h;
#endif
    }
    F*nza=ws.nz_a.data(); const F**nzp=ws.nz_p.data();
    for(int r=0;r<n;r++){
      F*__restrict sr=&S[roff[r]]; sr[r]+=(F)mu;
      int nzi=0; double y=0;
      for(int i=0;i<nu;i++){
        const F v=C[(size_t)i*npad+r];
        if(v!=(F)0){ nza[nzi]=v; nzp[nzi]=&C[(size_t)i*npad]; y+=(double)v*gu[i]; nzi++; }
      }
      gb[r]-=y;
      int k0=0;
#ifdef __AVX2__
      if constexpr (sizeof(F)==4){
        const int rlen=(r+8)&~7;
        for(;k0+7<nzi;k0+=8){
          const __m256 a0=_mm256_set1_ps(nza[k0]),a1=_mm256_set1_ps(nza[k0+1]),a2=_mm256_set1_ps(nza[k0+2]),a3=_mm256_set1_ps(nza[k0+3]);
          const __m256 a4=_mm256_set1_ps(nza[k0+4]),a5=_mm256_set1_ps(nza[k0+5]),a6=_mm256_set1_ps(nza[k0+6]),a7=_mm256_set1_ps(nza[k0+7]);
          const float *p0=nzp[k0],*p1=nzp[k0+1],*p2=nzp[k0+2],*p3=nzp[k0+3],*p4=nzp[k0+4],*p5=nzp[k0+5],*p6=nzp[k0+6],*p7=nzp[k0+7];
          for(int q=0;q<rlen;q+=8){
            __m256 s=_mm256_loadu_ps(sr+q);
            s=_mm256_fnmadd_ps(a0,_mm256_loadu_ps(p0+q),s); s=_mm256_fnmadd_ps(a1,_mm256_loadu_ps(p1+q),s);
            s=_mm256_fnmadd_ps(a2,_mm256_loadu_ps(p2+q),s); s=_mm256_fnmadd_ps(a3,_mm256_loadu_ps(p3+q),s);
            s=_mm256_fnmadd_ps(a4,_mm256_loadu_ps(p4+q),s); s=_mm256_fnmadd_ps(a5,_mm256_loadu_ps(p5+q),s);
            s=_mm256_fnmadd_ps(a6,_mm256_loadu_ps(p6+q),s); s=_mm256_fnmadd_ps(a7,_mm256_loadu_ps(p7+q),s);
            _mm256_storeu_ps(sr+q,s);
          }
        }
        for(;k0<nzi;k0++){
          const __m256 a0=_mm256_set1_ps(nza[k0]); const float*p0=nzp[k0];
          for(int q=0;q<rlen;q+=8) _mm256_storeu_ps(sr+q,_mm256_fnmadd_ps(a0,_mm256_loadu_ps(p0+q),_mm256_loadu_ps(sr+q)));
        }
      } else {
        const int rlen=(r+4)&~3;
        for(;k0+7<nzi;k0+=8){
          const __m256d a0=_mm256_set1_pd(nza[k0]),a1=_mm256_set1_pd(nza[k0+1]),a2=_mm256_set1_pd(nza[k0+2]),a3=_mm256_set1_pd(nza[k0+3]);
          const __m256d a4=_mm256_set1_pd(nza[k0+4]),a5=_mm256_set1_pd(nza[k0+5]),a6=_mm256_set1_pd(nza[k0+6]),a7=_mm256_set1_pd(nza[k0+7]);
          const double *p0=nzp[k0],*p1=nzp[k0+1],*p2=nzp[k0+2],*p3=nzp[k0+3],*p4=nzp[k0+4],*p5=nzp[k0+5],*p6=nzp[k0+6],*p7=nzp[k0+7];
          for(int q=0;q<rlen;q+=4){
            __m256d s=_mm256_loadu_pd(sr+q);
            s=_mm256_fnmadd_pd(a0,_mm256_loadu_pd(p0+q),s); s=_mm256_fnmadd_pd(a1,_mm256_loadu_pd(p1+q),s);
            s=_mm256_fnmadd_pd(a2,_mm256_loadu_pd(p2+q),s); s=_mm256_fnmadd_pd(a3,_mm256_loadu_pd(p3+q),s);
            s=_mm256_fnmadd_pd(a4,_mm256_loadu_pd(p4+q),s); s=_mm256_fnmadd_pd(a5,_mm256_loadu_pd(p5+q),s);
            s=_mm256_fnmadd_pd(a6,_mm256_loadu_pd(p6+q),s); s=_mm256_fnmadd_pd(a7,_mm256_loadu_pd(p7+q),s);
            _mm256_storeu_pd(sr+q,s);
          }
        }
        for(;k0<nzi;k0++){
          const __m256d a0=_mm256_set1_pd(nza[k0]); const double*p0=nzp[k0];
          for(int q=0;q<rlen;q+=4) _mm256_storeu_pd(sr+q,_mm256_fnmadd_pd(a0,_mm256_loadu_pd(p0+q),_mm256_loadu_pd(sr+q)));
        }
      }
#else
      for(;k0+3<nzi;k0+=4){
        const F a0=nza[k0],a1=nza[k0+1],a2=nza[k0+2],a3=nza[k0+3];
        const F *p0=nzp[k0],*p1=nzp[k0+1],*p2=nzp[k0+2],*p3=nzp[k0+3];
        for(int q=0;q<=r;q++) sr[q]-=a0*p0[q]+a1*p1[q]+a2*p2[q]+a3*p3[q];
      }
      for(;k0<nzi;k0++){ const F a0=nza[k0]; const F*p0=nzp[k0]; for(int q=0;q<=r;q++) sr[q]-=a0*p0[q]; }
#endif
    }
    // 8-column x 4-row AVX2 blocked Cholesky; diagonal stores 1/sqrt(y)
    for(int j=0;j<n;j+=8){
      const int ww=std::min(8,n-j);
      for(int r=j;r<n;r++){
        F*A=&S[roff[r]];
        for(int q=j;q<std::min(r,j+ww);q++){
          double y=A[q]; const F*B=&S[roff[q]];
          for(int t=j;t<q;t++) y-=(double)A[t]*B[t];
          A[q]=(F)(y*B[q]);
        }
        if(r<j+ww){
          double y=A[r];
          for(int t=j;t<r;t++) y-=(double)A[t]*A[t];
          y=std::max(y,1e-12); ld+=log(y); A[r]=(F)(1.0/sqrt(y));
        }
        for(int t=0;t<ww;t++) pan[(size_t)t*npad+r]=r>=j+t?A[j+t]:(F)0;
      }
      if(ww<8) break;
      const int q0=j+8;
      const F *c0=pan,*c1=c0+npad,*c2=c1+npad,*c3=c2+npad,*c4=c3+npad,*c5=c4+npad,*c6=c5+npad,*c7=c6+npad;
      int r=q0;
#ifdef __AVX2__
      for(;r+3<n;r+=4){
        F*__restrict A0=&S[roff[r]],*__restrict A1=&S[roff[r+1]],*__restrict A2=&S[roff[r+2]],*__restrict A3=&S[roff[r+3]];
        const F b00=c0[r],b10=c0[r+1],b20=c0[r+2],b30=c0[r+3], b01=c1[r],b11=c1[r+1],b21=c1[r+2],b31=c1[r+3];
        const F b02=c2[r],b12=c2[r+1],b22=c2[r+2],b32=c2[r+3], b03=c3[r],b13=c3[r+1],b23=c3[r+2],b33=c3[r+3];
        const F b04=c4[r],b14=c4[r+1],b24=c4[r+2],b34=c4[r+3], b05=c5[r],b15=c5[r+1],b25=c5[r+2],b35=c5[r+3];
        const F b06=c6[r],b16=c6[r+1],b26=c6[r+2],b36=c6[r+3], b07=c7[r],b17=c7[r+1],b27=c7[r+2],b37=c7[r+3];
        int q=q0;
        if constexpr (sizeof(F)==4){
          for(;q+7<=r;q+=8){
            __m256 s0=_mm256_loadu_ps(A0+q),s1=_mm256_loadu_ps(A1+q),s2=_mm256_loadu_ps(A2+q),s3=_mm256_loadu_ps(A3+q);
            #define OST_U4(c,k) { __m256 vc=_mm256_loadu_ps(c+q); s0=_mm256_fnmadd_ps(_mm256_set1_ps(b0##k),vc,s0); s1=_mm256_fnmadd_ps(_mm256_set1_ps(b1##k),vc,s1); s2=_mm256_fnmadd_ps(_mm256_set1_ps(b2##k),vc,s2); s3=_mm256_fnmadd_ps(_mm256_set1_ps(b3##k),vc,s3); }
            OST_U4(c0,0); OST_U4(c1,1); OST_U4(c2,2); OST_U4(c3,3); OST_U4(c4,4); OST_U4(c5,5); OST_U4(c6,6); OST_U4(c7,7);
            #undef OST_U4
            _mm256_storeu_ps(A0+q,s0); _mm256_storeu_ps(A1+q,s1); _mm256_storeu_ps(A2+q,s2); _mm256_storeu_ps(A3+q,s3);
          }
        } else {
          for(;q+3<=r;q+=4){
            __m256d s0=_mm256_loadu_pd(A0+q),s1=_mm256_loadu_pd(A1+q),s2=_mm256_loadu_pd(A2+q),s3=_mm256_loadu_pd(A3+q);
            #define OST_U8(c,k) { __m256d vc=_mm256_loadu_pd(c+q); s0=_mm256_fnmadd_pd(_mm256_set1_pd(b0##k),vc,s0); s1=_mm256_fnmadd_pd(_mm256_set1_pd(b1##k),vc,s1); s2=_mm256_fnmadd_pd(_mm256_set1_pd(b2##k),vc,s2); s3=_mm256_fnmadd_pd(_mm256_set1_pd(b3##k),vc,s3); }
            OST_U8(c0,0); OST_U8(c1,1); OST_U8(c2,2); OST_U8(c3,3); OST_U8(c4,4); OST_U8(c5,5); OST_U8(c6,6); OST_U8(c7,7);
            #undef OST_U8
            _mm256_storeu_pd(A0+q,s0); _mm256_storeu_pd(A1+q,s1); _mm256_storeu_pd(A2+q,s2); _mm256_storeu_pd(A3+q,s3);
          }
        }
        for(int rr=r;rr<r+4;rr++){
          F*__restrict Ar=&S[roff[rr]];
          const F a0=c0[rr],a1=c1[rr],a2=c2[rr],a3=c3[rr],a4=c4[rr],a5=c5[rr],a6=c6[rr],a7=c7[rr];
          for(int qq=q;qq<=rr;qq++) Ar[qq]-=a0*c0[qq]+a1*c1[qq]+a2*c2[qq]+a3*c3[qq]+a4*c4[qq]+a5*c5[qq]+a6*c6[qq]+a7*c7[qq];
        }
      }
#endif
      for(;r<n;r++){
        F*__restrict Ar=&S[roff[r]];
        const F a0=c0[r],a1=c1[r],a2=c2[r],a3=c3[r],a4=c4[r],a5=c5[r],a6=c6[r],a7=c7[r];
        for(int q=q0;q<=r;q++) Ar[q]-=a0*c0[q]+a1*c1[q]+a2*c2[q]+a3*c3[q]+a4*c4[q]+a5*c5[q]+a6*c6[q]+a7*c7[q];
      }
    }
    (void)pv;
  }
  template<class F> static double backsolve(int nu,int n,int npad,const WsT<F>&ws,
      const std::vector<double>&gb,const std::vector<double>&g0,const std::vector<double>&gu,
      const std::vector<double>&D,std::vector<double>&x,std::vector<double>&xu){
    const F*S=ws.S.data(),*C=ws.C.data(); const size_t*roff=ws.roff.data();
    for(int r=0;r<n;r++){ double y=gb[r]; const F*A=&S[roff[r]]; for(int q=0;q<r;q++) y-=(double)A[q]*x[q]; x[r]=y*A[r]; }
    for(int r=n-1;r>=0;r--){ const F*A=&S[roff[r]]; x[r]*=A[r]; const double y=x[r]; for(int q=0;q<r;q++) x[q]-=y*A[q]; }
    double sl=0; for(int r=0;r<n;r++) sl+=g0[r]*x[r];
    for(int i=0;i<nu;i++){ double y=gu[i]; const F*c=&C[(size_t)i*npad]; for(int q=0;q<n;q++) y-=(double)c[q]*x[q]; const double h=sqrt(D[i]); xu[i]=y/h; sl+=gu[i]*h*xu[i]; }
    return sl;
  }
public:
  // allowed(i,j): may U[i] and V[j] be a pair; need: smallest useful lnN
  template<class Fn> bool solve(int k,const std::vector<int>&U,const std::vector<int>&V,const std::vector<int>&cap,const Ostatok*from,Fn allowed,double tol,int maxit,double need,int sweeps=6,double sp_cut=1e9,int sp_it=2){
    using std::vector; const int nu=U.size(),nv=V.size(); vector<int> mi(k+1,-1),ml; for(int m=zero?0:1;m<=k;m++)if(cap[m]>0){mi[m]=ml.size();ml.push_back(m);} const int nm=ml.size(),n=nv+nm,R=nu+n; const double mu=OSTATOK_MU;
    int L=k;for(int x:U)L=std::max(L,x);for(int x:V)L=std::max(L,x); eu.clear();ev.clear();es.clear();ed.clear(); vector<int> du(nu,0),dv(nv,0),dm(nm,0);
    for(int i=0;i<nu;i++)for(int j=0;j<nv;j++){int u=U[i],v=V[j];if((u^v)&1)continue;int s=(u+v)>>1,d=std::abs(u-v)>>1;if(s>k||(!zero&&(d<1||s==d))||s==0||mi[s]<0||mi[d]<0||!allowed(i,j))continue;eu.push_back(i);ev.push_back(j);es.push_back(mi[s]);ed.push_back(mi[d]);du[i]++;dv[j]++;dm[mi[s]]++;dm[mi[d]]++;}
    res=99;lnN=-1e9;early=false;early_sp=false;iters=0; for(int x:du)if(!x)return false;for(int x:dv)if(!x)return false;for(int q=0;q<nm;q++)if(dm[q]<cap[ml[q]])return false;
    if(tv.empty())tv.assign(nv,1.);if(tu.empty())tu.assign(nu,1.);
    const int E=eu.size(); const int npad=(n+7)&~7;
    static thread_local vector<double> a,b,z,w,gu,gb,g0,D,x,xu,na,nb;
    static thread_local WsT<float> wsf;
    static thread_local WsT<double> wsd;
    a.assign(nu,-3.); b.assign(n,0.); z.resize(E); w.resize(E);
    gu.resize(nu); gb.resize(n); g0.resize(n); D.resize(nu);
    x.resize(npad); xu.resize(nu); na.resize(nu); nb.resize(n);
    auto prep_ws=[&](auto&ws){
      ws.nz_a.resize(nu); ws.nz_p.resize(nu); ws.roff.resize(n+1);
      size_t stot=0; for(int r=0;r<n;r++){ ws.roff[r]=stot; stot+=((size_t)(r+1+7)&~7ULL); } ws.roff[n]=stot;
      if(ws.C.size()<(size_t)nu*npad) ws.C.resize((size_t)nu*npad);
      if(ws.S.size()<stot) ws.S.resize(stot);
      if(ws.pan.size()<(size_t)8*npad) ws.pan.resize((size_t)8*npad);
      return stot;
    };
    p.assign(E,0);
    if(from){for(int i=0;i<nu;i++)a[i]=from->lu[U[i]];for(int j=0;j<nv;j++)b[j]=from->lv[V[j]];for(int q=0;q<nm;q++)b[nv+q]=from->lm[ml[q]];}
    const int*eU=eu.data(),*eV=ev.data(),*eS=es.data(),*eD=ed.data();
    auto fill_z=[&](const vector<double>&A,const vector<double>&B){const double*pa=A.data(),*pb=B.data(),*pm=pb+nv;double*o=z.data();for(int e=0;e<E;e++)o[e]=pa[eU[e]]+pb[eV[e]]+pm[eS[e]]+pm[eD[e]];};
    auto dual=[&](const vector<double>&A,const vector<double>&B){fill_z(A,B);double f=0;const double*o=z.data();for(int e=0;e<E;e++)f+=o[e]>35?o[e]:log(1+exp(o[e]));      /* cutting o at 600 instead made the value fall without end: a long step then looked good and a possible start came out impossible (board 1277) */ for(int i=0;i<nu;i++)f-=A[i]*tu[i]-.5*mu*A[i]*A[i];for(int j=0;j<nv;j++)f-=B[j]*tv[j]-.5*mu*B[j]*B[j];for(int q=0;q<nm;q++)f-=B[nv+q]*cap[ml[q]]-.5*mu*B[nv+q]*B[nv+q];return f;};
    // cheap start: iterative scaling with p = q/(1+q)
    if(sweeps>0){ vector<double> q(E),su(nu),sb(n);fill_z(a,b);for(int e=0;e<E;e++)q[e]=exp(std::min(z[e],30.)); auto lim=[](double r){return std::min(20.,std::max(.05,r));};
      for(int t=0;t<sweeps;t++){ std::fill(su.begin(),su.end(),0.);for(int e=0;e<E;e++)su[eU[e]]+=q[e]/(1+q[e]);for(int i=0;i<nu;i++){su[i]=lim(tu[i]/su[i]);a[i]+=log(su[i]);}for(int e=0;e<E;e++)q[e]*=su[eU[e]];
        std::fill(sb.begin(),sb.end(),0.);for(int e=0;e<E;e++)sb[eV[e]]+=q[e]/(1+q[e]);for(int j=0;j<nv;j++){sb[j]=lim(tv[j]/sb[j]);b[j]+=log(sb[j]);}for(int e=0;e<E;e++)q[e]*=sb[eV[e]];
        std::fill(sb.begin(),sb.end(),0.);for(int e=0;e<E;e++){double y=q[e]/(1+q[e]);sb[nv+eS[e]]+=y;sb[nv+eD[e]]+=y;}for(int m=0;m<nm;m++){sb[nv+m]=lim(sqrt(cap[ml[m]]/sb[nv+m]));b[nv+m]+=log(sb[nv+m]);}for(int e=0;e<E;e++)q[e]*=sb[nv+eS[e]]*sb[nv+eD[e]]; } }
    double f=dual(a,b),ld=0; const double cst=R*log(2*M_PI);
    bool use_f32=(tol>=1e-5);
    size_t stotf=use_f32?prep_ws(wsf):0, stotd=use_f32?0:prep_ws(wsd);
    for(iters=0;iters<maxit;iters++){
      for(int e=0;e<E;e++){p[e]=1/(1+exp(-z[e]));w[e]=p[e]*(1-p[e]);} // z belongs to (a,b): the last dual() was the accepted one
      for(int i=0;i<nu;i++){gu[i]=tu[i]-mu*a[i];D[i]=mu;}
      for(int j=0;j<nv;j++)gb[j]=tv[j]-mu*b[j];
      for(int q=0;q<nm;q++)gb[nv+q]=cap[ml[q]]-mu*b[nv+q];
      for(int e=0;e<E;e++){const int i=eU[e],j=eV[e],s=nv+eS[e],d=nv+eD[e];const double P=p[e],y=w[e];gu[i]-=P;gb[j]-=P;gb[s]-=P;gb[d]-=P;D[i]+=y;}
      res=0;for(double y:gu)res=std::max(res,fabs(y));for(double y:gb)res=std::max(res,fabs(y));
      if(sp_cut<1e8&&(res<tol||(iters>=sp_it&&res<0.50))){
        auto spf=[](const double*q,int m){return m?*std::max_element(q,q+m)-*std::min_element(q,q+m):0.;};
        const double csp=std::max(std::max(spf(a.data(),nu),spf(b.data(),nv)),spf(b.data()+nv,nm));
        if(csp>sp_cut&&(res<0.15||csp>1.5*sp_cut)){ spread=csp; early_sp=true; break; }
      }
      if(use_f32) schur_and_chol(nu,nv,n,npad,stotf,mu,eU,eV,eS,eD,E,p.data(),w.data(),gu,gb,g0,D,ld,wsf);
      else        schur_and_chol(nu,nv,n,npad,stotd,mu,eU,eV,eS,eD,E,p.data(),w.data(),gu,gb,g0,D,ld,wsd);
      if(res<tol)break; if(f-.5*(ld+cst)<need){early=true;break;}
      double sl=use_f32?backsolve(nu,n,npad,wsf,gb,g0,gu,D,x,xu):backsolve(nu,n,npad,wsd,gb,g0,gu,D,x,xu);
      if(use_f32&&sl<=1e-10){
        use_f32=false; stotd=prep_ws(wsd);
        for(int i=0;i<nu;i++){gu[i]=tu[i]-mu*a[i];D[i]=mu;}
        for(int j=0;j<nv;j++)gb[j]=tv[j]-mu*b[j];
        for(int q=0;q<nm;q++)gb[nv+q]=cap[ml[q]]-mu*b[nv+q];
        for(int e=0;e<E;e++){const int i=eU[e],j=eV[e],s=nv+eS[e],d=nv+eD[e];const double P=p[e],y=w[e];gu[i]-=P;gb[j]-=P;gb[s]-=P;gb[d]-=P;D[i]+=y;}
        schur_and_chol(nu,nv,n,npad,stotd,mu,eU,eV,eS,eD,E,p.data(),w.data(),gu,gb,g0,D,ld,wsd);
        sl=backsolve(nu,n,npad,wsd,gb,g0,gu,D,x,xu);
      }
      double st=1,nf;for(;;){for(int i=0;i<nu;i++)na[i]=a[i]+st*xu[i];for(int r=0;r<n;r++)nb[r]=b[r]+st*x[r];nf=dual(na,nb);if(nf<=f-1e-4*st*sl||st<1e-9)break;st*=.5;}
      if(use_f32&&st<1e-9&&res>=tol){ use_f32=false; stotd=prep_ws(wsd); fill_z(a,b); continue; }
      a=na;b=nb;f=nf; if(sl<1e-10)break; }
    double H=0;for(int e=0;e<E;e++)if(p[e]>1e-300&&p[e]<1)H-=p[e]*log(p[e])+(1-p[e])*log1p(-p[e]); lnN=H-.5*(ld+cst);
    auto sp=[](const double*q,int n){return n?*std::max_element(q,q+n)-*std::min_element(q,q+n):0.;}; spread=std::max(std::max(sp(a.data(),nu),sp(b.data(),nv)),sp(b.data()+nv,nm));
    lu.assign(L+1,0);lv=lu;lm.assign(k+1,0);for(int i=0;i<nu;i++)lu[U[i]]=a[i];for(int j=0;j<nv;j++)lv[V[j]]=b[j];for(int q=0;q<nm;q++)lm[ml[q]]=b[nv+q]; for(int e=0;e<E;e++){es[e]=ml[es[e]];ed[e]=ml[ed[e]];} return !early&&!early_sp&&res<.0005; }
};

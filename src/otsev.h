// A quick sieve before the full test of a leftover (ostatok.h). Over 99% of the leftovers that stage 1 reports are impossible, and the full test needs two factorisations (5-40 ms) to see it.
// Here one factorisation serves the whole split: the inverse Hessian at its own multipliers is the first guess of L-BFGS, which lowers the dual function of the maximum-entropy problem.
// The dual is never below the entropy of a fractional solution, and that is never negative, so a value under 0 PROVES that the leftover is impossible. The full test asks for more (lnN > 10), so STOP may lie higher:
// half the Gaussian term of the split is still far below the entropy of anything the full test accepts. 96-99% of the impossible leftovers go this way.
// Proofs are used again: for fixed multipliers the bound is C - sum lm*rest, a microsecond for another leftover of the same split. The last 80 proofs of the split reject half of the
// leftovers at once, and for the rest the best of them is a good place to start. (Carried over to other splits they reject nothing.)
// Memory decides the speed when all threads work: the full inverse took 2 MB per thread at n = 1765 and made them wait for each other. Now one side of the labels is eliminated and the inverse Cholesky factor of the rest
// is kept as a triangle in half precision (0.3 MB): 12 threads at once, 1765: 6.8 -> 2.6 ms per leftover, 734 -> 19 ms per split.
// fit(): the maximum-entropy solution of a split by the same steps, with the factor of the whole board shared by all threads: 30 ms instead of 130-180 (and much more when all threads work).
#pragma once
#include <vector>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <mutex>
#include <algorithm>
#include <immintrin.h>
struct Otsev{
  struct Pt{ std::vector<float> x; double C; }; std::vector<Pt> pool; std::mutex pm; size_t made=0; double C0=0;
  int n=0,k=0,nm=0,R=0,E=0,M=0; double G=0; std::vector<int> mi,ml; std::vector<uint16_t> ei,ej,es,ed; std::vector<float> x0,Di,wt; std::vector<uint16_t> tri; std::vector<int> row;   // tri: the inverse Cholesky factor in half precision, row after row, every row padded to 8
  void init(int k_,const std::vector<int>&U,const std::vector<int>&V,const std::vector<char>&can,const std::vector<double>&lu,const std::vector<double>&lv,const std::vector<double>&lm){
    using std::vector; k=k_; n=U.size(); mi.assign(k+1,-1); ml.clear(); for(int m=1;m<=k;m++)if(can[m]){mi[m]=ml.size();ml.push_back(m);} nm=ml.size(); R=2*n+nm; M=n+nm; ei.clear();ej.clear();es.clear();ed.clear();
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){ const int x=U[i],y=V[j]; if((x^y)&1)continue; const int s=(x+y)/2,d=std::abs(x-y)/2; if(s>k||d<1||s==d||mi[s]<0||mi[d]<0)continue; ei.push_back(i);ej.push_back(n+j);es.push_back(2*n+mi[s]);ed.push_back(2*n+mi[d]); }
    E=ei.size(); x0.resize(R); for(int i=0;i<n;i++){x0[i]=lu[U[i]];x0[n+i]=lv[V[i]];} for(int q=0;q<nm;q++)x0[2*n+q]=lm[ml[q]];
    // Hessian [D C; C' S]: the labels U (D is diagonal) are eliminated, the rest gets a Cholesky factor, inverted in place
    wt.resize(E); Di.assign(n,.02f); static thread_local vector<float> L; const size_t W=(M+7)&~7; L.assign(W*M,0.f); vector<float> c(W); for(int i=0;i<M;i++)L[i*W+i]=.02f;
    for(int e=0,i=0;i<n;i++){ std::fill(c.begin(),c.end(),0.f); int lo=M; for(;e<E&&ei[e]==i;e++){ const double z=(double)x0[i]+x0[ej[e]]+x0[es[e]]+x0[ed[e]],p=1/(1+exp(-z)); const float w=p*(1-p); wt[e]=w; Di[i]+=w; const int a=ej[e]-n,b=es[e]-n,d=ed[e]-n; c[a]+=w;c[b]+=w;c[d]+=w; lo=std::min(lo,a); L[a*W+a]+=w;L[b*W+b]+=w;L[d*W+d]+=w;L[b*W+a]+=w;L[d*W+a]+=w;L[std::max(b,d)*W+std::min(b,d)]+=w; }
      for(int a=lo;a<M;a++){ const float y=c[a]/Di[i]; if(y==0)continue; float*o=&L[a*W]; const float*q=c.data(); for(int t=0;t<=a;t++)o[t]-=y*q[t]; } }
    double ld=0; for(int i=0;i<n;i++){ld+=log(Di[i]);Di[i]=1/Di[i];}
    for(int i=0;i<M;i++){ float*a=&L[i*W]; for(int j=0;j<i;j++){ const float*b=&L[j*W]; float y=a[j]; for(int t=0;t<j;t++)y-=a[t]*b[t]; a[j]=y*b[j]; } float y=a[i]; for(int t=0;t<i;t++)y-=a[t]*a[t]; y=std::max(y,1e-4f); ld+=log(y); a[i]=1/sqrtf(y); }   // the diagonal holds inverses
    G=.5*(ld+R*log(2*M_PI)); tri.clear(); row.assign(M+1,0); vector<float> o(W+8);
    for(int i=0;i<M;i++){ std::fill(o.begin(),o.end(),0.f); float*a=&L[i*W]; for(int t=0;t<i;t++){ const float y=a[t]; if(y==0)continue; const float*b=&L[t*W]; for(int q=0;q<=t;q++)o[q]-=y*b[q]; } const float y=a[i]; for(int q=0;q<i;q++)a[q]=o[q]*y; a[i]=y; row[i]=tri.size(); tri.resize(row[i]+((i+8)&~7)); std::fill(o.begin(),o.end(),0.f); std::copy(a,a+i+1,o.begin()); for(int q=0;q<=i;q+=8)_mm_storeu_si128((__m128i*)&tri[row[i]+q],_mm256_cvtps_ph(_mm256_loadu_ps(&o[q]),0)); } C0=constant(x0);
  }
  struct Work{ std::vector<float> x,g,d,nx,ng,tr,z,dz,q,tar,r,y; std::vector<std::vector<float>> s,yy; std::vector<float> rho; bool pure=false; };
  double constant(const std::vector<float>&x)const{ const float*X=x.data(); const uint16_t*a=ei.data(),*b=ej.data(),*c=es.data(),*d=ed.data(); float f=0; for(int e=0;e<E;e++){ const float z=X[a[e]]+X[b[e]]+X[c[e]]+X[d[e]],t=std::min(z,30.f); f+=logf(1+expf(t))+(z-t); } double F=f; for(int i=0;i<2*n;i++)F-=X[i]; return F; }
  void precond(const float*q,float*o,Work&w)const{ w.r.assign(M+8,0.f); w.y.assign(M+8,0.f); float*r=w.r.data(),*y=w.y.data(); const uint16_t*a=ei.data(),*b=ej.data(),*c=es.data(),*d=ed.data(); memcpy(r,q+n,M*4); float t[4096]; for(int i=0;i<n;i++)t[i]=q[i]*Di[i]; for(int e=0;e<E;e++){ const float v=wt[e]*t[a[e]]; r[b[e]-n]-=v;r[c[e]-n]-=v;r[d[e]-n]-=v; }
    for(int i=0;i<M;i++){ const uint16_t*h=&tri[row[i]]; __m256 s0=_mm256_setzero_ps(); int m=i+1; for(int j=0;j<m;j+=8)s0=_mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h+j))),_mm256_loadu_ps(r+j),s0); __m128 u=_mm_add_ps(_mm256_castps256_ps128(s0),_mm256_extractf128_ps(s0,1)); u=_mm_hadd_ps(u,u);u=_mm_hadd_ps(u,u); const __m256 v=_mm256_set1_ps(_mm_cvtss_f32(u)); for(int j=0;j<m;j+=8)_mm256_storeu_ps(y+j,_mm256_fmadd_ps(_mm256_cvtph_ps(_mm_loadu_si128((const __m128i*)(h+j))),v,_mm256_loadu_ps(y+j))); }
    memcpy(o+n,y,M*4); for(int i=0;i<n;i++)t[i]=q[i]; for(int e=0;e<E;e++)t[a[e]]-=wt[e]*(y[b[e]-n]+y[c[e]-n]+y[d[e]-n]); for(int i=0;i<n;i++)o[i]=t[i]*Di[i]; }
  double run(const std::vector<int>&rest,Work&w,int maxit,double stop){
    auto bound=[&](const std::vector<float>&x,double C){ const float*l=&x[2*n],*r=&w.tar[2*n]; float q=0; for(int t=0;t<nm;t++)q+=l[t]*r[t]; return C-q; }; w.tar.assign(R,1.f); for(int q=0;q<nm;q++)w.tar[2*n+q]=rest[ml[q]]; bool warm=false; w.x=x0; w.pure=false;
    { std::lock_guard<std::mutex> g(pm); double bv=bound(x0,C0); int b=-1; for(size_t i=0;i<pool.size();i++){ const double v=bound(pool[i].x,pool[i].C); if(v<bv){bv=v;b=i;if(v<stop)break;} } if(b>=0){ if(bv<stop){ w.pure=true; return bv; } w.x=pool[b].x; warm=true; } }
    for(auto*v:{&w.g,&w.ng,&w.nx,&w.d,&w.q})v->resize(R); w.z.resize(E); w.dz.resize(E); if(!warm)for(int q=0;q<nm;q++)if(!rest[ml[q]])w.x[2*n+q]-=4; w.s.clear();w.yy.clear();w.rho.clear(); const uint16_t*a=ei.data(),*b=ej.data(),*c=es.data(),*d=ed.data(); const float*T=w.tar.data();
    auto sums=[&](const std::vector<float>&x,std::vector<float>&z){ const float*X=x.data(); float*o=z.data(); for(int e=0;e<E;e++)o[e]=X[a[e]]+X[b[e]]+X[c[e]]+X[d[e]]; }; auto lin=[&](const std::vector<float>&x){ double F=0; for(int i=0;i<R;i++)F+=(double)x[i]*T[i]; return F; };
    auto along=[&](float t){ const float*z=w.z.data(),*v=w.dz.data(); float f=0; for(int e=0;e<E;e++){ const float y=z[e]-t*v[e],u=std::min(y,30.f); f+=logf(1+expf(u))+(y-u); } return (double)f; };   // the value on the line x - t d
    auto grad=[&](std::vector<float>&g){ float*G=g.data(); const float*z=w.z.data(); static thread_local std::vector<float> p; p.resize(E); float*P=p.data(); for(int e=0;e<E;e++)P[e]=1/(1+expf(-std::max(z[e],-80.f))); for(int i=0;i<R;i++)G[i]=-T[i]; for(int e=0;e<E;e++){const float q=P[e];G[a[e]]+=q;G[b[e]]+=q;G[c[e]]+=q;G[d[e]]+=q;} };
    std::fill(w.dz.begin(),w.dz.end(),0.f); sums(w.x,w.z); double l=lin(w.x),f=along(0)-l; grad(w.g); float al[64]; maxit=std::min(maxit,60);
    for(int it=0;it<maxit&&f>=stop;it++){ w.q=w.g; const int K=w.s.size(); for(int i=K-1;i>=0;i--){ const float*s=w.s[i].data(),*y=w.yy[i].data(); float v=0; for(int t=0;t<R;t++)v+=s[t]*w.q[t]; v*=w.rho[i]; al[i]=v; for(int t=0;t<R;t++)w.q[t]-=v*y[t]; }
      precond(w.q.data(),w.d.data(),w); for(int i=0;i<K;i++){ const float*s=w.s[i].data(),*y=w.yy[i].data(); float v=0; for(int t=0;t<R;t++)v+=y[t]*w.d[t]; v=al[i]-v*w.rho[i]; for(int t=0;t<R;t++)w.d[t]+=v*s[t]; }
      double sl=0; for(int t=0;t<R;t++)sl+=(double)w.d[t]*w.g[t]; if(sl<=1e-6)break; sums(w.d,w.dz); const double ld=lin(w.d); double st=1,nf=0; bool ok=false; for(int h=0;h<12&&!ok;h++){ nf=along(st)-l+st*ld; ok=nf<=f-1e-4*st*sl; if(!ok)st*=.4; } if(!ok)break;
      if(st==1)for(int h=0;h<12&&nf>=stop;h++){ const double tf=along(2*st)-l+2*st*ld; if(tf>=nf)break; nf=tf; st*=2; }   // an impossible leftover has a direction without a floor
      for(int t=0;t<R;t++)w.nx[t]=w.x[t]-(float)st*w.d[t]; if(nf<stop){ w.x.swap(w.nx); keep(w.x); return nf; }
      const float sf=st; for(int e=0;e<E;e++)w.z[e]-=sf*w.dz[e]; l-=st*ld; grad(w.ng); std::vector<float> s(R),y(R); float sy=0; for(int t=0;t<R;t++){s[t]=w.nx[t]-w.x[t];y[t]=w.ng[t]-w.g[t];sy+=s[t]*y[t];} if(sy>1e-8f){w.s.push_back(std::move(s));w.yy.push_back(std::move(y));w.rho.push_back(1/sy);} w.x.swap(w.nx);w.g.swap(w.ng); if(f-nf<1e-3){f=nf;break;} f=nf; }
    return f; }
  // the maximum-entropy solution when only the pairs with keep[e] are allowed, from the multipliers x (in and out); p: the probabilities. The factor made for all pairs still serves as the first guess. -> largest violation
  double fit(const std::vector<char>&on,const std::vector<float>&tar,std::vector<float>&x,std::vector<float>&p,double tol,int maxit,int*its=nullptr)const{
    std::vector<uint16_t> a,b,c,d; for(int e=0;e<E;e++)if(on[e]){a.push_back(ei[e]);b.push_back(ej[e]);c.push_back(es[e]);d.push_back(ed[e]);} const int F=a.size(); std::vector<float> z(F),dz(F),g(R),ng(R),dd(R),q(R); p.resize(F); std::vector<std::vector<float>> S,Y; std::vector<double> rho; Work w; double res=1e9;
    auto grad=[&](std::vector<float>&G){ for(int e=0;e<F;e++)p[e]=1/(1+expf(-std::max(z[e],-80.f))); std::vector<double> t(R); for(int i=0;i<R;i++)t[i]=-tar[i]; for(int e=0;e<F;e++){const float v=p[e];t[a[e]]+=v;t[b[e]]+=v;t[c[e]]+=v;t[d[e]]+=v;} res=0; for(int i=0;i<R;i++){G[i]=t[i];res=std::max(res,fabs(t[i]));} };
    auto along=[&](float t){ double s=0; for(int o=0;o<F;o+=4096){ float f=0; const int h=std::min(F,o+4096); for(int e=o;e<h;e++){ const float y=z[e]-t*dz[e],u=std::min(y,30.f); f+=logf(1+expf(u))+(y-u); } s+=f; } return s; };
    for(int e=0;e<F;e++)z[e]=x[a[e]]+x[b[e]]+x[c[e]]+x[d[e]]; grad(g); double f=along(0); int it=0; for(;it<maxit&&res>tol;it++){ q=g; const int K=S.size(); std::vector<double> al(K); for(int i=K-1;i>=0;i--){ double v=0; for(int t=0;t<R;t++)v+=(double)S[i][t]*q[t]; v*=rho[i]; al[i]=v; for(int t=0;t<R;t++)q[t]-=(float)v*Y[i][t]; }
      precond(q.data(),dd.data(),w); for(int i=0;i<K;i++){ double v=0; for(int t=0;t<R;t++)v+=(double)Y[i][t]*dd[t]; v=al[i]-v*rho[i]; for(int t=0;t<R;t++)dd[t]+=(float)v*S[i][t]; }
      double sl=0,ld=0; for(int t=0;t<R;t++){sl+=(double)dd[t]*g[t];ld+=(double)dd[t]*tar[t];} if(sl<=0)break; for(int e=0;e<F;e++)dz[e]=dd[a[e]]+dd[b[e]]+dd[c[e]]+dd[d[e]]; double st=1,nf=f; bool ok=false; for(int h=0;h<12&&!ok;h++){ nf=along(st)+st*ld; ok=nf<=f-1e-4*st*sl+1e-3; if(!ok)st*=.4; } if(!ok)break;
      std::vector<float> s(R),y(R); for(int t=0;t<R;t++){s[t]=-(float)st*dd[t];x[t]+=s[t];} for(int e=0;e<F;e++)z[e]-=(float)st*dz[e]; f=along(0); grad(ng); double sy=0; for(int t=0;t<R;t++){y[t]=ng[t]-g[t];sy+=(double)s[t]*y[t];} if(sy>1e-9){ if(S.size()>=30){S.erase(S.begin());Y.erase(Y.begin());rho.erase(rho.begin());} S.push_back(s);Y.push_back(y);rho.push_back(1/sy);} g.swap(ng); }
    if(its)*its=it; return res; }
  void keep(const std::vector<float>&x){ Pt t{x,constant(x)}; std::lock_guard<std::mutex> g(pm); if(pool.size()<80)pool.push_back(std::move(t)); else pool[made%80]=std::move(t); made++; }
};

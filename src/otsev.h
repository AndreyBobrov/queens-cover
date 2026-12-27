// A quick sieve before the full test of a leftover (ostatok.h). Over 99% of the leftovers that stage 1 reports are impossible, and the full test needs two factorisations (5-40 ms) to see it.
// Here one factorisation serves the whole split: the inverse Hessian at its own multipliers is the first guess of L-BFGS, which lowers the dual function of the maximum-entropy problem.
// The dual is never below the entropy of a fractional solution, and that is never negative, so a value under 0 PROVES that the leftover is impossible. The full test asks for more (lnN > 10), so STOP may lie higher:
// half the Gaussian term of the split is still far below the entropy of anything the full test accepts. 96-99% of the impossible leftovers go this way.
// Proofs are used again: for fixed multipliers the bound is C - sum lm*rest, a microsecond for another leftover of the same split. The last 80 proofs of the split reject half of the
// leftovers at once, and for the rest the best of them is a good place to start. (Carried over to other splits they reject nothing.) Per leftover, one thread, full test -> sieve: 1101 5.5 -> 0.9 ms, 1329 6.9 -> 0.9, 1765 21.9 -> 3.9.
#pragma once
#include <vector>
#include <cmath>
#include <mutex>
#include <algorithm>
struct Otsev{
  struct Pt{ std::vector<float> x; double C; }; std::vector<Pt> pool; std::mutex pm; size_t made=0; double C0=0;
  int n=0,k=0,nm=0,R=0,E=0; double G=0; std::vector<int> mi,ml,ei,ej,es,ed; std::vector<float> Hi,x0;
  // U, V: labels of the leftovers; can[m]: may magnitude m be left at all; lu, lv (by label), lm: multipliers of the split
  void init(int k_,const std::vector<int>&U,const std::vector<int>&V,const std::vector<char>&can,const std::vector<double>&lu,const std::vector<double>&lv,const std::vector<double>&lm){
    using std::vector; k=k_; n=U.size(); mi.assign(k+1,-1); ml.clear(); for(int m=1;m<=k;m++)if(can[m]){mi[m]=ml.size();ml.push_back(m);} nm=ml.size(); R=2*n+nm; ei.clear();ej.clear();es.clear();ed.clear();
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){ const int x=U[i],y=V[j]; if((x^y)&1)continue; const int s=(x+y)/2,d=std::abs(x-y)/2; if(s>k||d<1||s==d||mi[s]<0||mi[d]<0)continue; ei.push_back(i);ej.push_back(n+j);es.push_back(2*n+mi[s]);ed.push_back(2*n+mi[d]); }
    E=ei.size(); x0.resize(R); for(int i=0;i<n;i++){x0[i]=lu[U[i]];x0[n+i]=lv[V[i]];} for(int q=0;q<nm;q++)x0[2*n+q]=lm[ml[q]];
    const size_t r=R; vector<double> L(r*r,0.),I(r*r,0.); for(int e=0;e<E;e++){ const int c[4]={ei[e],ej[e],es[e],ed[e]}; double z=0; for(int q:c)z+=x0[q]; const double p=1/(1+exp(-z)),w=p*(1-p); for(int a:c)for(int b:c)if(b<=a)L[a*r+b]+=w; } for(size_t i=0;i<r;i++)L[i*r+i]+=.02;
    double ld=0; for(size_t i=0;i<r;i++){ double*a=&L[i*r]; for(size_t j=0;j<i;j++){ const double*b=&L[j*r]; double y=a[j]; for(size_t t=0;t<j;t++)y-=a[t]*b[t]; a[j]=y/b[j]; } double y=a[i]; for(size_t t=0;t<i;t++)y-=a[t]*a[t]; y=sqrt(std::max(y,1e-9)); a[i]=y; ld+=2*log(y); } G=.5*(ld+R*log(2*M_PI));
    for(size_t i=0;i<r;i++){ double*o=&I[i*r]; const double*a=&L[i*r]; for(size_t t=0;t<i;t++){ const double y=a[t]; if(y==0)continue; const double*b=&I[t*r]; for(size_t q=0;q<=t;q++)o[q]-=y*b[q]; } o[i]+=1; const double y=1/a[i]; for(size_t q=0;q<=i;q++)o[q]*=y; }   // inverse of L, row after row
    vector<double> H(r*r,0.); for(size_t t=0;t<r;t++){ const double*b=&I[t*r]; for(size_t i=0;i<=t;i++){ const double y=b[i]; if(y==0)continue; double*o=&H[i*r]; for(size_t q=0;q<=i;q++)o[q]+=y*b[q]; } } Hi.resize(r*r); for(size_t i=0;i<r;i++)for(size_t q=0;q<=i;q++)Hi[i*r+q]=Hi[q*r+i]=H[i*r+q];
    C0=constant(x0);
  }
  double constant(const std::vector<float>&x)const{ const float*X=x.data(); const int*a=ei.data(),*b=ej.data(),*c=es.data(),*d=ed.data(); float f=0; for(int e=0;e<E;e++){ const float z=X[a[e]]+X[b[e]]+X[c[e]]+X[d[e]],t=std::min(z,30.f); f+=logf(1+expf(t))+(z-t); } double F=f; for(int i=0;i<2*n;i++)F-=X[i]; return F; }
  struct Work{ std::vector<float> x,g,d,nx,ng,tr,z,q,tar; std::vector<std::vector<float>> s,y; std::vector<float> rho; bool pure=false; };
  // the smallest value of the dual that was reached (stops below STOP); w.x: the multipliers there
  double run(const std::vector<int>&rest,Work&w,int maxit,double stop){
    auto bound=[&](const std::vector<float>&x,double C){ const float*l=&x[2*n]; float q=0; for(int t=0;t<nm;t++)q+=l[t]*w.tar[2*n+t]; return C-q; }; w.tar.assign(R,1.f); for(int q=0;q<nm;q++)w.tar[2*n+q]=rest[ml[q]]; bool warm=false; w.x=x0; w.pure=false;
    { std::lock_guard<std::mutex> g(pm); double bv=bound(x0,C0); int b=-1; for(size_t i=0;i<pool.size();i++){ const double v=bound(pool[i].x,pool[i].C); if(v<bv){bv=v;b=i;if(v<stop)break;} } if(b>=0){ if(bv<stop){ w.pure=true; return bv; } w.x=pool[b].x; warm=true; } }
    for(auto*v:{&w.g,&w.ng,&w.nx,&w.d,&w.tr,&w.q})v->resize(R); w.z.resize(E); if(!warm)for(int q=0;q<nm;q++)if(!rest[ml[q]])w.x[2*n+q]-=4; w.s.clear();w.y.clear();w.rho.clear();
    auto ev=[&](const std::vector<float>&x,float*G){ const int*a=ei.data(),*b=ej.data(),*c=es.data(),*d=ed.data(); const float*X=x.data(),*T=w.tar.data(); float*z=w.z.data(); for(int e=0;e<E;e++)z[e]=X[a[e]]+X[b[e]]+X[c[e]]+X[d[e]];
      float f=0; for(int e=0;e<E;e++){ const float t=std::min(z[e],30.f),q=expf(t); f+=logf(1+q)+(z[e]-t); z[e]=q/(1+q); } double F=f; for(int i=0;i<R;i++)F-=(double)X[i]*T[i]; if(G){ for(int i=0;i<R;i++)G[i]=-T[i]; for(int e=0;e<E;e++){const float q=z[e];G[a[e]]+=q;G[b[e]]+=q;G[c[e]]+=q;G[d[e]]+=q;} } return F; };
    double f=ev(w.x,w.g.data()); float al[64]; maxit=std::min(maxit,60);
    for(int it=0;it<maxit&&f>=stop;it++){ w.q=w.g; const int M=w.s.size(); for(int i=M-1;i>=0;i--){ const float*s=w.s[i].data(),*y=w.y[i].data(); float a=0; for(int t=0;t<R;t++)a+=s[t]*w.q[t]; a*=w.rho[i]; al[i]=a; for(int t=0;t<R;t++)w.q[t]-=a*y[t]; }
      for(int i=0;i<R;i++){ const float*h=&Hi[(size_t)i*R],*q=w.q.data(); float y=0; for(int t=0;t<R;t++)y+=h[t]*q[t]; w.d[i]=y; } for(int i=0;i<M;i++){ const float*s=w.s[i].data(),*y=w.y[i].data(); float b=0; for(int t=0;t<R;t++)b+=y[t]*w.d[t]; b=al[i]-b*w.rho[i]; for(int t=0;t<R;t++)w.d[t]+=b*s[t]; }
      double sl=0; for(int t=0;t<R;t++)sl+=(double)w.d[t]*w.g[t]; if(sl<=1e-6)break; double st=1,nf=0; bool ok=false; for(int h=0;h<12&&!ok;h++){ for(int t=0;t<R;t++)w.nx[t]=w.x[t]-(float)st*w.d[t]; nf=ev(w.nx,nullptr); ok=nf<=f-1e-4*st*sl; if(!ok)st*=.4; } if(!ok)break;
      if(st==1)for(int h=0;h<12&&nf>=stop;h++){ for(int t=0;t<R;t++)w.tr[t]=w.x[t]-(float)(2*st)*w.d[t]; const double tf=ev(w.tr,nullptr); if(tf>=nf)break; nf=tf; st*=2; w.nx.swap(w.tr); }   // an impossible leftover has a direction without a floor
      if(nf<stop){ w.x.swap(w.nx); keep(w.x); return nf; } ev(w.nx,w.ng.data()); std::vector<float> s(R),y(R); float sy=0; for(int t=0;t<R;t++){s[t]=w.nx[t]-w.x[t];y[t]=w.ng[t]-w.g[t];sy+=s[t]*y[t];} if(sy>1e-8f){w.s.push_back(std::move(s));w.y.push_back(std::move(y));w.rho.push_back(1/sy);} w.x.swap(w.nx);w.g.swap(w.ng); if(f-nf<1e-3){f=nf;break;} f=nf; }
    return f; }
  void keep(const std::vector<float>&x){ Pt t{x,constant(x)}; std::lock_guard<std::mutex> g(pm); if(pool.size()<80)pool.push_back(std::move(t)); else pool[made%80]=std::move(t); made++; }
};

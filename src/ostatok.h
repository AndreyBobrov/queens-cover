// A fast test whether a leftover can still be completed: the maximum-entropy model of ocenka.cpp / run_ocenka (every pair independently with probability p,
// all labels and magnitudes right on average), solved by Newton's method. Faster than run_ocenka for three reasons: the difference labels are eliminated
// first (a third fewer unknowns in the dense part), a few cheap scaling sweeps from the known multipliers give the start, and a hopeless
// leftover is dropped as soon as the bound shows it: the dual value f only falls, and at the optimum it equals the entropy.
#pragma once
#include <vector>
#include <cmath>
#include <algorithm>
#ifndef OSTATOK_MU
#define OSTATOK_MU 1e-6                                                           // softening; a start whose span grows when this shrinks is impossible
#endif
struct Ostatok{
  double lnN=-1e9,res=1e9,spread=0; int iters=0; bool early=false;                       // results
  std::vector<double> tu,tv; bool zero=false;                                           // how often each label is used on average (empty: once); zero: labels and magnitude 0 take part
  std::vector<double> lu,lv,lm;                                                         // multipliers by label / magnitude (also the start of the next solve)
  std::vector<int> eu,ev,es,ed; std::vector<double> p;                                   // pairs (indices into U, V; magnitudes) and probabilities
  // allowed(i,j): may U[i] and V[j] be a pair; need: smallest useful lnN
  template<class Fn> bool solve(int k,const std::vector<int>&U,const std::vector<int>&V,const std::vector<int>&cap,const Ostatok*from,Fn allowed,double tol,int maxit,double need,int sweeps=6){
    using std::vector; const int nu=U.size(),nv=V.size(); vector<int> mi(k+1,-1),ml; for(int m=zero?0:1;m<=k;m++)if(cap[m]>0){mi[m]=ml.size();ml.push_back(m);} const int nm=ml.size(),n=nv+nm,R=nu+n; const double mu=OSTATOK_MU;
    int L=k;for(int x:U)L=std::max(L,x);for(int x:V)L=std::max(L,x); eu.clear();ev.clear();es.clear();ed.clear(); vector<int> du(nu,0),dv(nv,0),dm(nm,0);
    for(int i=0;i<nu;i++)for(int j=0;j<nv;j++){int u=U[i],v=V[j];if((u^v)&1)continue;int s=(u+v)>>1,d=std::abs(u-v)>>1;if(s>k||(!zero&&(d<1||s==d))||s==0||mi[s]<0||mi[d]<0||!allowed(i,j))continue;eu.push_back(i);ev.push_back(j);es.push_back(mi[s]);ed.push_back(mi[d]);du[i]++;dv[j]++;dm[mi[s]]++;dm[mi[d]]++;}
    res=99;lnN=-1e9;early=false;iters=0; for(int x:du)if(!x)return false;for(int x:dv)if(!x)return false;for(int q=0;q<nm;q++)if(dm[q]<cap[ml[q]])return false;
    if(tv.empty())tv.assign(nv,1.);if(tu.empty())tu.assign(nu,1.);
    const int E=eu.size(); vector<double> a(nu,-3.),b(n,0.),z(E),w(E),gu(nu),gb(n),g0(n),D(nu),C((size_t)nu*n),S((size_t)n*(n+1)/2),pan((size_t)4*n),x(n),xu(nu),na(nu),nb(n); p.assign(E,0);
    if(from){for(int i=0;i<nu;i++)a[i]=from->lu[U[i]];for(int j=0;j<nv;j++)b[j]=from->lv[V[j]];for(int q=0;q<nm;q++)b[nv+q]=from->lm[ml[q]];}
    auto row=[](int r){return (size_t)r*(r+1)/2;};                                            // S: lower triangle, row after row
    const int*eU=eu.data(),*eV=ev.data(),*eS=es.data(),*eD=ed.data();
    auto fill_z=[&](const vector<double>&A,const vector<double>&B){const double*pa=A.data(),*pb=B.data(),*pm=pb+nv;double*o=z.data();for(int e=0;e<E;e++)o[e]=pa[eU[e]]+pb[eV[e]]+pm[eS[e]]+pm[eD[e]];};
    auto dual=[&](const vector<double>&A,const vector<double>&B){fill_z(A,B);double f=0;const double*o=z.data();for(int e=0;e<E;e++)f+=o[e]>35?o[e]:log(1+exp(o[e]));      /* cutting o at 600 instead made the value fall without end: a long step then looked good and a possible start came out impossible (board 1277) */ for(int i=0;i<nu;i++)f-=A[i]*tu[i]-.5*mu*A[i]*A[i];for(int j=0;j<nv;j++)f-=B[j]*tv[j]-.5*mu*B[j]*B[j];for(int q=0;q<nm;q++)f-=B[nv+q]*cap[ml[q]]-.5*mu*B[nv+q]*B[nv+q];return f;};
    // cheap start: iterative scaling with p = q/(1+q)
    { vector<double> q(E),su(nu),sb(n);fill_z(a,b);for(int e=0;e<E;e++)q[e]=exp(std::min(z[e],30.)); auto lim=[](double r){return std::min(20.,std::max(.05,r));};
      for(int t=0;t<sweeps;t++){ std::fill(su.begin(),su.end(),0.);for(int e=0;e<E;e++)su[eU[e]]+=q[e]/(1+q[e]);for(int i=0;i<nu;i++){su[i]=lim(tu[i]/su[i]);a[i]+=log(su[i]);}for(int e=0;e<E;e++)q[e]*=su[eU[e]];
        std::fill(sb.begin(),sb.end(),0.);for(int e=0;e<E;e++)sb[eV[e]]+=q[e]/(1+q[e]);for(int j=0;j<nv;j++){sb[j]=lim(tv[j]/sb[j]);b[j]+=log(sb[j]);}for(int e=0;e<E;e++)q[e]*=sb[eV[e]];
        std::fill(sb.begin(),sb.end(),0.);for(int e=0;e<E;e++){double y=q[e]/(1+q[e]);sb[nv+eS[e]]+=y;sb[nv+eD[e]]+=y;}for(int m=0;m<nm;m++){sb[nv+m]=lim(sqrt(cap[ml[m]]/sb[nv+m]));b[nv+m]+=log(sb[nv+m]);}for(int e=0;e<E;e++)q[e]*=sb[nv+eS[e]]*sb[nv+eD[e]]; } }
    double f=dual(a,b),ld=0; const double cst=R*log(2*M_PI);
    for(iters=0;iters<maxit;iters++){
      for(int e=0;e<E;e++){p[e]=1/(1+exp(-z[e]));w[e]=p[e]*(1-p[e]);} // z belongs to (a,b): the last dual() was the accepted one
      std::fill(C.begin(),C.end(),0.);std::fill(S.begin(),S.end(),0.);for(int i=0;i<nu;i++){gu[i]=tu[i]-mu*a[i];D[i]=mu;}for(int j=0;j<nv;j++)gb[j]=tv[j]-mu*b[j];for(int q=0;q<nm;q++)gb[nv+q]=cap[ml[q]]-mu*b[nv+q];
      for(int e=0;e<E;e++){const int i=eU[e],j=eV[e],s=nv+eS[e],d=nv+eD[e];const double P=p[e],y=w[e];gu[i]-=P;gb[j]-=P;gb[s]-=P;gb[d]-=P;D[i]+=y;double*c=&C[(size_t)i*n];c[j]+=y;c[s]+=y;c[d]+=y;S[row(j)+j]+=y;S[row(s)+s]+=y;S[row(d)+d]+=y;S[row(s)+j]+=y;S[row(d)+j]+=y;S[row(std::max(s,d))+std::min(s,d)]+=s==d?2*y:y;}
      res=0;for(double y:gu)res=std::max(res,fabs(y));for(double y:gb)res=std::max(res,fabs(y));
      g0=gb;ld=0;for(int i=0;i<nu;i++)ld+=log(D[i]); {for(int i=0;i<nu;i++){double*c=&C[(size_t)i*n];const double h=1/sqrt(D[i]);for(int q=0;q<n;q++)c[q]*=h;gu[i]*=h;}                       // C and gu are now divided by sqrt(D)
        for(int r=0;r<n;r++){double*__restrict s=&S[row(r)];s[r]+=mu;int i=0;double y=0;for(;i+3<nu;i+=4){const double*c0=&C[(size_t)i*n],*c1=c0+n,*c2=c1+n,*c3=c2+n;const double a0=c0[r],a1=c1[r],a2=c2[r],a3=c3[r];if(a0==0&&a1==0&&a2==0&&a3==0)continue;y+=a0*gu[i]+a1*gu[i+1]+a2*gu[i+2]+a3*gu[i+3];for(int q=0;q<=r;q++)s[q]-=a0*c0[q]+a1*c1[q]+a2*c2[q]+a3*c3[q];}
          for(;i<nu;i++){const double*c=&C[(size_t)i*n];const double a0=c[r];if(a0==0)continue;y+=a0*gu[i];for(int q=0;q<=r;q++)s[q]-=a0*c[q];} gb[r]-=y;} }
      for(int j=0;j<n;j+=4){const int w=std::min(4,n-j);                                                                                             // Cholesky, four columns at a time; the diagonal holds inverses
        for(int r=j;r<n;r++){double*A=&S[row(r)];for(int q=j;q<std::min(r,j+w);q++){double y=A[q];const double*B=&S[row(q)];for(int t=j;t<q;t++)y-=A[t]*B[t];A[q]=y*B[q];}if(r<j+w){double y=A[r];for(int t=j;t<r;t++)y-=A[t]*A[t];y=std::max(y,1e-12);ld+=log(y);A[r]=1/sqrt(y);}for(int t=0;t<w;t++)pan[(size_t)t*n+r]=r>=j+t?A[j+t]:0;}
        if(w<4)break; const double*c0=&pan[0],*c1=c0+n,*c2=c1+n,*c3=c2+n; for(int r=j+4;r<n;r++){double*__restrict A=&S[row(r)];const double a0=c0[r],a1=c1[r],a2=c2[r],a3=c3[r];for(int q=j+4;q<=r;q++)A[q]-=a0*c0[q]+a1*c1[q]+a2*c2[q]+a3*c3[q];} }
      if(res<tol)break; if(f-.5*(ld+cst)<need){early=true;break;}
      for(int r=0;r<n;r++){double y=gb[r];const double*A=&S[row(r)];for(int q=0;q<r;q++)y-=A[q]*x[q];x[r]=y*A[r];} for(int r=n-1;r>=0;r--){const double*A=&S[row(r)];x[r]*=A[r];const double y=x[r];for(int q=0;q<r;q++)x[q]-=y*A[q];}
      double sl=0; for(int r=0;r<n;r++)sl+=g0[r]*x[r]; for(int i=0;i<nu;i++){double y=gu[i];const double*c=&C[(size_t)i*n];for(int q=0;q<n;q++)y-=c[q]*x[q];const double h=sqrt(D[i]);xu[i]=y/h;sl+=gu[i]*h*xu[i];}
      double st=1,nf;for(;;){for(int i=0;i<nu;i++)na[i]=a[i]+st*xu[i];for(int r=0;r<n;r++)nb[r]=b[r]+st*x[r];nf=dual(na,nb);if(nf<=f-1e-4*st*sl||st<1e-9)break;st*=.5;} a=na;b=nb;f=nf; if(sl<1e-10)break; }
    double H=0;for(int e=0;e<E;e++)if(p[e]>1e-300&&p[e]<1)H-=p[e]*log(p[e])+(1-p[e])*log1p(-p[e]); lnN=H-.5*(ld+cst);
    auto sp=[](const double*q,int n){return n?*std::max_element(q,q+n)-*std::min_element(q,q+n):0.;}; spread=std::max(std::max(sp(a.data(),nu),sp(b.data(),nv)),sp(b.data()+nv,nm));
    lu.assign(L+1,0);lv=lu;lm.assign(k+1,0);for(int i=0;i<nu;i++)lu[U[i]]=a[i];for(int j=0;j<nv;j++)lv[V[j]]=b[j];for(int q=0;q<nm;q++)lm[ml[q]]=b[nv+q]; for(int e=0;e<E;e++){es[e]=ml[es[e]];ed[e]=ml[ed[e]];} return !early&&res<.0005; }
};

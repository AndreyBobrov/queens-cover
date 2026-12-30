// How many completions has the MAIN class of a leftover? ln of the number of ways to pair Uh with Vh so that every magnitude that only the main class can use comes out right (the others, shared with the small class, are left free):
// the entropy of the main pairs in the fractional solution minus the Gaussian correction 1/2 (ln det H + rank ln 2 pi). This is the very task of the exact search (perebor2.h), so it tells better than the span which leftovers can be completed.
// The measure was found by Google Gemini (assignment 4, 27 December 2026) on leftovers of boards 1341 and 1401.
#pragma once
#include <cmath>
#include <cstdlib>
#include <vector>
#include "../ostatok.h"
struct Osnova{ double lnN=0,entropy=0; int rank=0,hard=0,pairs=0;
  // o: the solved leftover (labels U, V); main: is U[i] in the main class
  template<class F> void rate(int k,const std::vector<int>&U,const std::vector<int>&V,const std::vector<int>&rest,const Ostatok&o,F main){ using std::vector; const int E=o.p.size(); vector<double> s(k+1,0.); for(int e=0;e<E;e++)if(!main(o.eu[e])){s[o.es[e]]+=o.p[e];s[o.ed[e]]+=o.p[e];}
    vector<int> iu(U.size(),-1),iv(V.size(),-1),im(k+1,-1); int n=0; entropy=0;pairs=0; for(int e=0;e<E;e++)if(main(o.eu[e])){ if(iu[o.eu[e]]<0)iu[o.eu[e]]=n++; if(iv[o.ev[e]]<0)iv[o.ev[e]]=n++; } hard=0; for(int m=1;m<=k;m++)if(rest[m]>0&&s[m]<=.05){im[m]=n++;hard++;}
    vector<double> A((size_t)n*n,0.); for(int e=0;e<E;e++)if(main(o.eu[e])){ const double p=o.p[e]; if(p<1e-12||p>1-1e-12)continue; entropy-=p*log(p)+(1-p)*log1p(-p); pairs+=p>.001; const double w=p*(1-p); int q[4]={iu[o.eu[e]],iv[o.ev[e]],im[o.es[e]],im[o.ed[e]]}; for(int a:q)if(a>=0)for(int b:q)if(b>=0)A[(size_t)a*n+b]+=w; }
    double ld=0; rank=0; for(int c=0;c<n;c++){ double d=A[(size_t)c*n+c]; for(int t=0;t<c;t++)d-=A[(size_t)c*n+t]*A[(size_t)c*n+t]; if(d<1e-7){ for(int r=c;r<n;r++)A[(size_t)r*n+c]=0; continue; } rank++; ld+=log(d); const double q=1/sqrt(d); A[(size_t)c*n+c]=sqrt(d); for(int r=c+1;r<n;r++){ double x=A[(size_t)r*n+c]; const double*a=&A[(size_t)r*n],*b=&A[(size_t)c*n]; for(int t=0;t<c;t++)x-=a[t]*b[t]; A[(size_t)r*n+c]=x*q; } }
    lnN=entropy-.5*(ld+rank*log(2*M_PI)); } };

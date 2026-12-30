// Lines for placements of 2k+1 queens on the board n=4k+1 that occupy every ODD row and column (coordinates -2k..2k): 2k of each, so one queen more stands in a row al and a column al (kind 11 of vidy.py).
// All differences are required ones, so Sum d = 0 puts the extra row and column at the same number al; two excess sums al+t and al-t, and the squares give t^2-al^2 = Z(p). al = 0 is the case of nechet.py.
// Required (halved labels): differences even to 2p, odd to 2(k-p)-1; sums even to 2(k-p-1), odd to 2p-1. Rated like linii.cpp, by the span of the magnitudes in the fractional solution of the symmetrised problem.
// usage: vid11 n threads [span up to which to print=1e9]     output: span p al e1 e2
#include "../../../src/ostatok.h"
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <thread>
using namespace std; typedef long long ll;
int main(int ac,char**av){ const int n=atoi(av[1]),NT=atoi(av[2]); const double top=ac>3?atof(av[3]):1e9; const ll k=(n-1)/4; struct T{int p;ll al,t;double sp=-1,z;}; vector<T> L;
  for(ll p=1;p<k-1;p++){ ll req=0; for(ll i=1;i<=p;i++)req+=4*(2*i)*(2*i); for(ll i=1;i<=k-p;i++)req+=4*(2*i-1)*(2*i-1); for(ll i=1;i<=k-p-1;i++)req+=4*(2*i)*(2*i); for(ll i=1;i<=p;i++)req+=4*(2*i-1)*(2*i-1); ll sq=0; for(ll m=1;m<2*k;m+=2)sq+=4*m*m; const ll Z=sq-req;
    for(ll al=0;al<=2*k;al++){ const ll z=Z+al*al; if(z<0)continue; const ll t=llround(sqrt((double)z)); if(t*t!=z||((t^al)&1))continue; if(al+t>4*k||t==al)continue; L.push_back({(int)p,al,t,-1,(double)Z/k/k}); } }
  atomic<int> nx{0}; vector<thread> th; for(int w=0;w<NT;w++)th.emplace_back([&]{ for(int i;(i=nx++)<(int)L.size();){ auto&l=L[i]; const int p=l.p; vector<int> U,V,cap(2*k+1,0); Ostatok o; for(int m=1;m<2*k;m+=2)cap[m]=2; cap[l.al]+=1; if(!l.al)cap[0]=1;
      for(int j=1;j<=p;j++)U.push_back(4*j); for(int j=1;j<=k-p;j++)U.push_back(4*j-2); for(int j=1;j<=k-p-1;j++)V.push_back(4*j); for(int j=1;j<=p;j++)V.push_back(4*j-2); o.tu.assign(U.size(),1.);o.tv.assign(V.size(),1.); U.push_back(0);o.tu.push_back(.5);V.push_back(0);o.tv.push_back(.5); for(ll e:{l.al+l.t,llabs(l.al-l.t)}){V.push_back(e);o.tv.push_back(.5);} o.zero=true;
      if(o.solve(2*k,U,V,cap,nullptr,[](int,int){return true;},1e-6,60,-1e9)){ double a=1e300,b=-1e300; for(int m=1;m<2*k;m++)if(cap[m]>0){a=min(a,o.lm[m]);b=max(b,o.lm[m]);} l.sp=b-a; } } }); for(auto&t:th)t.join();
  sort(L.begin(),L.end(),[](auto&a,auto&b){return (a.sp<0?1e18:a.sp)<(b.sp<0?1e18:b.sp);}); int good=0; for(auto&l:L)good+=l.sp>=0; printf("%d sets %zu possible %d\n",n,L.size(),good); for(auto&l:L)if(l.sp>=0&&l.sp<=top)printf("%.1f p %d al %lld e %lld %lld Z/k2 %.2f\n",l.sp,l.p,l.al,l.al+l.t,l.al-l.t,l.z); }

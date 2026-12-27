// How much room do the lines alone leave, before a core is chosen? For a board n = 4k+1 with a centre queen and few even lines: every set of four excess
// sums P+t, P-t, -P+u, -P-u with 2P^2+t^2+u^2 = R (see pravilo.py), rated by the span of the multipliers of the magnitudes in the fractional solution
// without a core (each excess sum counts half a pair). An excess sum may repeat a required one.
// With "empty": few odd lines and no queen in the centre (label 0 of both kinds and row and column 0 go to other queens).
// With "third": few odd lines, no queen in the centre, and the excess is one pair +-t among the differences and one +-u among the sums (nachala.third), printed as t -t u -u.
// usage: linii n threads [Rmin/k^2 Rmax/k^2 [empty|centre|third [m]]]      output, one line per set: span p e1 e2 e3 e4
// With m only the best m sets (one of each up to signs), each followed by a line of multipliers: differences 0..2k, sums 0..2k, magnitudes 0..k.
// The log-odds of a queen (x,y) are the multipliers of |y-x|, |x+y|, |x| and |y| added up.
#include "ostatok.h"
#include <array>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <thread>
#include <mutex>
#include <random>
#include <algorithm>
using namespace std; typedef long long ll;
int main(int ac,char**av){ const int n=atoi(av[1]),NT=atoi(av[2]); const double lo=ac>4?atof(av[3]):.3,hi=ac>4?atof(av[4]):7; const bool th3=ac>5&&av[5][0]=='t',em=th3||(ac>5&&av[5][0]=='e'); const ll k=(n-1)/4; struct T{int p;array<ll,4> e;}; vector<T> L;
  for(ll p=em?k/2+1:1;em?p<k:2*p<k;p++){ const ll q=k-p,N=-4*k*k*k+24*k*p*q+6*k*k+2*k+12*q*q-4*p-10*q+3; if(N%3||N<=lo*3*k*k||N>hi*3*k*k)continue; const ll R=N/3;
    for(ll P=1;2*P*P<=R;P++)for(ll t=0;t*t<=R-2*P*P;t++){ const ll z=R-2*P*P-t*t,u=llround(sqrt((double)z)); if(u*u!=z)continue; const array<ll,4> e={P+t,P-t,-P+u,-P-u}; bool ok=true; for(int i=0;i<4;i++){if(llabs(e[i])>2*k||!e[i])ok=false;for(int j=0;j<i;j++)if(llabs(e[i])==llabs(e[j]))ok=false;} if(ok)L.push_back({(int)p,e}); } }
  if(th3){ L.clear(); for(ll p=k/2;p<k-1;p++){ const ll q=k-1-p,N=4*k*k*k+6*k*k+2*k-4*p*(p+1)*(2*p+1)-2*q*(4*q*q-1); if(N%3||N<6*k*k||N>21*k*k)continue; const ll R=N/3; for(ll t=2*q+1;2*t*t<=R;t+=2){ const ll u=llround(sqrt((double)(R-t*t))); if(t*t+u*u==R&&u%2&&u<=2*k)L.push_back({(int)p,{t,-t,u,-u}}); } } }
  vector<double> sp(L.size(),-1); vector<Ostatok> keep(ac>6?L.size():0); atomic<int> nx{0}; vector<thread> th;
  // With m given only the best sets matter. The sets of a board are nearly the same, so every one starts from the solution of the best set with the same p (or the nearest p), and it is given up as soon as its number of
  // solutions is known to stay CUT (natural logarithm) below the best: the dual value only falls. Board 1429: spans 108, 152, 174, 184 go with 786, 772, 768, 763.
  const double CUT=getenv("CUT")?atof(getenv("CUT")):ac>6?40:1e9; mutex gm; struct Near{ int p; double n; vector<double> lu,lv,lm; }; vector<Near> G; atomic<double> top{-1e9}; if(CUT<1e8){ mt19937 g(1); shuffle(L.begin(),L.end(),g); }
  for(int w=0;w<NT;w++)th.emplace_back([&]{ for(int i;(i=nx++)<(int)L.size();){ const int p=L[i].p,q=k-p-th3; vector<int> U,V,cap(k+1,2); Ostatok o; for(int j=1;j<=p;j++)U.push_back(2*j);for(int j=1;j<=q;j++)U.push_back(2*j-1);for(int j=1;j<p+th3;j++)V.push_back(2*j);for(int j=1;j<q+th3;j++)V.push_back(2*j-1); if(th3){U.push_back(L[i].e[0]);V.push_back(L[i].e[2]);} o.tv.assign(V.size(),1.);if(!th3)for(ll x:L[i].e){V.push_back(llabs(x));o.tv.push_back(.5);}
    if(em){U.push_back(0);V.push_back(0);o.tu.assign(U.size(),1.);o.tu.back()=.5;o.tv.push_back(.5);cap[0]=1;o.zero=true;}
    Ostatok from; bool warm=false; if(CUT<1e8){ lock_guard<mutex> q(gm); const Near*b=nullptr; for(auto&z:G)if(!b||abs(z.p-p)<abs(b->p-p)||(abs(z.p-p)==abs(b->p-p)&&z.n>b->n))b=&z; if(b&&abs(b->p-p)<=1){ warm=true; from.lu=b->lu;from.lv=b->lv;from.lm=b->lm; } }
    if(o.solve(k,U,V,cap,warm?&from:nullptr,[](int,int){return true;},1e-6,CUT<1e8?(warm?16:30):60,max(-50.,top-CUT)))sp[i]=*max_element(o.lm.begin()+!em,o.lm.end())-*min_element(o.lm.begin()+!em,o.lm.end()); if(!keep.empty()&&sp[i]>=0){keep[i].lu=o.lu;keep[i].lv=o.lv;keep[i].lm=o.lm;}
    if(CUT<1e8&&sp[i]>=0){ lock_guard<mutex> q(gm); if(o.lnN>top)top=o.lnN; Near z{p,o.lnN,o.lu,o.lv,o.lm}; auto fill=[&](vector<double>&a,const vector<int>&Z){ a.resize(2*k+1,0.); vector<char> in(2*k+1,0); for(int x:Z)in[x]=1; for(int x=0;x<=2*k;x++)if(!in[x])for(int d=2;d<=2*k;d+=2){ if(x-d>=0&&in[x-d]){a[x]=a[x-d];break;} if(x+d<=2*k&&in[x+d]){a[x]=a[x+d];break;} } }; fill(z.lu,U);fill(z.lv,V);      // a label the next set has and this one has not: the value of its neighbour
      bool put=false; for(auto&y:G)if(y.p==p){ if(z.n>y.n)y=z; put=true; } if(!put)G.push_back(z); } } }); for(auto&t:th)t.join();
  if(ac>6){ vector<int> o;for(size_t i=0;i<L.size();i++)if(sp[i]>=0)o.push_back(i);sort(o.begin(),o.end(),[&](int a,int b){return sp[a]<sp[b];}); set<array<ll,4>> had; int left=atoi(av[6]);
    for(int i:o){ auto e=L[i].e;for(ll&x:e)x=llabs(x);sort(e.begin(),e.end());if(!had.insert(e).second)continue;if(sp[i]>400)break;if(!left--)break; auto&K=keep[i];K.lu.resize(2*k+1);K.lv.resize(2*k+1);printf("%.1f %d %lld %lld %lld %lld\n",sp[i],L[i].p,L[i].e[0],L[i].e[1],L[i].e[2],L[i].e[3]);for(auto*v:{&K.lu,&K.lv,&K.lm})for(double x:*v)printf("%.2f ",x);puts(""); } return 0; }
  for(size_t i=0;i<L.size();i++)if(sp[i]>=0)printf("%.1f %d %lld %lld %lld %lld\n",sp[i],L[i].p,L[i].e[0],L[i].e[1],L[i].e[2],L[i].e[3]); }

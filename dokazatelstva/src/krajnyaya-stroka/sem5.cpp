// К krajnyaya-stroka.md, раздел 5: 7г с дырами и линиями ниже (третья программа). ./sem5 k d h i m0 [odno=1]
// Печатает наименьший X, при котором есть набор хвостов, и размах 2dX-1. odno=1: в m(q) только k/q+const.
#include <bits/stdc++.h>
using namespace std; typedef double D; const D EPS=1e-9;
int d,h,i_,m0,odno; D k; int n2; int Lam; D Sig; vector<int> dq; map<int,D> M; long long uz;
D mq(int q){ D a=4*k/q+1,b=(2*k+2)/q+2,c= q%2? k/q+9*q+2-6.5/q : k/q+6.5*q+7-14.0/q; D r=c; if(!odno){ r=min(a,min(b,c)); if(3*q*q+19>k) r=min(a,a);} return r+1.5*i_; }
bool hvat(const vector<D>&N,D X){ for(D x:N) if(x<X-EPS) return false; for(int q:dq){ D s=0; for(int u=0;u<q;u++){ D t=0; for(int z=u;z<n2;z+=q) t+=N[z]; s+=min(t,M[q]); } if(s+Lam<Sig-EPS) return false; } return true; }
// есть ли допустимый набор с потолками N, все >= X
set<vector<int>> bylo;
bool mozhno(vector<D> N,D X){ { vector<int> key; for(D x:N) key.push_back((int)lround(x*1000)); if(!bylo.insert(key).second) return false; } uz++; if(uz>50000000) { puts("dolgo"); exit(1);} if(!hvat(N,X)) return false;
  // выбираем нарушение с наименьшим числом живых ветвей
  int best=99; vector<pair<int,D>> bv;
  for(int ka=0;ka<n2;ka++){ if(!(ka+n2*N[ka]<2*k-1-EPS)) continue; D x=N[ka];
    for(int s=0;s<n2;s++){ int t=((ka-s)%n2+n2)%n2, mu=((s-t)%n2+n2)%n2; int w1=(s+t-ka)/n2, w2=(mu-s+t)/n2; bool res=(t==0||t==d); int P=res?Lam+h+1:Lam+1;
      vector<pair<int,D>> v; D g1=P+x-w1,g2=2*P+x-w1-w2,g3=Lam+2*(Lam+h)+1;
      if(N[s]<=g1+EPS||N[mu]<=g2+EPS||(!res&&N[t]<=g3+EPS)) continue;
      v.push_back({s,g1}); v.push_back({mu,g2}); if(!res) v.push_back({t,g3});
      vector<pair<int,D>> zh; for(auto&p:v){ auto N2=N; N2[p.first]=p.second; if(hvat(N2,X)) zh.push_back(p); }
      if((int)zh.size()<best){ best=zh.size(); bv=zh; if(!best) return false; } } }
  if(best==99) return true; 
  for(auto&p:bv){ auto N2=N; N2[p.first]=p.second; if(mozhno(N2,X)) return true; } return false; }
int main(int c,char**v){ k=atof(v[1]); d=atoi(v[2]); h=atoi(v[3]); i_=atoi(v[4]); m0=atoi(v[5]); odno=c>6?atoi(v[6]):0; n2=2*d; Lam=8+2*i_;
  Sig=k-4.5-1.5*i_-(1+h)*(18+4*i_+2*m0)-d; for(int q=2;q<=n2;q++) if(n2%q==0){ dq.push_back(q); M[q]=mq(q);} 
  int X0=c>7?atoi(v[7]):0;
  for(int X=X0;X<=(getenv("XM")?atoi(getenv("XM")):1000000);X++){ if(getenv("XM")) printf("%d(%lld) ",X,uz),fflush(stdout); bool ok=false; for(int ka=0;ka<n2&&!ok;ka++){ bylo.clear(); vector<D> N(n2,M[n2]+Lam); N[ka]=min(N[ka],(D)X); ok=mozhno(N,X);} if(ok){ printf("k=%g d=%d h=%d i=%d m0=%d odno=%d: X=%d razmah %d uzlov %lld\n",k,d,h,i_,m0,odno,X,n2*X-1,uz); fflush(stdout); break; } } }

// К krajnyaya-stroka.md, теорема 20: перебор хвостов из теоремы 7г с дырами и линиями ниже (первая программа, автор теоремы). Точные целые числа, масштаб SC.
// Запуск: ./hv k1 k2 d h i m0 1   (1: в m(q) только число k/q+const)
// hv k1 k2 d h i m0 [odno] [popravka Sigma] [Xmax]
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<ll,12> A;
const ll SC=240; ll k; int d,h,i0,m0,D; bool odno; double dS;
ll mq(int q){ // масштаб SC, без 1,5i
  ll r; if(q%2==0) r=SC*(k-14)/q+SC*13*q/2+SC*7; else r=SC*(2*k-13)/(2*q)+SC*9*q+SC*2;
  if(!odno){ r=min(r,SC*4*k/q+SC); r=min(r,SC*(2*k+2)/q+2*SC);} return r;}
ll Lam,Sig; vector<int> qs; ll M[32]; ll X; ll uzly;
set<A> vid;
bool hvat(const A&N){ for(int q:qs){ ll s=Lam*SC; for(int u=0;u<q;u++){ ll t=0; for(int s1=u;s1<D;s1+=q)t+=N[s1]; s+=min(t,M[q]);} if(s<Sig) return false;} return true;}
bool zhiv(A N){ // есть ли выживший лист
  for(int s=0;s<D;s++) if(N[s]<X*SC) return false;
  if(!hvat(N)) return false;
  if(!vid.insert(N).second) return false;
  uzly++;
  // нарушенная тройка с наименьшим числом живых ветвей
  int best=99; vector<pair<int,ll>> bv;
  for(int ka=0;ka<D;ka++){ if(!(ka*SC+D*N[ka]<(2*k-1)*SC)) continue;
    for(int s=0;s<D;s++){ int t=((ka-s)%D+D)%D, r=((s-t)%D+D)%D; int w1=(s+t-ka)/D,w2=(r-s+t)/D;
      bool resh=(t==0||t==d); ll P=Lam+1+(resh?h:0);
      ll g1=(P-w1)*SC+N[ka], g2=(2*P-w1-w2)*SC+N[ka], g3=(Lam+2*(Lam+h)+1)*SC;
      if(N[s]<=g1||N[r]<=g2||(!resh&&N[t]<=g3)) continue;
      vector<pair<int,ll>> v={{s,g1},{r,g2}}; if(!resh) v.push_back({t,g3});
      vector<pair<int,ll>> z; for(auto&p:v){A B=N;B[p.first]=p.second; if(p.second>=X*SC&&hvat(B)) z.push_back(p);}
      if((int)z.size()<best){best=z.size();bv=z;} if(best==0) return false; } }
  if(best==99) return true;
  for(auto&p:bv){A B=N;B[p.first]=p.second; if(zhiv(B)) return true;}
  return false;}
int main(int c,char**v){ ll k1=atoll(v[1]),k2=atoll(v[2]); d=atoi(v[3]);h=atoi(v[4]);i0=atoi(v[5]);m0=atoi(v[6]); odno=c>7&&atoi(v[7]); dS=c>8?atof(v[8]):0; D=2*d;
  ll Xs=c>9?atoll(v[9]):0;
  for(int q=2;q<=D;q++) if(D%q==0) qs.push_back(q);
  for(k=k1;k<=k2;k++){ Lam=8+2*i0; for(int q:qs) M[q]=mq(q)+SC*3*i0/2;
    Sig=SC*k-SC*9/2-SC*3*i0/2-SC*((1+h)*(18+4*i0+2*m0)+d)-(ll)(dS*SC);
    uzly=0; for(X=Xs;;X++){ bool e=false; for(int ka=0;ka<D&&!e;ka++){ vid.clear(); A N; N.fill(0); for(int s=0;s<D;s++)N[s]=M[D]+Lam*SC; if(X*SC>N[0]) {e=true;break;} N[ka]=X*SC; if(zhiv(N)) e=true;} if(e)break; }
    printf("k=%lld d=%d h=%d i=%d m0=%d odno=%d dS=%g: X=%lld, do -%lld, uzlov %lld\n",k,d,h,i0,m0,odno,dS,X,D*X-1,uzly); fflush(stdout);} }

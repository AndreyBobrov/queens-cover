// Отдельный код для проверки закрытий (PROV=1): цена пары, поле цепочки, сама цепочка, правило П, края. Формулы набраны заново по тексту, ничего из cena_m.h и pravilo_p.h не берётся.
#pragma once
#include "kraj83.h"
#include <map>
#include <tuple>
#include <functional>
// Лемма 2, записана для СУММЫ минусов и плюсов, потом пополам. a < b полные номера, d расстояние, sgv = sigma' пары.
double cenaProv(double k,int l,int sg,int a,int b,int d,int sgv){ if(d<1)return 1e18; typedef long double D; const D K=k,n=4*K+1; const int R=a==0?l:2*a+sg; const D klassov=min<D>(2*b+sgv,2.0L*d); static const int gm=getenv("GAMMA")?atoi(getenv("GAMMA")):107; const bool granica=(D)d*10000<=gm*n, nepusto=3.0L*d*d+19<=K;
 D mest=(4*K+d)/d; if(granica||nepusto)mest=min(mest,(2*K+2+2*d)/d); if(nepusto&&d>1){ D m3= d%2==0? (K-14)/d+6.5L*d+7 : (K-6.5L)/d+9*d+2; mest=min(mest,m3); } D dva=klassov*mest+2*l;
 if(granica){ const D kappa=4+10.0L/d,V=2*d+a+2,osn=(K+2)/d+2,vx=1+R/2.0L; dva=min(dva,klassov*(osn+4.5L*kappa)+V*max<D>(6,vx)+2*l+2); const D sd=d*(2+4.0L/d)+1,sy=d*(2+2.0L/d)+a,sx=d*(2+2.0L/d); dva=min(dva,klassov*osn+3.5L*sd+3.5L*sd+6*sy+vx*sx+2*l+2); } return (double)(dva/2); }
double maxProv(double k,int l,int sg,int a,int b,int lo,int hi,int sgv){ static map<tuple<int,int,int,int,int>,double> pam; auto key=make_tuple(a,b,lo,hi,sgv); auto it=pam.find(key); if(it!=pam.end())return it->second; double m=0; const int ver=hi<0?max(lo,(int)(4*k)):hi; for(int d=lo;d<=ver;d++)m=max(m,cenaProv(k,l,sg,a,b,d,sgv)); return pam[key]=m; }
// Поле: при x от a1+M до a2-t_j-M каждая платная клетка x+X обязана попасть в [a1, a2].
bool provPole(const vector<pair<int,int>>&kl,int sdvig,int tj,int M){ for(auto&a:kl){ const int X=a.first+sdvig; if(X+M<0||X-tj-M>0)return false; } return true; }
// Правило П: перебор s, всё через число кусков.
bool provP(double k,int l,int sg,int np,int nj,int q,int i,int mu,int F){ typedef long double D; if(3.0L*q*q+19>k||i<1)return false; const int N=np+nj+sg,R=np?2*np+sg:l; if(q*i<=N)return false; D m=4*(D)k/q+1; if(q>=2){ m=min(m,(2*(D)k+2)/q+2); m=min(m,q%2==0?((D)k-14)/q+6.5L*q+7:((D)k-6.5L)/q+9*q+2); } m+=1.5L*np;
 for(int s=0;s*i<=N&&s<q;s++){ D raz=k-4.5L-1.5L*np-2*mu; if(s)raz-=s*m+R; if(raz<=0)return false; D dlina=2*i-1; if(q==1)dlina=min<D>(dlina,i+N); else dlina=min(dlina,i+(m+R)*(N-s*i)/raz); if((D)F+q>=s+raz/dlina)return false; } return true; }
// Проверка цепочки отдельным выводом (из test_vyvod81.cpp): равенство (Ц) разрешено только в оплаченных клетках, неравенство (Ц') во всех клетках известных строк; из посылок обязано следовать противоречие, сумма R по клеткам обязана равняться цене.
#include <map>
#include <set>
#include <array>
#include <vector>
#include <deque>
using namespace std;
// посылки: {вид*2+значение, место}; вид 0 разность (место X-y), 1 сумма (X+y); 4 столбец занят, 5 столбец свободен
bool provCep(const vector<array<int,2>>&fs,const int*t,int n,const int*R,const vector<pair<int,int>>&kl,int cena){ set<pair<int,int>> pl; int s=0; for(auto&a:kl)if(pl.insert(a).second)s+=R[a.second]; if(s!=cena)return false;
 map<pair<int,int>,int> z; deque<array<int,3>> och; bool pr=false; auto st=[&](int v,int x,int b){ auto it=z.find({v,x}); if(it==z.end()){ z[{v,x}]=b; och.push_back({v,x,b}); } else if(it->second!=b)pr=true; }; auto g=[&](int v,int x){ auto it=z.find({v,x}); return it==z.end()?-1:it->second; };
 for(auto&f:fs){ if(f[0]<4)st(f[0]/2,f[1],f[0]%2); else st(2,f[1],f[0]==5); } int dal=0; for(auto&a:kl)dal=max(dal,abs(a.first)); dal+=2*t[n-1]+2;
 while(!och.empty()&&!pr){ auto f=och.front(); och.pop_front(); for(int i=0;i<n&&!pr;i++){ int y=t[i],X=f[0]==0?f[1]+y:f[0]==1?f[1]-y:f[1]; if(abs(X)>dal)continue; int d=g(0,X-y),a=g(1,X+y),c=g(2,X);
   if(c==1&&d==0)st(1,X+y,1); if(c==1&&a==0)st(0,X-y,1); if(d==0&&a==0)st(2,X,0);
   if(pl.count({X,i})){ d=g(0,X-y);a=g(1,X+y);c=g(2,X); if(d==1){st(1,X+y,0);st(2,X,1);} if(a==1){st(0,X-y,0);st(2,X,1);} if(c==0){st(0,X-y,0);st(1,X+y,0);} } } }
 return pr; }
// Проверка закрытий по леммам о крае отдельным кодом: по основанию (правило, строка, шаг, j, B, i) всё считается заново прямо по формулировкам, простыми циклами и в long double.
#include <set>
bool provKraj(double k_,int l,int sg,int n0,int A,const int*t,const int*nm,int n,const Sert&c){ typedef long double D; const D k=k_; set<int> T(t,t+n); auto nizhe=[&](int a){return n0+nm[a];}; auto poteri=[&](int a){int p=nizhe(a); return p==0?l:2*p+sg;};
 if(c.pr==16){ const int b=c.B,q=c.q; if(b<0||b>=n||q<2||c.i<1||3.0L*q*q+19>k)return false; const int ib=nizhe(b),Rb=poteri(b); int e=0; for(int a=1;a<=c.i;a++)e+=T.count(t[b]+a*q);
  set<int> nado; int Hm=0,dm=0; for(int u=0;u<n;u++){ const int s=t[u]-t[b],H=Rb+poteri(u)+abs(s); if(s%q==0||H>c.d)continue; bool kr=true; for(int h0=0;h0<=H&&kr;h0++)for(int h1=0;h0+h1<=H;h1++)if(k-52-20.0L*h0-2.0L*((1.0L+h1)*(18+8.0L*h0)+1)-3.0L*h0<160)kr=false; if(!kr)continue; nado.insert(((s%q)+q)%q); Hm=max(Hm,H); dm=max(dm,abs(s)); }
  // достаточно ли x-1 классов? перебор множеств остатков с нулём по возрастанию: если годится, то плохих может быть меньше, чем сказано правилом
  const int mozhno=Rb/(2*max(e,1)); if(!e||nado.empty())return false; vector<int> X{0}; function<bool(int)> est=[&](int s0){ bool ok=true; for(int s:nado){ bool f=false; for(int a:X)for(int c2:X)if((a+s)%q==c2)f=true; if(!f){ok=false;break;} } if(ok)return true; if((int)X.size()>=mozhno)return false; for(int a=s0;a<q;a++){ X.push_back(a); if(est(a+1))return true; X.pop_back(); } return false; }; if(mozhno>=1&&est(1))return false;
  const D Kq=q%2?k/q+9.0L*q+2-6.5L/q:k/q+6.5L*q+7-14.0L/q; const D korotk=(4.0L*c.i-1)*c.F+(4.0L*c.i-2)*q+t[b]+2.0L*c.z; const D vKl=k-4.5L-1.5L*ib-Rb-(q-1)*(Kq+1.5L*ib)-korotk; return q*(vKl-2)>=21+11.0L*Hm+dm-1e-6L; }
 if(c.pr==8){ const int b=c.B,s=c.i,q=c.q; if(b<0||b>=n||s<1||q<1||!T.count(t[b]+s*q))return false; const int ib=nizhe(b),Rb=poteri(b),us=ib-1+sg; if(ib<1||(A+t[b]-1)/q<(us+2)*s)return false; D v=4*k/q+1; if(3.0L*q*q+19<=k){ v=min(v,(2*k+2)/q+2); v=min(v,q%2?k/q+9.0L*q+2-6.5L/q:k/q+6.5L*q+7-14.0L/q); } const D ost=k-4.5L-1.5L*ib-Rb-us-1-((4.0L*s-1)*c.F+(4.0L*s-2)*q+t[b]+2.0L*c.z); int w=0; while(w<q&&w*(v+1.5L*ib)<ost-1e-7L)w++; return 2*w*s>Rb; } // сама цена F и размах z: цепочку проверяет test_vyvod83
 if(c.f<0||c.f>=n||c.d<1)return false; const int f=t[c.f],d=c.d,q=2*d; if(!T.count(f+d)||!T.count(f+2*d))return false; int f1=-1; for(int a=0;a<n;a++)if(t[a]==f+d)f1=a; const int Rf=poteri(c.f),ell=Rf+poteri(f1),i=nizhe(c.f); const bool usl=12.0L*d*d+19<=k;
 auto cN=[&](int N){ int s=0; for(int j=2;j<=N+1;j++)s+=T.count(f+j*d); return s; }; auto ro=[&](int Nm){ D r=0; for(int N=1;N<=Nm;N++)r=max(r,(D)N/cN(N)); return r; };
 auto Kq=[&](){ return k/q+6.5L*q+7-14.0L/q; }; auto mq=[&](){ D v=4*k/q+1; if(usl){ v=min(v,(2*k+2)/q+2); v=min(v,Kq()); } return v; };
 auto klassov=[&](D mest,D vKlasse){ int w=0; while(w<q&&w*vKlasse<mest-1e-7L)w++; return w; }; // наименьшее число классов, куда помещаются mest мест (не больше q)
 if(c.pr==1||c.pr==2){ int e=0,r=0; if(c.jm<2||!T.count(f+c.jm*d))return false; for(int j=2;j<=c.jm;j++)if(T.count(f+j*d)){r++; if(j%2==0)e++;} const D kor=ro(2*c.jm-1)*ell+d;
  if(c.pr==1){ if(!usl||!(4*e>Rf||4*r>ell))return false; for(int h0=0;h0<=ell;h0++)for(int h1=0;h0+h1<=ell;h1++)if(k-52-20.0L*h0-2.0L*((1.0L+h1)*(18+8.0L*h0)+1)-3.0L*h0<160)return false; D vKl=Kq()+1.5L*i; return q*(k-4.5L-1.5L*i-(q-1)*vKl-Rf-kor)>=21+11.0L*ell+q-1e-6L; }
  const int y=A+f; if(i<1)return false; const int us=i-1+sg,mest=(y-1)/q; if(mest<1)return false; int gt=0; while((gt+1)*mest<=us)gt++; const int W=klassov(k-4.5L-1.5L*i-Rf-us-1-kor,mq()+1.5L*i)-gt; return W>0&&(2*W*e>Rf||2*W*r>ell); }
 if(c.pr==4){ const int b=c.B,s=c.i; if(b<0||b>=n||s<1||!T.count(t[b]+s*q))return false; const int ib=nizhe(b),Rb=poteri(b),y=A+t[b]; if(ib<1)return false; const int us=ib-1+sg; if((y-1)/q<(us+2)*s)return false; const D kor=ro(4*s)*ell+d+fabsl((D)t[b]-f)+4.0L*s*q; const int W=klassov(k-4.5L-1.5L*ib-Rb-us-1-kor,mq()+1.5L*ib); return 2*W*s>Rb; }
 return false; }

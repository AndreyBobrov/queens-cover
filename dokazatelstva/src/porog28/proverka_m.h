// Отдельный код для проверки закрытий (PROV=1): цена пары, поле цепочки, сама цепочка, правило П, края. Формулы набраны заново по тексту, ничего из cena_m.h и pravilo_p.h не берётся.
#pragma once
#include "kraj_n.h"
#include <map>
#include <tuple>
#include <functional>
// Лемма 2, записана для СУММЫ минусов и плюсов, потом пополам. a < b полные номера, d расстояние, sgv = sigma' пары.
// g(N,x) = min(f, f5), леммы 3 и 4 из ITOG6.md, записаны через k и d; наибольшее прямым перебором всех N1, N2, x1, x2.
long double f4P(long double k,int N,int x,int p,int d){ if(N==0)return 0; typedef long double D; static const int c4=getenv("CH4")?atoi(getenv("CH4")):2; const int I=N-x>=1?N-x:1; const D a=(2.0L*d+2)/d,b=(2.0L*d+4)/d,obsh=2.5L+2.5L*b*(d-N)+1.5L*a*(d-N)+1.5L*p,op=a*N*(d-I)/I; const D f=N*(k+1)/d+3.5L*N+obsh+op,g=N*k/d+(1.5L+a+b)*N+obsh+op/2; return c4>1?min(f,g):f; }
long double summa4(double k,int p,int R,int d,int J){ static map<tuple<int,int,int,int>,long double> pam; J=min(J,2*d); auto key=make_tuple(p,R,d,J); auto it=pam.find(key); if(it!=pam.end())return it->second; static map<tuple<int,int,int>,vector<long double>> lu; auto&L=lu[make_tuple(p,R,d)]; if(L.empty()){ L.assign((d+1)*(R+1),0); for(int N=0;N<=d;N++)for(int x=0;x<=R;x++)L[N*(R+1)+x]=f4P(k,N,x,p,d); } long double m=0; for(int a=0;a<=d&&a<=J;a++)for(int b=0;b<=d&&a+b<=J;b++)for(int x=0;x<=R;x++)m=max(m,L[a*(R+1)+x]+L[b*(R+1)+R-x]); return pam[key]=m; }
bool vtorP(double k,long long q){ return k>=587&&q*1000<=39*(4*k+1); } // размеры классов точные
static int SN_PROV=0,N0_PROV=-1; // лемма 15: у нижней строки скопления (номер N0_PROV) sigma случая вместо 8
double cenaKl(double k,int l,int sg,int a,int d,long double vseh){ if(d<1)return 1e18; typedef long double D; const D K=k,n=4*K+1; const int R=a==0?l:2*a+sg; const D klassov=min<D>(vseh,2.0L*d);
 static const int c4=getenv("CH4")?atoi(getenv("CH4")):2;
 const bool granica=vtorP(k,d), nepusto=3.0L*d*d+19<=K; D mest=(4*K+d)/d; if(granica||nepusto)mest=min(mest,(2*K+2+2*d)/d); if(nepusto&&d>1){ D m3= d%2==0? (K-14)/d+6.5L*d+7 : (K-6.5L)/d+9*d+2; mest=min(mest,m3); }
 D dva=klassov*mest+2*l;
 if(granica){ const D kappa=4+10.0L/d,V=2*d+a+2,osn=(K+2)/d+2,vx=1+R/2.0L; dva=min(dva,klassov*(osn+4.5L*kappa)+V*max<D>(6,vx)+2*l+2); const D sd=d*(2+4.0L/d)+1,sy=d*(2+2.0L/d)+a,sx=d*(2+2.0L/d); dva=min(dva,klassov*osn+3.5L*sd+3.5L*sd+6*sy+vx*sx+2*l+2); if(c4&&min((int)vseh,2*d)<=150)dva=min(dva,summa4(k,a,R,d,(int)vseh)); } return (double)(dva/2); }
double cenaProv(double k,int l,int sg,int a,int b,int d,int sgv){ return cenaKl(k,l,sg,a,d,2*b+sgv); }
// Промежуток: строка a (номер) на высоте не меньше y. Классов (минусы и плюсы вместе) не больше потерь строки и числа классов, которым хватает занятых диагоналей у боковых сторон: в каждом не меньше e мест первых y столбцов. Сами эти диагонали прибавляются.
double promProv(double k,int l,int sg,int a,int y,int d){ if(a<1||d<1||d>y)return 1e18; const int R=2*a+sg,bok=2*a+sg; int e=0; while((e+1)*d<=y)e++; int polnyh=0; while((polnyh+1)*e<=bok)polnyh++; return cenaKl(k,l,sg,a,d,R+polnyh)+bok/2.0; }
double maxProv(double k,int l,int sg,int a,int b,int lo,int hi,int sgv){ static map<tuple<int,int,int,int,int>,double> pam; auto key=make_tuple(a,b,lo,hi,sgv); auto it=pam.find(key); if(it!=pam.end())return it->second; double m=0; const int ver=hi<0?max(lo,(int)(4*k)):hi; for(int d=lo;d<=ver;d++)m=max(m,cenaProv(k,l,sg,a,b,d,sgv)); return pam[key]=m; }
// Поля: каждая платная клетка x+X стоит от x-L до x+P.
bool provPole(const vector<pair<int,int>>&kl,int sdvig,int L,int P){ for(auto&a:kl){ const int X=a.first+sdvig; if(X<-L||X>P)return false; } return true; }
// Правило П: перебор s, всё через число кусков.
bool provP(double k,int l,int sg,int np,int nj,int q,int i,int okno,int F){ typedef long double D; if(!vtorP(k,q)||i<1)return false; const int N=np+nj+sg,R=np?2*np+(SN_PROV&&np==N0_PROV?SN_PROV:sg):l; if(q*i<=N)return false; D m=4*(D)k/q+1; if(q>=2){ m=min(m,(2*(D)k+2)/q+2); if(3LL*q*q+19<=k)m=min(m,q%2==0?((D)k-14)/q+6.5L*q+7:((D)k-6.5L)/q+9*q+2); } m+=1.5L*np;
 for(int s=0;s*i<=N&&s<q;s++){ D raz=k-4.5L-1.5L*np-okno; if(s)raz-=s*m+R; if(raz<=0)return false; D dlina=2*i-1; if(q==1)dlina=min<D>(dlina,i+N); else dlina=min(dlina,i+(m+R)*(N-s*i)/raz); if((D)F+q>=s+raz/dlina)return false; } return true; }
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
// Лемма 5: разностей строки в N классах. Три числа отдельно, с общими суммами отклонений.
long double Fprov(long double k,int q,int N,int i,int R){ if(N==0)return 0; typedef long double D; const D al=2+2.0L/q,be=2+4.0L/q; D odin=(2*k+2+2*q)/q; if(q>1&&3LL*q*q+19<=k)odin=min(odin,q%2?(k-6.5L)/q+9*q+2:(k-14)/q+6.5L*q+7); odin=min(odin,(4*k+q)/q); D sd=1+(q-N)*be,sy=(q-N)*al+i,sx=(q-1)*al; return min({N*(odin+1.5L*i)+R, N*(k+1)/q+3.5L*N+2.5L*sd+1.5L*sy+N*sx, N*k/q+N*(1.5L+al+be)+2.5L*sd+1.5L*sy+N*sx/2}); }
bool KrProv(long double k,int H){ if(H<=8)return k>=587; for(int h0=0;h0<=H;h0++)for(int h1=0;h0+h1<=H;h1++)if(k-52-20.0L*h0-2.0L*((1.0L+h1)*(18+8.0L*h0)+1)-3.0L*h0<160)return false; return true; }
// Можно ли обойтись max_ плохими классами: множество остатков не больше чем из max_, в разностях которого есть все нужные?
bool hvatit(int q,const set<int>&nado,int max_){ if(nado.empty())return true; if(max_<2)return false; if(max_==2){ int a=*nado.begin(); for(int s:nado)if((s-a)%q&&(s+a)%q)return false; return true; } vector<int> X{0}; function<bool(int)> est=[&](int s0){ bool ok=true; for(int s:nado){ bool f=false; for(int a:X)for(int b:X)f|=(a+s)%q==b; if(!f){ok=false;break;} } if(ok)return true; if((int)X.size()>=max_)return false; for(int a=s0;a<q;a++){ X.push_back(a); if(est(a+1))return true; X.pop_back(); } return false; }; return est(1); }
// Лемма 6 с уточнением (лемма 16 в porog4.md), прямым перебором, без готовой формулы для H: сколько занятых столбцов может стоять у края, если никакие два плохих класса не отличаются на b-a.
// Множество плохих классов X из 0, 1 или 2 остатков (больше классов отнимают больше потерь, а новых видов столбцов не дают). Плохой класс уже взял потери: naB на строке f, а если платят f и f+d, то на них вместе naDvuh, из них на f не меньше naB, остальное делится как угодно.
// Столбец класса c (по месту на строке a) платит строке a, если c не плохой, и строке b, если не плохой c-(b-a). Перебираем, сколько столбцов платит обеим; остальные потери тратят столбцы, которые платят одной. Столбцы, у которых место на одной из строк левее a1, считаем поштучно и без платы; столбец 0 это a1, он свободен.
int stolbtsov(int ta,int tb,int f,int q,int Ra,int Rb,int gde_f,bool para_fd,int naB,int naDvuh){ const int s=(((tb-ta)%q)+q)%q; int luch=0;
 for(int x1=-1;x1<q;x1++)for(int x2=-1;x2<max(x1,0);x2++){ if(x1<0&&x2>=0)continue; vector<char> pl(q,0); int skolko=0; if(x1>=0){pl[x1]=1;skolko++;} if(x2>=0){pl[x2]=1;skolko++;} bool sosedi=false; for(int c=0;c<q;c++)sosedi|=pl[c]&&pl[((c-s)%q+q)%q]; if(sosedi)continue;
  bool est_a=false,est_b=false,est_ab=false; for(int c=0;c<q;c++){ const bool A=!pl[c],B=!pl[((c-s)%q+q)%q]; if(A&&B)est_ab=true; else if(A)est_a=true; else if(B)est_b=true; }
  const int vsego=skolko*(para_fd?max(naB,naDvuh):naB); for(int na_f=para_fd?skolko*naB:vsego;na_f<=vsego;na_f++){ int A=Ra,B=Rb; if(gde_f==1){A-=na_f; if(para_fd)B-=vsego-na_f;} else if(gde_f==2){B-=na_f; if(para_fd)A-=vsego-na_f;} if(A<0||B<0)continue; // столько потерь у строки нет: такого X не бывает
   for(int ab=0;ab<=min(A,B);ab++){ if(ab&&!est_ab)break; const int n=ab+(est_a?A-ab:0)+(est_b?B-ab:0); luch=max(luch,n); } } }
 for(int x=1;x<max(ta,tb)-f;x++)if(x+f-ta<0||x+f-tb<0)luch++; return luch; }
bool provKraj(double k_,int l,int sg,int n0,int A,const int*t,const int*nm,int n,const Sert&c){ typedef long double D; const D k=k_; static const int xp=getenv("XPER")?atoi(getenv("XPER")):99; set<int> T(t,t+n); auto nizhe=[&](int a){return n0+nm[a];}; auto poteri=[&](int a){int p=nizhe(a); return p==0?l:2*p+(SN_PROV&&a==0?SN_PROV:sg);};
 // лемма 6: какие разности остатков обязаны быть у плохих классов (f высота строки, где считаем куски; Hm предел)
 auto pary=[&](int pf,int q,D h,int Hm,int naB,int pd,int naDvuh){ const int f=t[pf]; set<int> nado; for(int a=0;a<n;a++)for(int b=0;b<n;b++){ if(t[b]<=t[a]||(t[b]-t[a])%q==0)continue; static const int ut=getenv("UTOCH")?atoi(getenv("UTOCH")):2; const int H=ut>=2?stolbtsov(t[a],t[b],f,q,poteri(a),poteri(b),a==pf?1:b==pf?2:0,min(a,b)==pf&&max(a,b)==pd,naB,naDvuh):poteri(a)+poteri(b)+max(0,max(t[a],t[b])-f-(ut?1:0)); if(H>Hm||!KrProv(k,H))continue; if(q*(h-1)<21+11.0L*H-1e-6L+(f>t[a]?f-t[a]:0))continue; nado.insert((t[b]-t[a])%q); } return nado; };
 auto klassov=[&](int q,D nado,int i,int R){ for(int N=0;N<=q;N++)if(Fprov(k,q,N,i,R)>=nado-1e-6L)return N; return q; };
 if(c.pr==16||c.pr==8){ const int b=c.B,q=c.q; if(b<0||b>=n||c.i<1||!vtorP(k_,q)||!T.count(t[b]+c.i*q))return false; const int ib=nizhe(b),Rb=poteri(b); const D okno=t[b]+2*max(0,max(c.L,c.P)),korotk=(4.0L*c.i-1)*c.F+(4.0L*c.i-2)*q+okno;
  if(c.pr==8){ const int us=ib-1+sg; if(ib<1||(A+t[b]-1)/q<(us+2)*c.i)return false; return 2*klassov(q,k-4.5L-1.5L*ib-us-1-korotk,ib,Rb)*c.i>Rb; }
  if(q<2)return false; int e=0; for(int a=1;a<=c.i;a++)e+=T.count(t[b]+a*q); const D h=k-4.5L-1.5L*ib-Fprov(k,q,q-1,ib,Rb)-korotk; if(h<=0||!e)return false; auto nado=pary(b,q,h,c.d,e,-1,0); if(nado.empty())return false; if(xp==2)return 4*e>Rb; return !hvatit(q,nado,Rb/(2*e)); }
 if(c.f<0||c.f>=n||c.d<1)return false; const int f=t[c.f],d=c.d,q=2*d; if(!T.count(f+d)||!T.count(f+2*d)||!vtorP(k_,q))return false; int f1=-1; for(int a=0;a<n;a++)if(t[a]==f+d)f1=a; const int Rf=poteri(c.f),ell=Rf+poteri(f1),i=nizhe(c.f);
 auto cN=[&](int N){ int s=0; for(int j=2;j<=N+1;j++)s+=T.count(f+j*d); return s; }; auto ro=[&](int Nm){ D r=0; for(int N=1;N<=Nm;N++)r=max(r,(D)N/cN(N)); return r; };
 if(c.pr==1||c.pr==2){ int e=0,r=0; if(c.jm<2||!T.count(f+c.jm*d))return false; for(int j=2;j<=c.jm;j++)if(T.count(f+j*d)){r++; if(j%2==0)e++;} const D kor=ro(2*c.jm-1)*ell+d;
  if(c.pr==1){ const D h=k-4.5L-1.5L*i-Fprov(k,q,q-1,i,Rf)-kor; if(h<=0)return false; auto nado=pary(c.f,q,h,c.B,e,f1,r); if(nado.empty())return false; if(xp==2)return 4*e>Rf||4*r>ell; return !hvatit(q,nado,min(Rf/(2*e),ell/(2*r))) || (e&&!hvatit(q,nado,Rf/(2*e))) || !hvatit(q,nado,ell/(2*r)); }
  const int y=A+f; if(i<1)return false; const int us=i-1+sg,mest=(y-1)/q; if(mest<1)return false; int gt=0; while((gt+1)*mest<=us)gt++; const int w=klassov(q,k-4.5L-1.5L*i-us-1-kor,i,Rf)-gt; return w>0&&(2*w*e>Rf||2*w*r>ell); }
 if(c.pr==4){ const int b=c.B,s=c.i; if(b<0||b>=n||s<1||!T.count(t[b]+s*q))return false; const int ib=nizhe(b),Rb=poteri(b),y=A+t[b]; if(ib<1)return false; const int us=ib-1+sg; if((y-1)/q<(us+2)*s)return false; const D kor=ro(4*s)*ell+d+fabsl((D)t[b]-f)+4.0L*s*q; return 2*klassov(q,k-4.5L-1.5L*ib-us-1-kor,ib,Rb)*s>Rb; }
 return false; }

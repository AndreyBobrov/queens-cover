// Правила Р и Р⁺, ряды диагоналей: dokazatelstva/porog3.md, разделы 4 и 5, леммы 17-21. Написано по тексту, первая программа не читана.
// Строки набора: высота t[], i[] верхняя оценка числа свободных строк ниже, R[] оценка потерь, y[] высота над крайней. Испытание прямым подсчётом рядов: test_ryady.cpp (зовёт эти же функции с настоящими числами полоски).
// RYADY: 0 выключено, 1 правило Р, 2 правило Р⁺, 3 оба. RG: 1 только g = новая строка, 2 ещё старые g, если новая строка помогает источнику или порогу.
// RPOR=порча: 1 без единицы в i0+1, 2 без Rest, 3 при омега = 1 min(x,v) вместо min(x,v+J) (ошибка первой программы), 4 лемма 18 без потерь, 5 лемма 21 без R_g, 6 полные классы забыты, 7 J вдвое меньше, 8 без |B-f| и поля.
#pragma once
#include <vector>
#include <array>
#include <algorithm>
#include <cmath>
#include <cstdlib>
#include "kraj_n.h"
using namespace std;
// основание: vid 1 Р, 2 Р⁺; источник тройка (f, d) или период (per = 1: q, F, L, P на строке 0); строки B, g; порог T: B1 = -1 значит T = 1, иначе порог со строки B1 с наибольшим сдвигом is; b строка леммы 18 (-1: взята первая оценка)
struct SertR{ int vid=0,per=0,q=0,f=0,d=0,F=0,L=0,P=0,B=0,g=0,T=1,B1=-1,is=0,b=-1,J=0; double Sh=0; };
struct ChisloR{ int q,h,Nh,J,KB,y; double Sh; }; // числа правила; KB и y про промежуток под строкой B
// V(x) и V'(x). C2[m], m от 0 до 2q: наибольшее число диагоналей строки B в m классах со знаком.
inline int nodR(int q,int h){ static unsigned char T[400][1800]; if(q>=400||h>=1800||q>255)return __gcd(q,h); auto&a=T[q][h]; if(!a)a=(unsigned char)__gcd(q,h); return a; }
inline void ocenkaVV(const ChisloR&c,int x,const double*C2,double&V,double&V1,int por=0){ const int i0=c.h/c.q,nod=nodR(c.q,c.h),om=c.q/nod,dq=2*c.q; const double rest=por==2?0:c.Nh-(double)x*i0,sh=2*c.Sh; const int v=c.y>=c.q?c.KB/(c.y/c.q):-1; V1=1e18;
 if(om>=2){ const int F0=2*nod*(om/2),e=i0+(por!=1),xx=por==6?0:x,m=min(dq,F0+xx+c.J); V=C2[m]+(dq-m)*(double)e+rest+sh; if(v>=0){ const int m1=min(dq,min(F0+xx,v)+c.J); V1=C2[m1]+v*(double)e+rest+c.KB+sh; } }
 else { const int m=por==6?0:min(dq,x); V=C2[m]+(dq-m+c.J)*(double)i0+(1.0+c.J)*rest+sh; if(v>=0){ const int m1=por==6?0:min({dq,x,v+(por==3?0:c.J)}); V1=C2[m1]+(v+c.J)*(double)i0+(1.0+c.J)*rest+c.KB+sh; } } }
// Правило Р: при каждом x меньшее из V, V' меньше порога
inline bool ryadR(const ChisloR&c,const double*C2,double porog,int por=0){ const int i0=c.h/c.q; if(i0<1)return false; const int xm=min(2*c.q,c.Nh/i0); static int gde=0; /* где не вышло в прошлый раз: сначала туда */ double V,V1; if(gde<=xm){ ocenkaVV(c,gde,C2,V,V1,por); if(min(V,V1)>=porog-1e-6)return false; } for(int a=0;a<=4;a++){ const int x=xm*a/4; ocenkaVV(c,x,C2,V,V1,por); if(min(V,V1)>=porog-1e-6){gde=x;return false;} } for(int x=xm;x>=0;x--){ ocenkaVV(c,x,C2,V,V1,por); if(min(V,V1)>=porog-1e-6){gde=x;return false;} } return true; }
// Правило Р⁺; s0: ближе s0 к столбцу a1 ряды сумм от правого края не подходят
inline double Bu21(const ChisloR&c,int Rg,int por=0){ return (por==5?0:Rg)+c.Nh+2*c.Sh; }
inline int u21(const ChisloR&c,double s0){ return c.h<s0?min(c.h/c.q,(int)floor((s0-c.h)/c.q)):0; }
inline bool ryadRp(const ChisloR&c,int Rg,double s0,const double*C2,double porog,int por=0){ const int u=u21(c,s0); if(u<1)return false; const double Bu=Bu21(c,Rg,por); for(int x=(int)floor(Bu/u+1e-9);x>=0;x--)if(C2[min(2*c.q,2*c.J+(por==6?0:x))]+(Bu-x*(double)u)+2*c.Sh>=porog-1e-6)return false; return true; }
// Лемма 18: мест в M внутренних рядах одного знака строки B, в каждом меньше T мест; b строка не ниже B, над ней известны строки b+qi. Нет таких строк: 1e18.
inline double lemma18(const int*t,int n,const int*R,int q,int B,int b,double M,int T,int por=0){ int c=0,posl=0; double y0=0,y=0; for(int a=b+1;a<n;a++){ const int D=t[a]-t[b]; if(D%q)continue; const int i=D/q; if(!c)y0=2*i-1; else { const int N=min(2*i,T)-1; if(N>=2*posl)y=max(y,(N-y0)/c); } c++; posl=i; } if(!c)return 1e18; if(T-1>=2*posl)y=max(y,(T-1-y0)/c); return min(y0,T-1.0)*M+(por==4?0:y*R[b])+(t[b]-t[B]); }
// Источник (а), тройка f, f+d, f+2d: Sh при пороге T. Источник (б), период: то же; платные клетки стоят от X-(L+tau) до X+(P-tau), где X место на строке B (это поля периода, если за f_омега взять саму строку B), L бывает отрицательным. bl: какая строка леммы 18 дала меньшее.
inline double ShTr(const int*t,int n,const int*R,int f,int d,int ell,int B,int T,int&bl,int por=0){ const int q=2*d; bl=-1; double X=0; if(T>1){ double ro=0; int c=0; for(int a=f+1;a<n;a++){ const int D=t[a]-t[f]; if(D%d||D/d<2)continue; const int j=D/d; if(c&&j-2>=1)ro=max(ro,min(j-2,T-1)/(double)c); c++; } ro=max(ro,(T-1)/(double)c); X=ro*ell; for(int b=B;b<n-1;b++){ const double w=lemma18(t,n,R,q,B,b,ell,T,por); if(w<X){X=w;bl=b;} } } return X+d+(por==8?0:abs(t[B]-t[f]))+(T-1.0)*min(q,max(0,t[B]-t[f])); }
inline double ShPer(const int*t,int n,const int*R,int q,int F,int L,int P,int B,int T,int&bl,int por=0){ bl=-1; double X=0; if(T>1){ X=(T-1.0)*(F+q); for(int b=B;b<n-1;b++){ const double w=lemma18(t,n,R,q,B,b,F+q,T,por); if(w<X){X=w;bl=b;} } } return X+(por==8?0:max(0,L+t[B]-t[0])+max(0,P-(t[B]-t[0]))); }
inline int J1tr(const int*t,int f,int q,int ell,int B){ return 2*(ell+min(q,max(0,t[B]-t[f]))); } // порог T = 1
inline int J1per(int q,int F){ return 2*(F+q); }
// Пороги с известных строк (лемма 17): все пары (T, J), которые не хуже друг друга. Строка B1 = B или другая.
struct PorogR{ int T,J,B1,is; };
struct ParaR{ int b,s,is; }; // s известных строк вида b+qi, наибольшее i равно is
inline void paryQ(const int*t,int n,int q,vector<ParaR>&w){ w.clear(); for(int b=0;b<n-1;b++){ int s=0; for(int a=b+1;a<n;a++)if((t[a]-t[b])%q==0)w.push_back({b,++s,(t[a]-t[b])/q}); } }
inline void porogiB(const int*t,const int*R,int q,int B,const vector<ParaR>&w,vector<PorogR>&v,int Tmax,int por=0){ v.clear(); for(auto&a:w){ const int b=a.b,T=4*a.is+(b==B?0:abs(t[B]-t[b])/q+1); if(T<=Tmax)v.push_back({T,(R[b]/a.s+2*min(q,max(0,t[B]-t[b])))/(por==7?2:1),b,a.is}); }
 if(v.size()>1)sort(v.begin(),v.end(),[](const PorogR&a,const PorogR&b){return a.T!=b.T?a.T<b.T:a.J<b.J;}); int mn=1<<30,z=0; for(auto&p:v)if(p.J<mn){mn=p.J;v[z++]=p;} v.resize(z); }
inline void porogi(const int*t,int n,const int*R,int q,int B,vector<PorogR>&v,int Tmax,int por=0){ static vector<ParaR> w; paryQ(t,n,q,w); porogiB(t,R,q,B,w,v,Tmax,por); }
// C2 по числам C(0..q)
inline void sdelatC2(const double*C,int q,vector<double>&C2){ C2.assign(2*q+1,0); for(int a=0;a<=q;a++)for(int b=a;b<=q;b++)C2[a+b]=max(C2[a+b],C[a]+C[b]); }
struct Ryady{ double k=0; int sg=0; Kraj*K=nullptr; int mask=getenv("RYADY")?atoi(getenv("RYADY")):3,por=getenv("RPOR")?atoi(getenv("RPOR")):0,RG=getenv("RG")?atoi(getenv("RG")):2; long bylo[3]={0},vorota=0,proshli=0,polnye=0; static const int QX=400,IX=160; vector<vector<double>> tab; vector<double> c1; vector<int> chR; signed char nomer[4200];
 void init(double k_,int sg_,Kraj*K_){ k=k_;sg=sg_;K=K_; tab.assign(QX*IX,{}); c1.assign(QX*IX,0); chR.assign(IX,-1); for(auto&a:nomer)a=-1; }
 const double* C2(int q,int i,int R){ if(q>=QX||i>=IX)return nullptr; if(chR[i]<0)chR[i]=R; if(chR[i]!=R)return nullptr; /* потери однозначно даёт номер */ auto&w=tab[q*IX+i]; if(w.empty()){ vector<double> C(q+1,0); for(int a=1;a<=q;a++)C[a]=min(K->F(q,a,i,R),k+4.5+1.5*i); c1[q*IX+i]=C[1]; sdelatC2(C.data(),q,w); } return w.data(); }
 struct Ist{ int q,per,f,d,ell,F,L,P; bool nov; }; struct Kand{ int a,T,J,B1,is; double S0; };
 // per: периоды {q, цена, L, P, новый}; строка 0 набора это строка, на которой период выведен
 bool zakryt(const int*t,int n,const int*i,const int*R,const int*y,const vector<array<int,5>>&per,SertR&S){ if(!mask||n<3)return false; static vector<Ist> ist; ist.clear(); const int h=t[n-1],nv=n-1; for(int a=0;a<n;a++)nomer[t[a]]=(signed char)a;
  for(int p=0;p<n-2;p++)for(int p1=p+1;p1<n-1;p1++){ const int d=t[p1]-t[p]; if(t[p1]+d>h||!K->mozhno(2*d))break; const int p2=nomer[t[p1]+d]; if(p2>=0)ist.push_back({2*d,0,p,d,R[p]+R[p1],0,0,0,p2==nv||(h-t[p])%d==0}); } for(int a=0;a<n;a++)nomer[t[a]]=-1;
  for(auto&a:per)if(K->mozhno(a[0]))ist.push_back({a[0],1,0,0,0,a[1],a[2],a[3],a[4]!=0}); if(ist.empty())return false; stable_sort(ist.begin(),ist.end(),[](const Ist&a,const Ist&b){return a.q<b.q;});
  static vector<PorogR> por_; static vector<ParaR> pq; for(size_t a0=0,a1;a0<ist.size();a0=a1){ const int q=ist[a0].q; bool nov=false; for(a1=a0;a1<ist.size()&&ist[a1].q==q;a1++)nov|=ist[a1].nov; bool est_pq=false;
   for(int B=0;B<n-1;B++){ const bool star=RG>1&&(nov||(h-t[B])%q==0); if(t[nv]-t[B]<q)continue; const double*c2=C2(q,i[B],R[B]); if(!c2)continue; const double s0=2*k+18-q*c1[q*IX+i[B]]; if(!est_pq){ paryQ(t,n,q,pq); est_pq=true; } porogiB(t,R,q,B,pq,por_,4*(int)k/q+8,por);
    // все пары (источник, порог) с нижней оценкой Sh: X не меньше числа рядов M (ро и y0 не меньше 1)
    static vector<Kand> kd; kd.clear(); int Jm=1<<30; double Sm=1e18; for(size_t a=a0;a<a1;a++){ const Ist&s=ist[a]; int bl; const double osn=s.per?ShPer(t,n,R,q,s.F,s.L,s.P,B,1,bl,por):ShTr(t,n,R,s.f,s.d,s.ell,B,1,bl,por),M=s.per?s.F+q:s.ell,nv_=s.per?0:min(q,max(0,t[B]-t[s.f])); auto put=[&](int T,int J,int B1,int is,double S0){ if(S0>=k)return; kd.push_back({(int)a,T,J,B1,is,S0}); Jm=min(Jm,J); Sm=min(Sm,S0); }; put(1,s.per?J1per(q,s.F):J1tr(t,s.f,q,s.ell,B),-1,0,osn); for(auto&p:por_)put(p.T,p.J,p.B1,p.is,osn+M+(p.T-1.0)*nv_); } if(kd.empty())continue;
    for(int g=star?B+1:nv;g<n;g++){ const int H=t[g]-t[B]; if(H<q)continue; vorota++; ChisloR c{q,H,2*i[g]+sg+R[B],Jm,R[B],y[B],Sm}; /* K_B = 2n_B+sigma = R_B, когда под B есть строки, то есть y > 0 */ auto est=[&](int w){ return w==1?ryadR(c,c2,2*k,por):ryadRp(c,R[g],s0,c2,2*k,por); };
     for(int w=1;w<=2;w++){ if(!(mask&w))continue; c.J=Jm;c.Sh=Sm; if(!est(w))continue; /* ворота: наименьшие J и Sh, хотя бы и от разных источников */ proshli++; for(auto&a:kd){ c.J=a.J;c.Sh=a.S0; if(!est(w))continue; const Ist&s=ist[a.a]; int bl; polnye++; c.Sh=s.per?ShPer(t,n,R,q,s.F,s.L,s.P,B,a.T,bl,por):ShTr(t,n,R,s.f,s.d,s.ell,B,a.T,bl,por); if(a.T>1&&!est(w))continue; S=SertR{w,s.per,q,s.f,s.d,s.F,s.L,s.P,B,g,a.T,a.B1,a.is,bl,a.J,c.Sh}; bylo[w]++; return true; } } } } }
  return false; } };

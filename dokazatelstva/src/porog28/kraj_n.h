// Правила о крае для малых k: КР, КП, КП*, КП-период, КР-период (bystro/ITOG_KRAJ.md, раздел 2, с поправкой us = i-1+sigma) с леммами 5 и 6 из ITOG6.md, разделы 14, 15 (рецензия recenzent2/ITOG_NIZ.md).
// Строки набора: высота t[], i[] верхняя оценка числа свободных строк НИЖЕ строки, R[] оценка потерь, y[] нижняя оценка высоты над крайней строкой.
// KRAJ=маска: 1 КР, 2 КП, 4 КП*, 8 КП-период, 16 КР-период (31 все; 14 без правил, которые знают о ферзях). XPER=2: в КР и КР-периоде всегда два плохих класса (ровно лемма 6); иначе наименьшее число классов, в котором есть все нужные разности.
// KPOR=порча: 1 короткие куски не вычтены, 2 порог КР на 1 меньше, 3 W на 1 больше в КП, 4 без условия на пустое окно, 5 W на 1 больше в КП*, 6 sigma-l вместо sigma, 7 W на 1 больше в КП с периодом, 8 плохих классов на 1 больше, 9 лемма 5: F меньше на k/4q, 10 лемма 6: H вдвое меньше.
#pragma once
#include <cmath>
#include <algorithm>
#include <climits>
#include <cstdlib>
#include <unordered_map>
using namespace std;
struct Sert{ int pr=0,f=0,d=0,jm=0,B=0,i=0,q=0,L=0,P=0; double F=0; }; // основание: правило, строка тройки, шаг, наибольший j, строка B, сдвиг i, период q, его поля и цена; для КР и КР-периода d в КР-периоде и B в КР это наибольшее H
struct Kraj{ double k=0; int l=0,sg=0; int mask=getenv("KRAJ")?atoi(getenv("KRAJ")):31, por=getenv("KPOR")?atoi(getenv("KPOR")):0, XP=getenv("XPER")?atoi(getenv("XPER")):99; long bylo[17]={0}; signed char kr_[4096]; int nomer[4200];
 void init(double k_,int l_,int sg_){ k=k_;l=l_;sg=sg_; for(int j=0;j<4200;j++)nomer[j]=-1; for(int H=0;H<4096;H++)kr_[H]=-1; }
 // Кр(H): среди первых 21+11H линий края занято больше H. При H <= 8 и k >= 587 это zanyato_bolshe (Lean), иначе условие: при всех h0+h1 <= H верно k-52-20h0-2((1+h1)(18+8h0)+1)-3h0 >= 160.
 bool Kr(int H){ if(H<0||H>=4096)return false; if(H<=8)return k>=587; if(kr_[H]<0){ bool ok=true; for(int a=0;a<=H&&ok;a++)for(int b=0;a+b<=H;b++)if(k-52-20.0*a-2*((1.0+b)*(18+8.0*a)+1)-3.0*a<160){ok=false;break;} kr_[H]=ok; } return kr_[H]; }
 bool mozhno(int q){ return q>=1&&q<=0.039*(4*k+1); } // размеры классов по модулю q точные (лемма 7+)
 double m(int q){ double v=min(4*k/q+1,(2*k+2)/q+2); if(q>=2&&3.0*q*q+19<=k)v=min(v,q%2?k/q+9.0*q+2-6.5/q:k/q+6.5*q+7-14.0/q); return v; } // ёмкость одного класса (лемма К); только при mozhno(q)
 // Лемма 5: в любых N классах столбцов по модулю q на строке, ниже которой i свободных, а потерь R, разностей не больше F.
 double F(int q,int N,int i,int R){ if(N<=0)return 0; const double a=2+2.0/q,b=2+4.0/q,s=2.5*(1+(q-N)*b)+1.5*((q-N)*a+i); double v=N*(m(q)+1.5*i)+R; v=min(v,N*(k/q+3.5+1.0/q)+s+N*(q-1)*a); v=min(v,N*(k/q+1.5+a+b)+s+N*(q-1)*a/2); return por==9?v-k/(4.0*q):v; }
 // W: наименьшее N <= q, при котором F(N) не меньше нужного числа разностей
 int W(int q,double nado,int i,int R){ if(nado<=0)return 0; int N=0; while(N<q&&F(q,N,i,R)<nado-1e-7)N++; return N; }
 // Наименьший размер множества остатков по модулю q, в разностях которого есть все отмеченные в D
 static int nabor(int q,unsigned D){ static unordered_map<unsigned long long,int> pam; if(!D)return 0; if(q>16)return 2; const unsigned long long key=(unsigned long long)q<<32|D; auto it=pam.find(key); if(it!=pam.end())return it->second; int best=q; for(unsigned X=1;X<1u<<q;X+=2){ const int p=__builtin_popcount(X); if(p>=best)continue; unsigned r=0; for(int d=1;d<q;d++){ const unsigned Y=((X<<d)|(X>>(q-d)))&((1u<<q)-1); if(X&Y)r|=1u<<d; } if((D&~r)==0)best=p; } return pam[key]=best; }
 // Лемма 6. В хорошем классе разности стоят на строке f с первого места класса подряд не меньше h раз. Две известные строки a < b, b-a не делится на q: H = R_a+R_b+max(0,a-f,b-f); если q*h >= 21+11H+(f-a)+ +q и верно Кр(H), то среди плохих по разностям классов есть два с разностью b-a.
 // По всем таким парам сразу: плохих не меньше nabor. Возврат: сколько классов обязано быть плохими (по разностям; по суммам столько же); Hm наибольшее использованное H.
 // UTOCH: 0 ровно лемма 6 из рецензии; 1 ещё «столбец a1 свободен»: не накрыты могут быть только столбцы с отступом меньше наибольшего из a-f, b-f, среди них a1, поэтому занятых там на один меньше;
 // 2 (по умолчанию) ещё счёт потерь самих плохих классов. Пусть никакие два плохих класса не отличаются на b-a. Если плохих нет, каждый занятый столбец платит обеим строкам, их не больше min(R_a,R_b). Если есть хоть один, он взял на своей строке f не меньше e потерь (на f и f+d вместе r) в других классах столбцов, поэтому платить осталось не больше R_a+R_b-g: g = e, если f среди a, b; g = r, если a, b это f и f+d; иначе 0. Итак, H = max(min(R_a,R_b),R_a+R_b-g)+край.
 int UT=getenv("UTOCH")?atoi(getenv("UTOCH")):2;
 int plohih(const int*t,int n,const int*R,int pf,int q,double h,int e,int pd,int r,int&Hm){ const int f=t[pf]; unsigned D=0; Hm=0; bool est=false; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ const int s=(t[b]-t[a])%q; if(!s)continue; int pl=R[a]+R[b]; if(UT>1){ const int g=(a==pf&&b==pd)?max(e,r):(a==pf||b==pf)?e:0; pl=max(min(R[a],R[b]),pl-g); } int H=pl+max({0,t[a]-f-(UT>0),t[b]-f-(UT>0)}); if(por==10)H/=2; if(!Kr(H)||q*h<21+11.0*H+max(0,f-t[a])+q)continue; est=true; if(q<=16)D|=1u<<s|1u<<(q-s); Hm=max(Hm,H); } if(!est)return 0; return min(XP,nabor(q,q<=16?D:1))+(por==8); }
 bool zakryt(const int*t,int n,const int*i,const int*R,const int*y,int novaya,Sert&S){ if(!mask||n<3)return false; for(int a=0;a<n;a++)nomer[t[a]]=a; bool r=rab(t,n,i,R,y,novaya,S); for(int a=0;a<n;a++)nomer[t[a]]=-1; if(r)bylo[S.pr]++; return r; }
 bool rab(const int*t,int n,const int*i,const int*R,const int*y,int nov,Sert&S){ const int h=t[n-1],bok=por==6?sg-l:sg;
  for(int p=0;p<n-2;p++)for(int p1=p+1;p1<n-1;p1++){ const int d=t[p1]-t[p]; if(t[p1]+d>h)break; if(nomer[t[p1]+d]<0)continue; const int q=2*d,ell=R[p]+R[p1]; if(!mozhno(q))break;
   const bool sNov=nov<0||p==nov||p1==nov||nomer[t[p1]+d]==nov; int jj[70],nj=0; for(int j=2;t[p]+j*d<=h&&nj<64;j++)if(nomer[t[p]+j*d]>=0)jj[nj++]=j;
   auto roDo=[&](int Nmax){ double ro=0; for(int a=0;a<nj;a++){ int N=min(Nmax,a+1<nj?jj[a+1]-2:INT_MAX); if(N>=1)ro=max(ro,(double)N/(a+1)); if(a+1<nj&&jj[a+1]-2>=Nmax)break; } return ro; }; // наибольшее N/c(N), N <= Nmax
   int e=0; if(mask&3)for(int a=0;a<nj;a++){ e+=jj[a]%2==0; const int r=a+1,jm=jj[a]; const double kor=por==1?0:roDo(2*jm-1)*ell+d;
     if(mask&1){ int Hm; const double hv=k-4.5-1.5*i[p]-F(q,q-1,i[p],R[p])-kor; if(hv>0){ const int x=plohih(t,n,R,p,q,hv,e,p1,r,Hm); if(x&&(2*x*e+(por==2)>R[p]||2*x*r+(por==2)>ell)){ S.pr=1;S.f=p;S.d=d;S.jm=jm;S.B=Hm; return true; } } }
     if((mask&2)&&i[p]>=1&&y[p]-1>=q){ int us=i[p]-1+bok,gt=us/((y[p]-1)/q); const int w=W(q,k-4.5-1.5*i[p]-us-1-kor,i[p],R[p])-gt+(por==3); if(w>0&&(2*w*e>R[p]||2*w*r>ell)){ S.pr=2;S.f=p;S.d=d;S.jm=jm; return true; } } }
   if(mask&4)for(int b=0;b<n-1;b++)for(int c=b+1;c<n;c++){ int D=t[c]-t[b]; if(D%q)continue; if(!sNov&&c!=nov&&b!=nov)continue; const int s=D/q,us=i[b]-1+bok; if(i[b]<1)continue; if((y[b]-1)/q<(us+2)*(por==4?1:s))continue; const double kor=roDo(4*s)*ell+d+abs(t[b]-t[p])+4.0*s*q; const int w=W(q,k-4.5-1.5*i[b]-us-1-kor,i[b],R[b]); if(w>0&&2*(w+(por==5))*s>R[b]){ S.pr=4;S.f=p;S.d=d;S.B=b;S.i=s; return true; } } }
  return false; }
 // Период q с ценой F0, клетки вывода от x-L до x+P. На строке B (отступ t_B) период проверен при X от a1+L+t_B до a2-P+t_B, вне окна L+max(t_B,P) мест.
 static double polosy(int L,int P,int tB){ return tB+2.0*max(0,max(L,P)); } // доказанный вычет tau+2mu
 bool period(const int*t,int n,const int*i,const int*R,const int*y,int q,int F0,int L,int P,Sert&S){ if(!(mask&8)||!mozhno(q))return false; const int bok=por==6?sg-l:sg; for(int b=0;b<n-1;b++){ if(i[b]<1)continue; for(int c=b+1;c<n;c++){ int D=t[c]-t[b]; if(D%q)continue; const int s=D/q,us=i[b]-1+bok; if((y[b]-1)/q<(us+2)*s)break; const int w=W(q,k-4.5-1.5*i[b]-us-1-((4.0*s-1)*F0+(4.0*s-2)*q+polosy(L,P,t[b])),i[b],R[b]); if(w>0&&2*(w+(por==7))*s>R[b]){ S.pr=8;S.B=b;S.i=s;S.q=q;S.F=F0;S.L=L;S.P=P; bylo[8]++; return true; } } } return false; }
 // КР с периодом: строка B, известные B+qa при a <= A (их e), h = k-4,5-1,5i-F(q-1)-(4A-1)F0-(4A-2)q-полосы; плохих классов x по лемме 6; края нет, если 2xe > R_B.
 bool krPeriod(const int*t,int n,const int*i,const int*R,int q,int F0,int L,int P,Sert&S){ if(!(mask&16)||q<2||!mozhno(q))return false; for(int b=0;b<n-1;b++){ int e=0; for(int c=b+1;c<n;c++)if((t[c]-t[b])%q==0){ e++; const int A=(t[c]-t[b])/q; const double h=k-4.5-1.5*i[b]-F(q,q-1,i[b],R[b])-((4.0*A-1)*F0+(4.0*A-2)*q+polosy(L,P,t[b])); if(h<=0)break; if(2*q*e<=R[b])continue; int Hm; const int x=plohih(t,n,R,b,q,h,e,-1,0,Hm); if(!x)break; if(2*x*e<=R[b])continue; S.pr=16;S.B=b;S.i=A;S.q=q;S.F=F0;S.L=L;S.P=P;S.d=Hm; bylo[16]++; return true; } } return false; } };

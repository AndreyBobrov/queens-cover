// Правила о крае: леммы КР, КП, КП* (bystro/ITOG_KRAJ.md, раздел 2), написаны по тексту. Строки набора: высота t[], i[] верхняя оценка числа свободных строк НИЖЕ строки, R[] оценка потерь, y[] нижняя оценка высоты над крайней строкой.
// Бит 1 KR, бит 2 KP, бит 4 KP*, бит 8 KP с периодом. KRAJ=маска (по умолчанию 31), KPOR=номер порчи (для испытаний): 1 короткие куски не вычтены, 2 порог КР на 1 меньше, 3 W на 1 больше в КП, 4 без условия на пустое окно, 5 W на 1 больше в КП*, 6 прежняя ошибка sigma-l, 7 W на 1 больше в КП с периодом.
// Поправка рецензента (recenzent2/ITOG_KRAJ.md, раздел 1) учтена: разностей промежутка не больше us = i-1+sigma, а не i-1+sigma-l.
#pragma once
#include <cmath>
#include <algorithm>
#include <climits>
#include <cstdlib>
#include <unordered_map>
using namespace std;
struct Sert{ int pr=0,f=0,d=0,jm=0,B=0,i=0,q=0,L=0,P=0; double F=0; }; // основание закрытия: правило, строка тройки, шаг, наибольший взятый j, строка B, сдвиг i, период q и его цена
struct Kraj{ double k=0; int l=0,sg=0; int mask=getenv("KRAJ")?atoi(getenv("KRAJ")):31, por=getenv("KPOR")?atoi(getenv("KPOR")):0; long bylo[17]={0}; signed char kr_[4096]; int nomer[4200];
 void init(double k_,int l_,int sg_){ k=k_;l=l_;sg=sg_; for(int j=0;j<4200;j++)nomer[j]=-1; for(int H=0;H<4096;H++)kr_[H]=-1; }
 // Кр(H): при всех h0+h1 <= H верно k-52-20h0-2((1+h1)(18+8h0)+1)-3h0 >= 160
 bool Kr(int H){ if(H<0)return true; if(H>=4096)return false; if(kr_[H]<0){ bool ok=true; for(int a=0;a<=H&&ok;a++)for(int b=0;a+b<=H;b++)if(k-52-20.0*a-2*((1.0+b)*(18+8.0*a)+1)-3.0*a<160){ok=false;break;} kr_[H]=ok; } return kr_[H]; }
 double K(int q){ return q%2?k/q+9.0*q+2-6.5/q:k/q+6.5*q+7-14.0/q; }
 // второе число леммы К верно и при q <= 0,039n (лемма 7+, рецензия ITOG_KLASSY.md, раздел 5), третье только при 3q^2+19 <= k
 bool vtoroe(int q){ static const bool L7=getenv("L7P")&&atoi(getenv("L7P")); return 3.0*q*q+19<=k||L7&&q<=0.039*(4*k+1); }
 double m(int q){ double v=4*k/q+1; if(vtoroe(q))v=min(v,(2*k+2)/q+2); if(3.0*q*q+19<=k)v=min(v,K(q)); return v; }
 static double vverh(double x){ return ceil(x-1e-9); } // W: наименьшее целое, не меньшее дроби (запас 1e-9 в безопасную сторону: W не завышаем)
 // true: набор невозможен. novaya: номер последней добавленной строки, основание обязано её использовать (иначе закрылось бы раньше); -1: проверять всё.
 bool zakryt(const int*t,int n,const int*i,const int*R,const int*y,int novaya,Sert&S){ if(!mask||n<3)return false; for(int a=0;a<n;a++)nomer[t[a]]=a; bool r=rab(t,n,i,R,y,novaya,S); for(int a=0;a<n;a++)nomer[t[a]]=-1; if(r)bylo[S.pr]++; return r; }
 bool rab(const int*t,int n,const int*i,const int*R,const int*y,int nov,Sert&S){ const int h=t[n-1], bok=por==6?sg-l:sg; // потерь боковой стороны не больше sigma (поправка рецензента: sigma-l годилось бы, только если потери края ровно l)
  for(int p=0;p<n-2;p++)for(int p1=p+1;p1<n-1;p1++){ const int d=t[p1]-t[p]; if(t[p1]+d>h)break; if(nomer[t[p1]+d]<0)continue; const int q=2*d,ell=R[p]+R[p1]; const double usl=12.0*d*d+19<=k;
   // обход известных j >= 2 по возрастанию: e чётных, r всех, ro = наибольшее N/c(N) при N < 2jm, c(N) число известных j в [2, N+1]
   const bool sNov=nov<0||p==nov||p1==nov||nomer[t[p1]+d]==nov; int jj[70],nj=0; for(int j=2;t[p]+j*d<=h&&nj<64;j++)if(nomer[t[p]+j*d]>=0)jj[nj++]=j;
   auto roDo=[&](int Nmax){ double ro=0; for(int a=0;a<nj;a++){ int N=min(Nmax,a+1<nj?jj[a+1]-2:INT_MAX); if(N>=1)ro=max(ro,(double)N/(a+1)); if(a+1<nj&&jj[a+1]-2>=Nmax)break; } return ro; }; // при N от jj[a]-1 до jj[a+1]-2 сосчитаны a+1 строк
   int e=0; if(mask&3)for(int a=0;a<nj;a++){ e+=jj[a]%2==0; const int r=a+1,jm=jj[a]; const double ro=roDo(2*jm-1), kor=por==1?0:ro*ell+d;
     if((mask&1)&&usl&&(4*e+(por==2)>R[p]||4*r+(por==2)>ell)&&Kr(ell)&&q*(k-4.5-1.5*i[p]-(q-1)*(K(q)+1.5*i[p])-R[p]-kor)>=21+11.0*ell+q){ S.pr=1;S.f=p;S.d=d;S.jm=jm; return true; }
     if((mask&2)&&i[p]>=1&&y[p]-1>=q){ int us=i[p]-1+bok,gt=us/((y[p]-1)/q); double ch=k-4.5-1.5*i[p]-R[p]-us-1-kor; if(ch>0){ double W=min((double)q,vverh(ch/(m(q)+1.5*i[p])))-gt; if(por==3)W+=1; if(W>0&&(2*W*e>R[p]||2*W*r>ell)){ S.pr=2;S.f=p;S.d=d;S.jm=jm; return true; } } } }
   if(mask&4)for(int b=0;b<n-1;b++)for(int c=b+1;c<n;c++){ int D=t[c]-t[b]; if(D%q)continue; if(!sNov&&c!=nov&&b!=nov)continue; const int s=D/q,us=i[b]-1+bok; if(i[b]<1)continue; if((y[b]-1)/q<(us+2)*(por==4?1:s))continue; const double kor=roDo(4*s)*ell+d+abs(t[b]-t[p])+4.0*s*q, ch=k-4.5-1.5*i[b]-R[b]-us-1-kor; if(ch<=0)continue; double W=min((double)q,vverh(ch/(m(q)+1.5*i[b])))+(por==5); if(2*W*s>R[b]){ S.pr=4;S.f=p;S.d=d;S.B=b;S.i=s; return true; } } }
  return false; }
 // КП с периодом: цена вывода b(0)=1, b(q)=0 равна F, его платные клетки не дальше z от места. Коротких мест на строке B (куски короче 4s) не больше (4s-1)F+(4s-2)q+t_B+2z (рецензия, раздел 3).
 // Поля вывода периода: клетки от x-L до x+P. На строке B (отступ t_B) место X = x+t_B, период верен при X от a1+L+t_B до a2-P+t_B: вне этого окна слева L+t_B мест, справа (P-t_B)+, вместе L+max(t_B,P). Считаем доказанное в тексте t_B+2z, z = max(L,P): это не меньше, вычет больше.
 static double polosy(int L,int P,int tB){ return tB+2.0*max(0,max(L,P)); } // доказанный вычет tau+2mu
 bool period(const int*t,int n,const int*i,const int*R,const int*y,int q,int F,int L,int P,Sert&S){ if(!(mask&8)||q<1)return false; const int bok=por==6?sg-l:sg; for(int b=0;b<n-1;b++){ if(i[b]<1)continue; for(int c=b+1;c<n;c++){ int D=t[c]-t[b]; if(D%q)continue; const int s=D/q,us=i[b]-1+bok; if((y[b]-1)/q<(us+2)*s)break; const double ch=k-4.5-1.5*i[b]-R[b]-us-1-((4.0*s-1)*F+(4.0*s-2)*q+polosy(L,P,t[b])); if(ch<=0)continue; double W=min((double)q,vverh(ch/(m(q)+1.5*i[b])))+(por==7); if(2*W*s>R[b]){ S.pr=8;S.B=b;S.i=s;S.q=q;S.F=F;S.L=L;S.P=P; bylo[8]++; return true; } } } return false; }
 // КР с периодом (KRAJ, бит 16). Период q >= 2 с ценой F и размахом z. Строка B (ниже не больше i свободных, потери не больше R_B), известные строки B+qa, a из I, e = |I|, A = max I.
 // h = k-4,5-1,5i-(q-1)(K(q)+1,5i)-R_B-(4A-1)F-(4A-2)q-t_B-2z. Для каждой известной строки u, не сравнимой с B по модулю q, пусть H_u = R_B+R_u+|u-B|, верно Кр(H_u) и q*h >= 21+11H_u+|u-B|+2q.
 // Тогда среди классов, плохих по разностям, есть два на расстоянии u-B (иначе у левого края занято не больше H_u из 21+11H_u столбцов). Пусть x наименьший размер множества остатков, в разностях которого есть все такие u-B. Плохих по разностям не меньше x, по суммам тоже, и по лемме С(а) 2xe <= R_B.
 // Края нет, если 2xe > R_B.
 static int nabor(int q,unsigned D){ static unordered_map<unsigned long long,int> pam; if(!D)return 0; const unsigned long long key=(unsigned long long)q<<32|D; auto it=pam.find(key); if(it!=pam.end())return it->second; int best=q; for(unsigned X=1;X<1u<<q;X+=2){ const int p=__builtin_popcount(X); if(p>=best)continue; unsigned r=0; for(int d=1;d<q;d++){ const unsigned Y=((X<<d)|(X>>(q-d)))&((1u<<q)-1); if(X&Y)r|=1u<<d; } if((D&~r)==0)best=p; } return pam[key]=best; }
 bool krPeriod(const int*t,int n,const int*i,const int*R,int q,int F,int L,int P,Sert&S){ if(!(mask&16)||q<2||q>16||3.0*q*q+19>k)return false; for(int b=0;b<n-1;b++){ unsigned D=0; int Hm=0,dm=0; for(int c=0;c<n;c++){ const int d=abs(t[c]-t[b]),H=R[b]+R[c]+d; if(d%q&&Kr(H)){ D|=1u<<(d%q)|1u<<(q-d%q); Hm=max(Hm,H); dm=max(dm,d); } } if(!D)continue; static const int XP=getenv("XPER")?atoi(getenv("XPER")):99; const int x=min(XP,nabor(q,D))+(por==8); // XPER=2: прежний вид леммы, два плохих класса
   int e=0; for(int c=b+1;c<n;c++)if((t[c]-t[b])%q==0){ e++; const int A=(t[c]-t[b])/q; if(2*x*e<=R[b])continue; const double h=k-4.5-1.5*i[b]-(q-1)*(K(q)+1.5*i[b])-R[b]-((4.0*A-1)*F+(4.0*A-2)*q+polosy(L,P,t[b])); if(q*h<21+11.0*Hm+dm+2*q)break; S.pr=16;S.B=b;S.i=A;S.q=q;S.F=F;S.L=L;S.P=P;S.d=Hm; bylo[16]++; return true; } } return false; } };

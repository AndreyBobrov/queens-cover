// Лемма 7+ (ITOG6, раздел 12), своя запись по тексту. Запуск: ./klassy_moy k... ; переменные: ZAP запас (1e-7), PORCHA.
// Для каждого m перебираем четвёрки (пустые чётные и нечётные у столбцов, у строк) без предположения о порядке чётностей; отсев состояний, невозможных при любой другой стороне.
#include <bits/stdc++.h>
using namespace std; typedef long double D;
struct Sost{int o[2],P,Pw[2];D p[2];};
static D ZP=getenv("ZAP")?atof(getenv("ZAP")):1e-7; static int POR=getenv("PORCHA")?atoi(getenv("PORCHA")):0;
struct Otv{int e,r;long sost,par;};
Otv pusto(long k,int m){ const D n=4*(D)k+1,u=2*m/n,c0=1-7/n,c1=1+1/n,tau=m%2?0:26/n,verh=n/m+1,niz=n/m-1; const int h=m/2; vector<Sost> v;
  if(m%2)for(int o=0;o<m;o++){D p=(D)o/m;v.push_back({{o,0},m-o,{m-o,m-o},{p,p}});} else for(int a=0;a<h;a++)for(int b=0;b<h;b++)v.push_back({{a,b},m-a-b,{h-a,h-b},{(D)a/h,(D)b/h}});
  auto razm=[&](const Sost&s){ D y=min(verh,2+(2*(D)k+2)/s.P); if(m%2==0)for(int w=0;w<2;w++)y=min(y,2+((D)k+10)/s.Pw[w]); return y; }; // класс другой стороны не больше этого
  auto levo=[&](const Sost&s,D y){ // наименьшее возможное c(p0+p1)-X0-X1
    const D a=max((D)0,u*(niz-y)),b=u*verh; D W=max((b-c0)*(c0-a),(b-c1)*(c1-a)); const D sr=(a+b)/2; if(sr>c0&&sr<c1)W=max(W,(b-a)*(b-a)/4); W=max(W,(D)0); const D Pi=sqrtl(W/2)+tau/2; D z=0; for(int w=0;w<2;w++){ const D p=s.p[w]; if(p>0)z+=max(c0*p-(2+u)*p*p,(c0-Pi)*p*(1-p)); } return z; };
  auto pravo=[&](const Sost&a,const Sost&b){ const D A=(D)a.P/m,B=(D)b.P/m; return 4*u*A*B+2*u*(A+B)/m-(POR==1?u:0); };
  auto razm_ok=[&](const Sost&a,D y){ if(m%2==0)for(int w=0;w<2;w++)if(a.Pw[w]*y<k-6-ZP)return false; return a.P*y>=2*(D)k-ZP; };
  Sost pusta=v[0]; vector<Sost> f; for(auto&s:v){ // другая сторона: самый мягкий случай: Y = verh, B = 1
    if(!razm_ok(s,verh))continue; if(levo(s,verh)>pravo(s,pusta)+ZP)continue; f.push_back(s); }
  Otv o{0,0,(long)f.size(),0}; for(auto&a:f)for(auto&b:f){ const int na=m-a.P,nb=m-b.P; if(na+nb<=o.r&&max(na,nb)<=o.e)continue; o.par++; const D ya=razm(b),yb=razm(a); if(!razm_ok(a,ya)||!razm_ok(b,yb))continue; if(levo(a,ya)>pravo(a,b)+ZP||levo(b,yb)>pravo(b,a)+ZP)continue; o.e=max({o.e,na,nb}); o.r=max(o.r,na+nb); } return o; }
int main(int c,char**v){ for(int i=1;i<c;i++){ long k=atol(v[i]); int Dn=0; long par=0; string s; int stup=getenv("SHAG")?atoi(getenv("SHAG")):1; for(int m=1;m<=500;m+=stup){ auto o=pusto(k,m); par+=o.par; const D n=4*(D)k+1,Y=min(n/m+1,2+(2*(D)k+2)/(m-o.e)),Dm=o.r<m?(2*(D)k-4-o.r*Y)/(m-o.r)-2:-1e9L; if(m%(k/40)==0)s+=" m="+to_string(m)+":"+to_string(o.e)+"/"+to_string(o.r); if(2*Dm+2-Y<0){ printf("k=%ld: D=%d (%.5Lf n), дальше m=%d: пустых %d и %d, Y=%.2Lf, Dmin=%.2Lf; пар %ld; пустые e/r по m:%s\n",k,Dn,Dn/n,m,o.e,o.r,Y,Dm,par,s.c_str()); break; } Dn=m; } fflush(stdout); } }

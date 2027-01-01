// Лемма 10 (размеры классов) текста porog6.md при данных k: все состояния (числа пустых классов столбцов и строк по чётностям), все delta <= 0,039n. Написано по тексту, отдельно от granica.cpp и klassy_*.cpp.
// g++ -O3 -march=native -std=c++17 -w -o razmery6 razmery6.cpp && ./razmery6 587 800 1500      печатает наименьший запас 2Dmin+2-Y и до какого delta верно подряд
#include <bits/stdc++.h>
using namespace std; typedef long double D; const D E=1e-9L;
struct S{int o0,o1,P,P0,P1;D p0,p1,Y;};
D zapas(long k,int m,int&naib){ const D n=4*k+1,u=2*m/n,c0=1-7/n,c1=1+1/n; const bool ch=m%2==0; const int h=m/2; vector<S> v;
  auto razmer=[&](int P,int Pw){ D y=min(n/m+1,2+(2*k+2)/(D)P); if(ch)y=min(y,2+(k+10)/(D)Pw); return y; };
  if(ch)for(int a=0;a<h;a++)for(int b=0;b<h;b++)v.push_back({a,b,m-a-b,h-a,h-b,(D)a/h,(D)b/h,razmer(m-a-b,h-min(a,b))}); else for(int a=0;a<m;a++)v.push_back({a,0,m-a,0,0,(D)a/m,(D)a/m,razmer(m-a,1)});
  auto svyaz=[&](const S&s,D y){ return s.P*y>=2*k-E&&(!ch||(s.P0*y>=k-6-E&&s.P1*y>=k-6-E)); }; // (7)
  auto levo=[&](const S&s,D y){ const D v0=max((D)0,2-u-u*y),v1=2+u; D w=0; for(D c:{c0,c1,min(c1,max(c0,(v0+v1)/2))})w=max(w,(v1-c)*(c-v0)); const D Pi=sqrtl(w/2)+(ch?13/n:0); D r=0; for(D p:{s.p0,s.p1})r+=max(c0*p-(2+u)*p*p,(c0-Pi)*p*(1-p)); return r; }; // левая часть (8) снизу
  auto pravo=[&](D A,D B){ return 4*u*A*B+4*(A+B)/n+E; };
  vector<S> g; for(auto&s:v)if(svyaz(s,n/m+1)&&levo(s,n/m+1)<=pravo((D)s.P/m,1))g.push_back(s); // грубый отсев
  D hud=1e9; naib=0; for(auto&a:g)for(auto&b:g){ const D pr=pravo((D)a.P/m,(D)b.P/m); if(!svyaz(a,b.Y)||!svyaz(b,a.Y)||levo(a,b.Y)>pr||levo(b,a.Y)>pr)continue; const int r=2*m-a.P-b.P; const D Y=max(a.Y,b.Y); naib=max(naib,r); hud=min(hud,r<m?2*((2*k-4-r*Y)/(m-r)-2)+2-Y:-1e9L); } return hud; }
int main(int c,char**v){ bool vse=true; for(int i=1;i<c;i++){ const long k=atol(v[i]),n=4*k+1; const int Dm=39*n/1000; D hud=1e9; int naib=0,x,m=1; for(;m<=Dm;m++){ hud=min(hud,zapas(k,m,x)); naib=max(naib,x); } vse&=hud>=0; while(m<2*Dm&&zapas(k,m,x)>=0)m++; printf("k = %ld: delta до 0,039n = %d, наименьший запас %.2Lf, пустых классов столбцов и строк вместе не больше %d; верно подряд до %d = %.4fn\n",k,Dm,hud,naib,m-1,(m-1)/(double)n); fflush(stdout); } puts(vse?"ВЕРНО":"ОШИБКА"); }

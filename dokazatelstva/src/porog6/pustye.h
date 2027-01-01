// Лемма 7+ (ITOG6.md, раздел 12): сколько пустых классов по модулю m может быть у столбцов и у строк нарушителя n = 4k+1. Перебор всех (пустых чётных, пустых нечётных) для столбцов и для строк.
// Возвращает {наибольшее число пустых у одной стороны, наибольшее у двух вместе}; {-1,-1}: ограничения нет.
#include <bits/stdc++.h>
struct Pust{int e,r;};
inline Pust pustye(long k,int m,int porcha=0){ using namespace std; const double n=4.0*k+1,u=2.0*m/n,cmin=1-7/n,cmax=1+1/n,EPS=1e-9; const int h=m%2?m:m/2; const double tau=m%2?0:26/n; const double mestB=n/m+1,mestM=n/m-1; /* гладкие границы числа мест класса: нужны для роста по k */
  struct T{int o0,o1,P,P0,P1;double p0,p1;}; vector<T> v; if(m%2)for(int o=0;o<m;o++)v.push_back({o,0,m-o,m-o,m-o,(double)o/m,(double)o/m}); else for(int a=0;a<h;a++)for(int b=0;b<=a;b++)v.push_back({a,b,m-a-b,h-a,h-b,(double)a/h,(double)b/h}); // по симметрии a >= b
  auto Y=[&](const T&t){ double y=min(mestB,2+(2.0*k+2)/t.P); if(m%2==0)y=min(y,2+(k+10.0)/max(t.P0,t.P1)); return y; }; // размер непустого класса другой стороны
  auto nizh=[&](double p,double w){ if(p<=0)return 0.0; double a=cmin*p-(2+u)*p*p; double psi=1/sqrt(2*max(w,1e-6)),Pi=(1+2*psi*psi*w+2*psi*tau)/(4*psi); return max(a,(cmin-Pi)*p*(1-p)); }; // снизу для c*p-X
  auto ok=[&](const T&a,const T&b){ const double ya=Y(b); if(m%2==0){ if(a.P0*ya<k-6-EPS||a.P1*ya<k-6-EPS)return false; } if(a.P*ya<2.0*k-EPS)return false; const double vmin=max(0.0,u*(mestM-ya)),vmax=u*mestB; double w=0; for(double c:{cmin,cmax,min(cmax,max(cmin,(vmin+vmax)/2))})w=max(w,(vmax-c)*(c-vmin));
    const double A=(double)a.P/m,B=(double)b.P/m; const double pr=4*u*A*B+2*u*(A+B)/m-(porcha==1?u:0); return nizh(a.p0,w)+nizh(a.p1,w)<=pr+EPS; };
  Pust o{0,0}; for(auto&a:v)for(auto&b:v)if(a.o0+a.o1+b.o0+b.o1>o.r||max(a.o0+a.o1,b.o0+b.o1)>o.e)if(ok(a,b)&&ok(b,a)){o.e=max(o.e,max(a.o0+a.o1,b.o0+b.o1));o.r=max(o.r,a.o0+a.o1+b.o0+b.o1);} return o; }

// Цена пары в первой программе (cena80.h) против формул леммы 11 текста, набранных отдельно. g++ -O3 -march=native -std=c++17 -w -o sverka80 sverka80.cpp && C0=0.6 ./sverka80
#include "cena80.h"
int main(){ double k=20000,c0=C0_,mx=0; long n=0,b=0,bp=0;
 for(int s=2;s<=8;s++){ nachat(k,s); TRI.clear(); vector<double> P0(LIM_+1); for(int d=1;d<=LIM_;d++){ double w=0; for(int q=1;q<=d;q++){ double P=1+(d-q)*(2+4.0/d); w=max(w,1.5*P+min(P,(4+8.0/d)*q)+2.5*(d-q)*(2+2.0/d)+(4.5-1.0/d)*q); } P0[d]=w; }
  for(int l=0;l<=min(4,s);l++)for(int p=0;p<(l?1:121);p++)for(int q=p+1;q<=121;q++)for(int d=1;d<=1200;d++){ int R=p?2*p+s:l; double Q=2*k/d,z=(2*q+s)*(Q+1);
   if(d<=856){ double om=c0>0?max(1.0,floor(((1-c0)*k-1)*d/(k+d))):1,al=2+2.0/d,be=2+4.0/d,ka=4+10.0/d,g=2-d%2,w1=R/2.0/om,w2=1.5*min(R/om,2.0),w3=min(1.0,g*R/om),w4=min(2.0,g*R/om),x=min(Q/2+4,Q+1);
    double F=min(max(w1,max(w2,w3))*(2*d+p+2)+(3*ka+1)*R,w1*d*al+w2*(d*al+p)+w4*(d*be+1)+R); z=min(z,min((2*q+s-R)*x+R*(Q+1),R*k/d+2*P0[d]+3.0*p+d+F)); }
   double y=cena(R,p,q,d); n++; b+=fabs(y-z)>1e-6*z; bp+=fabs(y-z-0.5)>1e-6*z; mx=max(mx,fabs(y-z)); } }
 printf("C0=%.4f, граница %d: сравнений %ld, расхождений %ld, наибольшее %.2g; X со сдвигом 0,5 расхождений %ld\n",c0,LIM_,n,b,mx,bp); }

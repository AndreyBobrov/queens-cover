// Числа текста porog80.md: 1) хвосты первой программы; 2) цена Z не убывает по номерам, l, sigma; 3) Z/k не растёт с k. Цену в программах сверяет sverka80.cpp.
// g++ -O3 -march=native -std=c++17 -o chisla80 chisla80.cpp && ./chisla80
#include <bits/stdc++.h>
using namespace std; typedef double D; const D E=1e-7;
vector<D> P0; D Psi0(int d){ D a=2+2.0/d,b=2+4.0/d,t=4+8.0/d,w=0; for(int q=1;q<=d;q++){D P=1+(d-q)*b; w=max(w,1.5*P+min(P,t*q)+2.5*(d-q)*a+(4.5-1.0/d)*q);} return w; }
long om(D k,D c0,int d){ return c0<=0?1:max(1L,(long)floor(((1-c0)*k-1)*d/(k+d))); }
D F(D k,D c0,int R,int d,int p){ D w=om(k,c0,d),a=2+2.0/d,b=2+4.0/d,ka=4+10.0/d,g=d%2?1:2,w1=R/(2*w),w2=1.5*min<D>(R,2*w)/w,w3=min(1.0,g*R/w),w4=min(2.0,g*R/w); return min(max({w1,w2,w3})*(2*d+p+2)+(3*ka+1)*R, w1*d*a+w2*(d*a+p)+w4*(d*b+1)+R); }
int Rp(int p,int l,int s){return p?2*p+s:l;}
D Z1(D k,int q,int s,D d){return (2*q+s)*(2*k/d+1);}
D Z(D k,D c0,int p,int q,int d,int l,int s,int s1){ D z=Z1(k,q,s1,d); if(d>floor(0.0107*(4*k+1)))return z; D Q=2*k/d,x=min(Q/2+4,Q+1); int R=Rp(p,l,s); return min({z,(2*q+s1-R)*x+R*(Q+1),R*k/d+2*(P0[d]+1.5*p)+d+F(k,c0,R,d,p)}); }
int main(){ P0.assign(6000,0); for(int d=1;d<6000;d++)P0[d]=Psi0(d); const D k0=20000;
 { // 1. хвосты
  printf("граница при k=20000: %d\n",(int)floor(0.0107*(4*k0+1))); struct S{const char*n;int dm;D vych;int q0;}; for(auto&x:{S{"нижняя не выше 1700",1701,1700,1},S{"строка 0 и скопление",2692,0,1},S{"внутри скопления",1001,11000,2},S{"строка 0, delta1=6000",6000,0,1}}){ D hv=2*k0/x.dm+1,otn=0; long n=0,b=0,bp=0;
   for(D k=k0;k<3e7;k*=1.07)for(int q=x.q0;q<=400;q++)for(int s=2;s<=8;s++)for(int d0=1;d0<=x.dm;d0+=(d0<900?7:50)){ int d1=max(d0,857); D xv=Z1(k0,q,s,d1)/k0,v=Z1(k,q,8,k-x.vych)/k; n++; b+=v>xv; otn=max(otn,v/xv); }
   for(int q=x.q0;q<=400;q++)bp+=Z1(k0,q,8,k0-x.vych)>Z1(k0,q,2,x.dm*4);
   printf("хвост, %s: множитель в хвосте не меньше %.2f, верная оценка 2k/delta+1 = %.3f, сравнений %ld, нарушений %ld, наибольшее отношение %.3f; X при вчетверо большем delta1 нарушений %ld\n",x.n,hv,2*k0/(k0-x.vych)+1,n,b,otn,bp); } }
 { // 2. монотонность по номерам, l, sigma
  long n=0,b=0; for(D c0:{0.0,.43,.6,.78})for(int s=2;s<=8;s++)for(int l=0;l<=min(4,s);l++)for(int p=0;p<40;p++)for(int q=p+1;q<=p+20;q++)for(int d=1;d<=900;d+=1+d/40){ D z=Z(k0,c0,p,q,d,l,s,s); n+=4; b+=z>Z(k0,c0,p,q+1,d,l,s,s)+E; if(p+1<q)b+=z>Z(k0,c0,p+1,q,d,l,s,s)+E; if(l<min(4,s))b+=z>Z(k0,c0,p,q,d,l+1,s,s)+E; b+=z>Z(k0,c0,p,q,d,l,s+1,s+1)+E; b+=z>Z(k0,c0,p,q,d,l,s,8)+E; }
  printf("Z не убывает по p, q, l, sigma, sigma': сравнений %ld, нарушений %ld\n",n,b); }
 { // 3. Z/k не растёт
  long n=0,b=0,bp=0; mt19937 g(1); vector<D> K{20000}; while(K.back()<1.3e5)K.push_back(floor(K.back()*(1.01+0.05*(g()%100)/100))); for(D c0:{0.0,.397,.6,.78})for(int s=2;s<=8;s+=2)for(int l=0;l<=min(4,s);l+=2)for(int p=0;p<30;p+=1+p/4)for(int q=p+1;q<=p+20;q+=3)for(int d=1;d<=5500;d+=1+d/30){ D pr=1e18,pp=0; for(D k:K){ D z=Z(k,c0,p,q,d,l,s,s)/k; n++; b+=z>pr+1e-12; pr=z; D y=Z(k,c0,p,q,d,l,s,s)/k*pow(k,0.3); bp+=y>pp&&pp>0; pp=y; } }
  printf("Z/k не растёт, k от 20000 до %.0f (%zu значений): сравнений %ld, нарушений %ld; X если делить на k^0,7: %ld\n",K.back(),K.size(),n,b,bp); }
}

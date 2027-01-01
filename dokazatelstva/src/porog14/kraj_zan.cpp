// Шаг лемм КР и КР-период: «среди первых N0 столбцов занято не больше H». Строки f, f+d, f+2d (или B, t, B+q) свободны; хвосты хороших классов накрывают первые N0 столбцов;
// плохой класс (хвоста нет, но есть внутренний длинный кусок) не больше одного на пару k, k+d (во втором случае один на всё). Столбцы заняты как угодно, лишь бы свободные были накрыты. Спуск ищет нарушение.
#include <bits/stdc++.h>
using namespace std; mt19937 g(4); int R_(int a){return g()%a;}
int main(){ auto t0=chrono::steady_clock::now(); auto sek=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; const int O=80; static char V[500],U[500],Z[500],zap[500]; long n[2]={},b[2]={},eq[2]={},b1[2]={};
 while(sek()<30){ int per=R_(2),d=1+R_(3),q=per?2+R_(6):2*d,t=per?R_(2*q+5)-q:d; if(per&&((t%q)+q)%q==0)continue; int s2=per?q:2*d,N0=5+R_(40),dl=4,w=N0+q*(dl+4)+R_(20);
  vector<int> plo; if(per){if(R_(3))plo.push_back(R_(q));} else for(int k=0;k<d;k++)if(R_(3))plo.push_back(R_(2)?k:k+d); memset(zap,0,500);memset(V,0,500);memset(U,0,500);memset(Z,0,500);
  for(int k=0;k<q;k++){ bool p=count(plo.begin(),plo.end(),k); if(!p){for(int x=k;x<N0+q+(t<0?0:0);x+=q){V[x+O]=1;zap[x+O]=1;}} else {int z=k+q*(1+R_(2));zap[z-q+O]=1;V[z-q+O]=0;for(int j=0;j<dl;j++){V[z+q*j+O]=1;zap[z+q*j+O]=1;}} }
  for(int x=-O;x<w+O;x++){if(!zap[x+O])V[x+O]=R_(3)==0;U[x+O]=R_(2);} for(int x=0;x<=w;x++)Z[x+O]=R_(4)==0;
  int R1g=0; auto oc=[&](int&zn,int&H){ auto D=[&](int x){return V[x+O];}; auto S=[&](int x){return U[x+O];}; int R1=0,R2=0; zn=0; for(int x=0;x<=w;x++){ bool fr=!Z[x+O]&&(D(x)||S(x))&&(D(x-t)||S(x+t))&&(D(x-s2)||S(x+s2)); R1+=D(x)+S(x)-fr;R2+=D(x-t)+S(x+t)-fr; if(x<N0)zn+=!fr; } H=R1+R2+(per?abs(t):0); R1g=R1; };
  int zn,H;oc(zn,H);double pr=zn-H,te=1; for(int it=0;it<1500;it++){ int k=1+R_(2),me[3],ti[3]; for(int i=0;i<k;i++){ti[i]=R_(3);me[i]=ti[i]==2?O+R_(w+1):O-40+R_(w+80);if(ti[i]==0&&zap[me[i]])ti[i]=1;(ti[i]==0?V:ti[i]==1?U:Z)[me[i]]^=1;} oc(zn,H);n[per]++;b[per]+=zn>H;eq[per]+=zn==H;b1[per]+=zn>R1g; te*=.997; double c=zn-H+(it%2?0:0); if(c>=pr||exp((c-pr)/max(.05,te))*4294967295.0>g())pr=c;else for(int i=0;i<k;i++)(ti[i]==0?V:ti[i]==1?U:Z)[me[i]]^=1; } }
 for(int p=0;p<2;p++)printf("%s: состояний %ld, занято больше H: %ld, ровно H: %ld ; порча, только потери первой строки: нарушений %ld\n",p?"КР-период":"КР",n[p],b[p],eq[p],b1[p]); }

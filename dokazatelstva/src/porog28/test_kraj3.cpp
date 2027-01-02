// Правила о крае (kraj_n.h) против отдельного кода (proverka_m.h) на случайных наборах, k от 587. Запуск: [KPOR=порча] ./test_kraj3 зерно секунды
#include <bits/stdc++.h>
using namespace std;
#include "proverka_m.h"
int main(int c,char**v){ mt19937 g(atoi(v[1])); const double T=atof(v[2]); auto t0=chrono::steady_clock::now(); long n=0,nez=0,prop=0; map<int,long> po; static Kraj K;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ const double k=587+g()%(g()%2?600:3500); const int l=g()%4,sg=g()%4==0?8:l+g()%3,n0=g()%3?0:1+g()%6,A=n0?n0+g()%(g()%2?60:(int)k/2):0,m=3+g()%7; int t[12],nm[12],i[12],R[12],y[12]; t[0]=nm[0]=0; const int sh=1+g()%(g()%2?3:20),pr=1+g()%4; for(int a=1;a<m;a++){ t[a]=t[a-1]+(g()%3?pr*(1+g()%2):1+g()%sh); nm[a]=min(t[a],nm[a-1]+1+(g()%4==0?(int)(g()%4):0)); } for(int a=0;a<m;a++){ i[a]=n0+nm[a]; R[a]=i[a]?2*i[a]+sg:l; y[a]=A+t[a]; }
  K.init(k,l,sg); n++; auto pr_=[&](bool z,Sert&S){ if(z){ po[S.pr]++; if(!provKraj(k,l,sg,n0,A,t,nm,m,S))nez++; } }; Sert S; bool z=K.zakryt(t,m,i,R,y,-1,S); pr_(z,S);
  if(!z&&n%8==0&&!getenv("XPER")){ bool est=false; Sert q; for(int f=0;f<m&&!est;f++)for(int f1=f+1;f1<m&&!est;f1++){ q.f=f;q.d=t[f1]-t[f]; for(int j=2;t[f]+j*q.d<=t[m-1]&&!est;j++){ q.jm=j; q.pr=2; est=provKraj(k,l,sg,n0,A,t,nm,m,q); } q.pr=4; for(q.B=0;q.B<m&&!est;q.B++)for(q.i=1;t[q.B]+2*q.d*q.i<=t[m-1]&&!est;q.i++)est=provKraj(k,l,sg,n0,A,t,nm,m,q); } prop+=est; }
  const int q=1+g()%14,F=g()%60,Lz=g()%30,Pz=g()%60; Sert P; bool a1=K.period(t,m,i,R,y,q,F,Lz,Pz,P); pr_(a1,P); Sert Q; bool a2=K.krPeriod(t,m,i,R,q,F,Lz,Pz,Q); pr_(a2,Q); }
 printf("наборов %ld, закрыто: КР %ld, КП %ld, КП* %ld, КП-период %ld, КР-период %ld; незаконных %ld, пропущено (КП, КП*) %ld\n",n,po[1],po[2],po[4],po[8],po[16],nez,prop); return nez||prop; }

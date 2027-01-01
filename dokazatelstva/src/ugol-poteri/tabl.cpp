// К ugol-poteri.md, раздел 7: таблицы I(h,q), R1(h,q) прямым перебором всех рисунков из h дыр на местах 1..M (вторая программа, без отсечения).
// Запуск: ./tabl h M k RZ, например ./tabl 3 125 587 125. Сверять с выводом shag. При h = 4, M = 125 идёт минуту.
// Цена куска считается прямо по рисунку, кусков длиннее, чем позволяет размах RZ, не бывает, если цена превысила l внутри размаха.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int k,RZ,M,h; int X[10]; bool D[700]; double Im[12],Rm[12]; int Ix[12][10],Rx[12][10]; ll cnt=0;
// вернуть I и R1 для рисунка (лучшие j0 отдельно)
void ocen(double&I,double&R){ I=1e9;R=-1e9; int mx=h?X[h-1]:0;
  for(int j0=0;j0<=mx+1;j0++){ if(D[j0]||D[j0+1]||D[j0+2])continue; int hb=0; while(hb<h&&X[hb]<j0)hb++; int i0=j0-hb,h1=h-hb; int Le=8+2*i0-h1,L2=8+2*(i0+1)-h1,l=Le+L2; if(Le<0||L2<0){I=-1;continue;}
    // N мест стоят cena(N)=число свободных e+j, 2<=j<=N+1
    double ro=1; int c=0; bool ok=false; for(int N=1;j0+N+1<=RZ;N++){ c+=!D[j0+N+1]; if(c>l){ok=true;break;} ro=max(ro,(double)N/c);} if(!ok)continue;
    double i=ro*l+1; I=min(I,i); R=max(R,k-4.5-1.5*i0-i-2-j0); } }
void rec(int i,int ot){ if(i==h){ cnt++; double I,R; ocen(I,R); int q=0; while(D[2*q+1])q++; if(I>Im[q]){Im[q]=I;copy(X,X+h,Ix[q]);} if(R<Rm[q]){Rm[q]=R;copy(X,X+h,Rx[q]);} return; }
  for(int z=ot;z<=M;z++){ X[i]=z;D[z]=1; rec(i+1,z+1); D[z]=0; } }
int main(int c,char**v){ h=atoi(v[1]);M=atoi(v[2]);k=atoi(v[3]);RZ=atoi(v[4]); for(int q=0;q<12;q++){Im[q]=-1e9;Rm[q]=1e9;} rec(0,1);
  for(int q=0;q<=h;q++){ printf("T %d %d %.4f %.4f |",h,q,Im[q],Rm[q]); for(int i=0;i<h;i++)printf(" %d",Ix[q][i]); printf(" |"); for(int i=0;i<h;i++)printf(" %d",Rx[q][i]); puts(""); } fprintf(stderr,"h %d рисунков %lld\n",h,cnt); }

// К krajnyaya-stroka.md: проверка лемм 19 и 21.
// Леммы 19 и 21. ./klass19 N : лемма 19, полный перебор класса столбцов 0..N без потерь строки c (строки 0, d, 2d свободны; внутри класса шаг 1).
// ./klass19 sluch зерно секунды : лемма 21 на случайных строках с потерями.
// Место: пусто (столбец занят), разность или сумма (столбец свободен). Свободный столбец n накрыт на строке d: q(n-1) или r(n+1), на строке 2d: q(n-2) или r(n+2). Места правее N не проверяем.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; int N,s[64],qm[3]; ll uz=0,pl1=0,pl2=0,odin=0; int Q(int n){return n<0?qm[-n]:s[n]==1;} int R(int n){return s[n]==2;}
void itog(){ uz++; int novaya=-1,posl=-1,n1=-1; for(int n=0;n<=N;n++)if(Q(n)){posl=n; if(n>=2&&!Q(n-1)&&!Q(n-2)){ if(novaya>=0)pl1++; novaya=n;} else n1=n;} if(novaya>=0&&posl!=novaya)pl1++; int z=0; for(int n=0;n<n1;n++)z+=s[n]==0; pl2+=z>1; odin+=z==1; }
void rec(int n){ if(n>N){itog();return;} for(int v=0;v<3;v++){ s[n]=v; if(n>=1&&s[n-1]&&!Q(n-2)&&!R(n))continue; if(n>=2&&s[n-2]&&!Q(n-4<-2?-2:n-4)&&!R(n)&&n-4>=-2)continue; rec(n+1);} }
int main(int c,char**v){ if(string(v[1])!="sluch"){ N=atoi(v[1]); for(int m=0;m<4;m++){qm[1]=m&1;qm[2]=m>>1;rec(0);} printf("класс 0..%d: узоров %lld, новая разность не последняя %lld, больше одного занятого %lld (ровно один %lld)\n",N,uz,pl1,pl2,odin); return 0; }
 mt19937_64 G(atoi(v[2])); auto ur=[&]{return (G()>>11)*0x1.0p-53;}; double TT=atof(v[3]); auto t0=chrono::steady_clock::now(); ll n=0,pl=0,ra=0,po=0; while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<TT){ int d=1+G()%5,W=8*d+G()%200,O=2*d; vector<char>q(W+O+1),r(W+2*d+1),e(W+1); double pq=ur(),pl0=ur()<.5?0:ur()*.02; for(int i=0;i<O;i++)q[i]=ur()<pq; // q[x+O]
   int L=0; for(int x=0;x<=W;x++){ bool R0=r[x]; bool mozh_q=ur()<pq; if(!R0&&mozh_q)q[x+O]=1; if(R0&&ur()<pl0)q[x+O]=1; bool est=q[x+O]||R0; bool nado_d=!q[x-d+O],nado_2=!q[x-2*d+O]; e[x]=est&&!(ur()<pl0)&&((!nado_d&&!nado_2)||true); if(e[x]){ if(nado_d)r[x+d]=1; if(nado_2)r[x+2*d]=1; } L+=q[x+O]+R0-e[x]; }
   int D=0,Mx=0,Rn=0; for(int u=0;u<2*d;u++){int z=0;for(int x=u;x<=W;x+=2*d)z+=q[x+O];Mx=max(Mx,z);D+=z;} for(int w=1;w<=2*d;w++)Rn+=q[O-w]; n++; ll g=(ll)(Rn+3*L)*Mx+3*d+L; pl+=D>g; ra+=D==g; po+=D>(ll)Rn*Mx+3*d; }
 printf("лемма 21: строк %lld, нарушений %lld, равенств %lld; порча (без 3L): %lld\n",n,pl,ra,po); }

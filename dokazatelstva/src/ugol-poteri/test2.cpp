// К ugol-poteri.md, раздел 5: лемма о кусках при d = 1, полный перебор полоски. Запуск: ./test2 w h, например ./test2 8 5 (3 секунды), ./test2 10 5 (минута).
// Столбцы 0..w (любые), строки 0,1,2 свободны, строки 3..h любые, разности любые, суммы ровно нужные.
// Утверждение: мест во внутренних кусках разностей на строке 0 не больше ro*(R0+R1)+1, ro = max N/цена(N), N до самого длинного куска (шаг d=1).
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ int w=atoi(v[1]),h=atoi(v[2]); ll n=0,pl=0,ra=0,p1=0,p2=0,p3=0,dl=0; map<int,ll> nm;
 for(int Fm=0;Fm<(1<<(h-2));Fm++){ int F=7|(Fm<<3); for(int E=0;E<(1<<(w+1));E++) for(int Vm=0;Vm<(1<<(w+h+1));Vm++){ // бит i: разность i-w
   // строки: место x на строке y имеет разность y-x -> бит y-x+w
   unsigned U=0; // суммы 0..w+h
   for(int y=0;y<=h;y++)if(F>>y&1){ unsigned m=0; for(int x=0;x<=w;x++)if((E>>x&1)&&!(Vm>>(y-x+w)&1))m|=1u<<x; U|=m<<y; }
   int sum=0,NM=0; int q0=0; unsigned Q=0; for(int x=0;x<=w;x++)if(Vm>>(w-x)&1)Q|=1u<<x; for(int z=2;z<=w;z++)if((Q>>z&1)&&!(Q>>(z-2)&1)){ int N=0; while(z+2*N<=w&&(Q>>(z+2*N)&1))N++; sum+=N; NM=max(NM,N);} if(!NM||NM+1>h)continue;
   int R0=__builtin_popcount(Q)+__builtin_popcount(U&((2u<<w)-1))-__builtin_popcount(E); int R1=0; for(int x=0;x<=w;x++)R1+=(Vm>>(1-x+w)&1)+(U>>(x+1)&1)-(E>>x&1);
   int cc=0; int a=1,b=1; for(int N=1;N<=NM;N++){cc+=F>>(N+1)&1; if(N*b>a*cc){a=N;b=cc;}} int l=R0+R1; n++; nm[NM]++; pl+=b*(sum-1)>a*l; ra+=b*(sum-1)==a*l; p1+=b*sum>a*l; p2+=sum-1>l; p3+=b*(sum-1)>a*R0; } }
 printf("w %d h %d: случаев %lld, нарушений %lld, равенств %lld; порчи: без +1 %lld, ro=1 %lld, без строки 1 %lld; длины:",w,h,n,pl,ra,p1,p2,p3); for(auto[q,x]:nm)printf(" %d:%lld",q,x); puts(""); }

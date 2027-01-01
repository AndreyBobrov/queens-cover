// К kraj-bez-progressij.md, теорема 6б: потери длинного куска и занятых столбцов лежат в разных клетках. Полный перебор полоски. Запуск: ./polosa6 w r, например ./polosa6 9 4
// столбцы 0..w любые, свободны ровно строки 0..r-1, разности любые, суммы ровно нужные.
// Заодно печатает самый длинный внутренний кусок при данных потерях l = R0+R1.
// 6б: (единицы длинного куска одной чётности) + (занятые столбцы под хвостом другой чётности на строках 0 и 1) <= R0+R1.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ int w=atoi(v[1]),r=atoi(v[2]),h=r-1; map<pair<int,int>,ll> dl; ll n=0,pl=0,ra=0,po=0; int full=(2<<w)-1;
 for(int E=0;E<=full;E++) for(int Vm=0;Vm<(1<<(w+h+1));Vm++){ unsigned U=0; unsigned Q=0; for(int x=0;x<=w;x++)if(Vm>>(w-x)&1)Q|=1u<<x; int R0=__builtin_popcount(Q)-__builtin_popcount(E); if(R0>h+1)continue;
   for(int y=0;y<=h;y++){ unsigned m=0; for(int x=0;x<=w;x++)if((E>>x&1)&&!(Vm>>(y-x+w)&1))m|=1u<<x; U|=m<<y; }
   R0+=__builtin_popcount(U&full); int R1=__builtin_popcount((U>>1)&full)-__builtin_popcount(E); for(int x=0;x<=w;x++)R1+=Vm>>(1-x+w)&1; int l=R0+R1; 
   for(int z=2;z<=w;z++)if((Q>>z&1)&&!(Q>>(z-2)&1)){ int N=0; while(z+2*N<=w&&(Q>>(z+2*N)&1))N++; int posl=z+2*(N-1); auto&a=dl[{l,N}]; a++; 
      int ed=min(N+1,h)-1; if(posl==w)ed=min(N,h)-1; int s=1-z%2; if(ed<1)continue; int m=0,zan=0; // хвост другой чётности
      while(s+2*m<=w&&(Q>>(s+2*m)&1)){ int x=s+2*m; zan+=!(E>>x&1); if(x+1<=w)zan+=!(E>>(x+1)&1); m++; } if(!m)continue; n++; pl+=ed+zan>l; ra+=ed+zan==l; po+=ed+zan>l-1; } }
 printf("w %d строк %d. Наибольший кусок при потерях l:",w,r); map<int,int>mx; for(auto&[k,x]:dl)mx[k.first]=max(mx[k.first],k.second); for(auto[l,N]:mx)if(l<=r+1)printf(" l=%d:%d",l,N); printf("\n6б: случаев %lld, нарушений %lld, равенств %lld, порча (l-1) %lld\n",n,pl,ra,po); }

// К posle-promezhutka.md, лемма о блоке: полный перебор. ./blok n : блок длины n (места 0..n, x=0, y=n). Разностей нет в месте 0, сумм нет в месте n.
// V, U: где внутри блока заняты разности и суммы; J: какие шаги 2..n свободны (0 и 1 свободны всегда, дальше n все); O: занятые середины, ровно вынужденные.
// K число занятых разностей и сумм внутри, L = 2K-2n+1+|O| потери двух строк в блоке. ro = max N/c(N) по N с c(N) <= L. Проверяется K <= ro*L при ro >= 2 и при сплошной решётке.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ int n=atoi(v[1]); ll sl=0,pl=0,ra=0,s1=0,p1=0,r1=0,sm=0,pm=0,otr=0; string pr; int m=1<<(n-1);
 for(int J=0;J<m;J++){ auto sv=[&](int j){return j<2||j>n||(J>>(j-2)&1);}; // бит j-2
  for(int a=0;a<m;a++)for(int b=0;b<m;b++){ unsigned V=(unsigned)a<<1,U=(unsigned)b<<1; // места 1..n-1
   unsigned long long O=0; for(int i=0;i<n;i++)if(!(V>>i&1))for(int k=i?i:1;k<=n;k++)if((k==n||!(U>>k&1))&&sv(k-i))O|=1ull<<(i+k); O&=~1ull; O&=(1ull<<(2*n))-1;
   int K=__builtin_popcount(V)+__builtin_popcount(U),L=2*K-2*n+1+__builtin_popcountll(O); if(L<0){otr++;continue;}
   int P=1,Qq=1,cc=0; bool bes=false; for(int N=1;;N++){ cc+=sv(N+1); if(cc>L)break; if(!cc){bes=true;break;} if(N*Qq>P*cc){P=N;Qq=cc;} if(N>n+2*L+5)break; }
   if(bes)continue; bool pol=J==m-1; if(pol){s1++;p1+=K>L;r1+=K==L;} if(P>=2*Qq){sl++;pl+=K*Qq>P*L;ra+=K*Qq==P*L;} else if(!pol){ sm++; if(K*Qq>P*L){pm++; if(pr.empty()){ char z[200]; sprintf(z,"n=%d, разности в местах",n); pr=z; for(int i=1;i<n;i++)if(V>>i&1)pr+=" "+to_string(i); pr+=", суммы в"; for(int i=1;i<n;i++)if(U>>i&1)pr+=" "+to_string(i); pr+=", свободные шаги"; for(int j=0;j<=n;j++)if(sv(j))pr+=" "+to_string(j); pr+=", K="+to_string(K)+" L="+to_string(L)+" ro="+to_string(P)+"/"+to_string(Qq);} } } } }
 printf("n=%d. ro>=2: случаев %lld, нарушений %lld, равенств %lld. Сплошная: %lld, нарушений %lld, равенств %lld. 1<ro<2: %lld, нарушений K<=ro*L %lld. L<0: %lld\n",n,sl,pl,ra,s1,p1,r1,sm,pm,otr); if(!pr.empty())puts(("  пример при 1<ro<2: "+pr).c_str()); }

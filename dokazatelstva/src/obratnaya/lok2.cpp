// Полный перебор леммы 1, 2 и своего усиления на полоске: строки 0..h-1 (c=0), столбцы 0..W (a=0,b=W).
// u[i]=1[i in U], i=0..W+h-1 ; v[j]=1[ -j in V] c - x = -x -> место x ; разности y-x: места x-y от -(h-1) до W.
// E берётся наибольшим (потери убывают с ростом E), нужно a,b in E.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <cstdint>
using namespace std;
int main(int c,char**a){int W=atoi(a[1]),h=atoi(a[2]);int nu=W+h,nv=W+h;uint64_t cnt=0,brk=0;
 long bad1=0,bad1noL1=0,bad1noPlus=0,bad2=0,bad2s=0,badN=0,badNnoA=0,badNno2=0,badTot=0;int minsl1=99,minslT=99,maxN=0;
 long vA=0,vAn=0,vAm=0,vP=0,vPm=0,ryad=0,vR=0,vRm=0;int minP[40];for(int i=0;i<40;i++)minP[i]=99;
 uint32_t full=(1u<<(W+1))-1;
 for(uint32_t u=0;u<(1u<<nu);u++)for(uint32_t v=0;v<(1u<<nv);v++){
  // место x на строке y: сумма бит x+y в u; разность: место x-y -> бит x-y+h-1 в v
  uint32_t E=full;for(int y=0;y<h;y++)E&=(u>>y)|(v>>(h-1-y));
  if(!(E&1)||!(E>>W&1))continue;cnt++;
  uint32_t u0=u&full,v0=(v>>(h-1))&full,u1=(u>>1)&full,v1=(v>>(h-2))&full;
  uint32_t A=u0&v0,B=(u0^v0)&~E, A1=u1&v1,B1=(u1^v1)&~E; // потери 2 если A и не E
  uint32_t A2=u0&v0&~E,A12=u1&v1&~E;
  int L=__builtin_popcount(A)+__builtin_popcount(B)+__builtin_popcount(A2);
  int L1=__builtin_popcount(A1)+__builtin_popcount(B1)+__builtin_popcount(A12);
  uint32_t los=A|B,los1=A1|B1;
  int nb=0,tot=0,sm=0;bool dolg=false;
  for(int q=0;q<=W-2;q++)if((u0>>q&1)&&!(u0>>(q+2)&1)){nb++;brk++;int N=0,P=0,P1=0;int x=q;int S=0,S1=0;auto r0=[&](int x){return int(u0>>x&1)+int(v0>>x&1)-int(E>>x&1);};auto r1=[&](int x){return int(u1>>x&1)+int(v1>>x&1)-int(E>>x&1);};
    for(;x>=0&&(u0>>x&1);x-=2){N++;S+=r0(x);if(x>=1)S1+=r1(x-1);P+=los>>x&1;if(x>=1)P1+=los1>>(x-1)&1;}
    int xN=x+2;tot+=N;maxN=max(maxN,N);
    int m=min(N,h-1)/2; if(2*P<m)bad2++; if(2*P<m+1)bad2s++;
    if(N<40)minP[N]=min(minP[N],P);
    int M=min(N+1,h-1)-1; // зарядов j=2..min(N+1,h-1)
    int ex=(xN==0&&N+1<=h-1)?1:0;
    if(S+S1+ex<M)vA++;if(S+S1<M)vAn++;if(S+S1+ex<M+1)vAm++;if(S<m)vP++;if(S<m+1)vPm++;if(N>h-2)dolg=true;else sm+=N; if(2*P+P1+ex<M)badN++; if(2*P+P1<M)badNnoA++; if(P+P1+ex<M)badNno2++;
  }
  if(!dolg){ryad++;if(sm>L+L1+1)vR++;if(sm>L+L1)vRm++;}int s=L+L1+1-nb;minsl1=min(minsl1,s);if(s<0)bad1++;if(L+1<nb)bad1noL1++;if(L+L1<nb)bad1noPlus++;
  (void)tot;(void)badTot;(void)minslT;
 }
 printf("W=%d h=%d накрытий %lu кусков %lu | A: %ld, испорч без [a] %ld, +1 %ld | половина: %ld, испорч +1 %ld | ряд (%ld): %ld, испорч без +1 %ld\n",W,h,cnt,brk,vA,vAn,vAm,vP,vPm,ryad,vR,vRm);}
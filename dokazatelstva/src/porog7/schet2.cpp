// независимый счёт раздела 4: прямой перебор всех целых delta (без выпуклости), всех b и всех c  запуск: ./schet2 15000000 (аргументы: k)
#include <bits/stdc++.h>
using namespace std; typedef long double ld;
int main(int argc,char**argv){
 int D1s[5]={1,30,30,64,64},Ks[5]={50,25,25,20,20};
 for(int z=1;z<argc;z++){ long long k=atoll(argv[z]); ld n=4*(ld)k+1; ld T[5];
  auto Z=[&](ld R,int p,int q,long long D)->ld{ // max по целым delta>=D от min допустимых оценок
    ld best=0; ld lim=0.002L*n;
    for(long long d=D;;d++){ ld per=2*(ld)k/d+1; ld II=2*(ld)(4+q)*per; ld v=II;
      if(d<=lim){ ld Psi=(4.31L*d*(d+1)<n)?23*(ld)d+3*p+30:51*(ld)d+3*p+60; v=min(v,R*per+2*Psi+d);} 
      best=max(best,v); if(II<=best) break; } // II убывает: дальше не больше
    return best; };
  for(int L=0;L<5;L++){ ld b0=0; int wb=0; 
    for(int b=1;b<=D1s[L];b++){ long long D3=Ks[L]*(4+b); int c=b+D3; // оценка возрастает по c
      ld t=L+Z(L,0,b,D1s[L])+Z(L,0,c,D1s[L]+D3)+Z(8+2*b,b,c,D3); if(t>b0){b0=t;wb=b;} }
    T[L]=b0; printf("k=%lld L=%d m/k<=%.5Lf (b=%d)\n",k,L,b0/k,wb); }
  ld s=0; for(int i=0;i<5;i++)for(int j=0;i+j<5;j++) s=max(s,T[i]+T[j]); printf("k=%lld сумма %.5Lf k, запас до k-94: %.1Lf\n",k,s/k,(ld)k-94-s); fflush(stdout);
 }}

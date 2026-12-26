// The same estimate as "ocenka 1 SHOW m" for distinct labels, about ten times faster (ostatok.h). A start without a fractional solution is given up early and reported with residual 99.
// args: SHOW    stdin lines: id k |U| U.. |V| V.. |A| A..    output: id lnN residual, u v p for every pair with p > SHOW, -1, multipliers of the magnitudes 1..k
#include <cstdio>
#include <cstdlib>
#include "ostatok.h"
int main(int ac,char**av){ const double show=ac>1?atof(av[1]):.001; char id[64]; int k,a;
  while(scanf("%63s %d %d",id,&k,&a)==3){ std::vector<int> U(a),V,cap(k+1,2);cap[0]=0;for(int&x:U)if(scanf("%d",&x)!=1)return 2;if(scanf("%d",&a)!=1)return 2;V.resize(a);for(int&x:V)if(scanf("%d",&x)!=1)return 2;if(scanf("%d",&a)!=1)return 2;for(int i=0,x;i<a;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
    Ostatok o;o.solve(k,U,V,cap,nullptr,[](int,int){return true;},1e-6,60,-50); if(o.early)o.res=99; if(o.res>=.0005){printf("%s %.1f %.4f -1\n",id,o.lnN,o.res);continue;}
    printf("%s %.1f %.4f",id,o.lnN,o.res);for(size_t e=0;e<o.p.size();e++)if(o.p[e]>show)printf(" %d %d %.3g",U[o.eu[e]],V[o.ev[e]],o.p[e]);printf(" -1");for(int m=1;m<=k;m++)printf(" %.3f",cap[m]>0?o.lm[m]:0.);puts("");fflush(stdout); } }

// How many solutions for the pairs should a start have? The maximum-entropy estimate of ostatok.h with two corrections: dependent constraints are left out of the determinant,
// a constraint nearly settled by the others counts with probability 1, not more,
// and every row, column and magnitude gets the exact probability of its count (Poisson-binomial) instead of the normal curve. COUNT=seconds: also count all solutions exactly (small boards).
// stdin lines as for ocenka2: id k |U| U.. |V| V.. |A| A..    output: id k pairs, old lnN, corrected lnN, span [, ln of the exact number]
#include <cstdio>
#include <cstdlib>
#include <chrono>
#include <array>
#define OSTATOK_MU 1e-8
#include "ostatok.h"
using namespace std; typedef vector<int> vi;
struct Cnt{ vector<vi> in; vector<array<int,4>> op; vi need,av; vector<char> on; double n=0,lim; chrono::steady_clock::time_point t0; bool over=false; long nodes=0;
  void rec(int left){ if(over)return; if(!left){n++;return;} if(!(++nodes&4095)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim){over=true;return;}
    int b=-1; double bs=1e9; for(size_t c=0;c<need.size();c++)if(need[c]>0){ if(av[c]<need[c])return; double s=need[c]==1?av[c]:av[c]*(av[c]-1)/2.; if(s<bs){bs=s;b=c;} }
    int o=-1; for(int e:in[b])if(on[e]){o=e;break;} vi off; auto kill=[&](int e){ if(!on[e])return; on[e]=0; off.push_back(e); for(int c:op[e])av[c]--; };
    kill(o); for(int c:op[o])need[c]--; for(int c:op[o])if(!need[c])for(int e:in[c])kill(e); rec(left-1); for(int c:op[o])need[c]++;
    while(off.size()>1){int e=off.back();off.pop_back();on[e]=1;for(int c:op[e])av[c]++;} rec(left); on[o]=1; for(int c:op[o])av[c]++; } };
int main(){ char id[64]; int k,a; while(scanf("%63s %d %d",id,&k,&a)==3){ vi U(a),V,cap(k+1,2);cap[0]=0;for(int&x:U)if(scanf("%d",&x)!=1)return 2;if(scanf("%d",&a)!=1)return 2;V.resize(a);for(int&x:V)if(scanf("%d",&x)!=1)return 2;if(scanf("%d",&a)!=1)return 2;for(int i=0,x;i<a;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
  Ostatok o; o.solve(k,U,V,cap,nullptr,[](int,int){return true;},1e-6,80,-1e9); if(o.res>=.0005){printf("%s %d %zu no fractional solution, residual %.4f\n",id,k,U.size(),o.res);fflush(stdout);continue;}
  const int N=U.size(),R=2*N+k+1,E=o.p.size(); vi want(R,1); for(int m=0;m<=k;m++)want[2*N+m]=cap[m]; vector<vector<double>> S(R); for(int i=0;i<R;i++)S[i].assign(i+1,0.); vector<vector<double>> P(R); double H=0;
  for(int e=0;e<E;e++){ const double p=o.p[e],w=p*(1-p); if(p>1e-300&&p<1)H-=p*log(p)+(1-p)*log1p(-p); int c[4]={o.eu[e],N+o.ev[e],2*N+o.es[e],2*N+o.ed[e]}; for(int i=0;i<4;i++){P[c[i]].push_back(p);for(int j=0;j<4;j++)if(c[j]<c[i]||i==j)S[c[i]][c[j]]+=w;} }
  double ld=0; int rank=0; vector<double> d0(R); for(int i=0;i<R;i++)d0[i]=S[i][i];
  for(int j=0;j<R;j++){ double y=S[j][j]; for(int t=0;t<j;t++)y-=S[j][t]*S[j][t]; if(y<1e-7*max(d0[j],1e-3)){for(int r=j;r<R;r++)S[r][j]=0;continue;} rank++; ld+=max(0.,log(2*M_PI*y)); y=sqrt(y); S[j][j]=y; for(int r=j+1;r<R;r++){double z=S[r][j];const double*A=S[r].data(),*B=S[j].data();for(int t=0;t<j;t++)z-=A[t]*B[t];S[r][j]=z/y;} }
  double loc=0; for(int c=0;c<R;c++)if(want[c]>0){ vector<double> f(want[c]+1,0.);f[0]=1;double v=0; for(double p:P[c]){for(int q=want[c];q>0;q--)f[q]=f[q]*(1-p)+f[q-1]*p;f[0]*=1-p;v+=p*(1-p);} if(v>1e-9)loc+=log(f[want[c]])+max(0.,.5*log(2*M_PI*v)); }
  printf("%s %d %d old %.1f corrected %.1f span %.1f constraints %d rank %d",id,k,N,o.lnN,H-.5*ld+loc,o.spread,R,rank);
  if(getenv("COUNT")){ Cnt C; C.lim=atof(getenv("COUNT")); C.t0=chrono::steady_clock::now(); C.need=want; C.av.assign(R,0); C.in.resize(R); for(int e=0;e<E;e++){ if(o.es[e]==o.ed[e]&&cap[o.es[e]]<2)continue; array<int,4> c={o.eu[e],N+o.ev[e],2*N+o.es[e],2*N+o.ed[e]}; C.op.push_back(c); for(int x:c){C.in[x].push_back(C.op.size()-1);C.av[x]++;} } C.on.assign(C.op.size(),1); C.rec(N); printf(" exact %s%.0f ln %.1f",C.over?"at least ":"",C.n,C.n?log(C.n):-1.); }
  puts(""); fflush(stdout); } }

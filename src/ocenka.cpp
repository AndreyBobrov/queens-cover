// Estimate ln(number of matchings) for an instance by maximum entropy with a Gaussian correction.
// stdin lines: id k |U| U.. |V| V.. |A| A..   (A = coordinate magnitudes used by the core, one entry per use)
// output: id lnN  max-residual   (residual > 0.01 means no fractional solution was reached: probably infeasible)
#pragma GCC optimize("O3,fast-math")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){ double wt=argc>1?atof(argv[1]):1,show=argc>2?atof(argv[2]):0; bool wgt=argc>3,mul=argc>3&&argv[3][0]=='m'; // show: also list the pairs "u v" whose weight in the fractional solution exceeds it (with a third argument the weight follows; if it is "m", a list "-1 multiplier of every magnitude 1..k" comes after the pairs)
  char id[64]; int k,a,b,c; // wt: weight of one listed label (0.5 for symmetrised signed labels)
  while(scanf("%63s %d %d",id,&k,&a)==3){ vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&b)!=1)return 2; vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2;
    if(scanf("%d",&c)!=1)return 2; vector<int>want(k+1,2); want[0]=0; for(int i=0,x;i<c;i++){if(scanf("%d",&x)!=1)return 2; want[x]--;}
    map<int,int>cu,cv; for(int x:U)cu[x]++; for(int x:V)cv[x]++; vector<double>t; map<int,int>iu,iv,im; for(auto&p:cu){iu[p.first]=t.size();t.push_back(wt*p.second);} for(auto&p:cv){iv[p.first]=t.size();t.push_back(wt*p.second);} for(int m=1;m<=k;m++) if(want[m]){im[m]=t.size();t.push_back(want[m]);}
    int R=t.size(); vector<array<int,4>>E; for(auto&p:cu)for(auto&q:cv){int u=p.first,v=q.first;if((u^v)&1)continue;int s=(u+v)/2,d=abs(u-v)/2;if(s<1||s>k||d<1||!want[s]||!want[d])continue;E.push_back({iu[u],iv[v],im[s],im[d]});}
    vector<double>l(R,0.0),g(R),H(R*R),x(R),pr(E.size()); double mu=1e-6; for(int i=0;i<(int)cu.size();i++) l[i]=-3;
    auto dual=[&](const vector<double>&y){double f=0;for(auto&e:E){double z=y[e[0]]+y[e[1]]+y[e[2]]+y[e[3]];f+=z>30?z:log1p(exp(z));}for(int i=0;i<R;i++)f-=y[i]*t[i]-0.5*mu*y[i]*y[i];return f;};
    auto chol=[&](vector<double>&A)->double{double ld=0;for(int j=0;j<R;j++){double*Aj=&A[j*R];double s=Aj[j];for(int q=0;q<j;q++)s-=Aj[q]*Aj[q];if(s<1e-12)s=1e-12;double r=sqrt(s);Aj[j]=r;ld+=2*log(r);for(int i=j+1;i<R;i++){double*Ai=&A[i*R];double w=Ai[j];for(int q=0;q<j;q++)w-=Ai[q]*Aj[q];Ai[j]=w/r;}}return ld;};
    double f=dual(l),ld=0,res=0; 
    for(int it=0;it<60;it++){ fill(H.begin(),H.end(),0);for(int i=0;i<R;i++)g[i]=t[i]-mu*l[i]; for(size_t q=0;q<E.size();q++){auto&e=E[q];double z=l[e[0]]+l[e[1]]+l[e[2]]+l[e[3]],p=1/(1+exp(-z)),w=p*(1-p);pr[q]=p;for(int i:e){g[i]-=p;for(int j:e)H[i*R+j]+=w;}}
      res=0;for(int i=0;i<R;i++)res=max(res,fabs(g[i])); for(int i=0;i<R;i++)H[i*R+i]+=mu; ld=chol(H); if(res<1e-6)break;
      for(int i=0;i<R;i++){double s=g[i];for(int q=0;q<i;q++)s-=H[i*R+q]*x[q];x[i]=s/H[i*R+i];} for(int i=R-1;i>=0;i--){double s=x[i];for(int q=i+1;q<R;q++)s-=H[q*R+i]*x[q];x[i]=s/H[i*R+i];}
      double sl=0;for(int i=0;i<R;i++)sl+=g[i]*x[i]; double st=1;vector<double>y(R);for(;;){for(int i=0;i<R;i++)y[i]=l[i]+st*x[i];double nf=dual(y);if(nf<=f-1e-4*st*sl||st<1e-9){l=y;f=nf;break;}st/=2;} if(sl<1e-10)break; }
    double S=0,mr=0;vector<double>ax(R,0);for(size_t q=0;q<E.size();q++){double p=pr[q];if(p>1e-300&&p<1)S-=p*log(p)+(1-p)*log1p(-p);for(int i:E[q])ax[i]+=p;}for(int i=0;i<R;i++)mr=max(mr,fabs(ax[i]-t[i]));
    printf("%s %.1f %.4f",id,S-0.5*(ld+R*log(2*M_PI)),mr); if(show>0){vector<int>lu,lv;for(auto&p:cu)lu.push_back(p.first);for(auto&p:cv)lv.push_back(p.first);for(size_t q=0;q<E.size();q++)if(pr[q]>show){printf(" %d %d",lu[E[q][0]],lv[E[q][1]-(int)lu.size()]);if(wgt)printf(" %.3g",pr[q]);} if(mul){printf(" -1");for(int m=1;m<=k;m++)printf(" %.3f",im.count(m)?l[im[m]]:0.);}} puts("");fflush(stdout);} }

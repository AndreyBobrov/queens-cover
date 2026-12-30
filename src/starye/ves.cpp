// How much of a line set must stay outside the quarter-turn symmetry? Maximum entropy as in ocenka.cpp, with two kinds of objects:
// a symmetric couple {u,v} (the pairs (u,v) and (v,u) together) and a single pair (u,v), which costs lambda. For large lambda the total weight of
// single pairs tends to the least size of a knot (fractional bound). The weights of the single pairs show where the knot wants to be.
// args: lambda threshold.  stdin line: id k |U| U.. |V| V.. |A| A..   output: id weight_of_singles residual  u v weight ...
#pragma GCC optimize("O3,fast-math")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){ double lam=atof(argv[1]),thr=atof(argv[2]); char id[64]; int k,a,b,c;
  while(scanf("%63s %d %d",id,&k,&a)==3){ vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&b)!=1)return 2; vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&c)!=1)return 2; vector<int>want(k+1,2);want[0]=0;for(int i=0,x;i<c;i++){if(scanf("%d",&x)!=1)return 2;want[x]--;}
    map<int,int>iu,iv,im; vector<double>t; for(int x:U){if(!iu.count(x)){iu[x]=t.size();t.push_back(0);}t[iu[x]]++;} for(int x:V){if(!iv.count(x)){iv[x]=t.size();t.push_back(0);}t[iv[x]]++;} for(int m=1;m<=k;m++)if(want[m]>0){im[m]=t.size();t.push_back(want[m]);} int R=t.size();
    struct Ed{array<int,6>i;array<double,6>w;int n;double bias;int u,v;}; vector<Ed>E; for(auto&p:iu)for(auto&q:iv){int u=p.first,v=q.first;if((u^v)&1)continue;int s=(u+v)/2,d=abs(u-v)/2;if(s<1||s>k||d<1||!im.count(s)||!im.count(d))continue;
      E.push_back({{p.second,q.second,im[s],im[d],0,0},{1,1,1,1,0,0},4,-lam,u,v}); if(u<v&&iv.count(u)&&iu.count(v)&&want[s]==2&&want[d]==2)E.push_back({{p.second,iv[u],iu[v],q.second,im[s],im[d]},{1,1,1,1,2,2},6,0,-1,-1});}
    vector<double>l(R,0.),g(R),H((size_t)R*R),x(R),y(R),pr(E.size()); double mu=1e-7,f=0,res=0; for(auto&p:iu)l[p.second]=-2;
    auto dual=[&](const vector<double>&w){double r=0;for(auto&e:E){double z=e.bias;for(int j=0;j<e.n;j++)z+=e.w[j]*w[e.i[j]];r+=z>30?z:log1p(exp(z));}for(int i=0;i<R;i++)r-=w[i]*t[i]-.5*mu*w[i]*w[i];return r;}; f=dual(l);
    for(int it=0;it<100;it++){ fill(H.begin(),H.end(),0);for(int i=0;i<R;i++)g[i]=t[i]-mu*l[i];for(size_t q=0;q<E.size();q++){auto&e=E[q];double z=e.bias;for(int j=0;j<e.n;j++)z+=e.w[j]*l[e.i[j]];double p=1/(1+exp(-z)),w=p*(1-p);pr[q]=p;for(int i=0;i<e.n;i++){g[e.i[i]]-=p*e.w[i];for(int j=0;j<e.n;j++)H[(size_t)e.i[i]*R+e.i[j]]+=w*e.w[i]*e.w[j];}}
      res=0;for(int i=0;i<R;i++)res=max(res,fabs(g[i]));if(res<1e-6)break;for(int i=0;i<R;i++)H[(size_t)i*R+i]+=mu; for(int j=0;j<R;j++){double*A=&H[(size_t)j*R];double s=A[j];for(int q=0;q<j;q++)s-=A[q]*A[q];if(s<1e-12)s=1e-12;double r=sqrt(s);A[j]=r;for(int i=j+1;i<R;i++){double*B=&H[(size_t)i*R];double w=B[j];for(int q=0;q<j;q++)w-=B[q]*A[q];B[j]=w/r;}}
      for(int i=0;i<R;i++){double s=g[i];for(int q=0;q<i;q++)s-=H[(size_t)i*R+q]*x[q];x[i]=s/H[(size_t)i*R+i];}for(int i=R-1;i>=0;i--){double s=x[i];for(int q=i+1;q<R;q++)s-=H[(size_t)q*R+i]*x[q];x[i]=s/H[(size_t)i*R+i];} double sl=0;for(int i=0;i<R;i++)sl+=g[i]*x[i];double st=1;for(;;){for(int i=0;i<R;i++)y[i]=l[i]+st*x[i];double nf=dual(y);if(nf<=f-1e-4*st*sl||st<1e-9){l=y;f=nf;break;}st/=2;}if(sl<1e-11)break;}
    double w=0;for(size_t q=0;q<E.size();q++)if(E[q].u>=0)w+=pr[q];printf("%s %.2f %.5f",id,w,res);for(size_t q=0;q<E.size();q++)if(E[q].u>=0&&pr[q]>thr)printf(" %d %d %.3g",E[q].u,E[q].v,pr[q]);puts("");fflush(stdout);} }

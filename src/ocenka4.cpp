// Maximum-entropy estimate on the whole board, no symmetry assumed.
// stdin lines: id, then four lists (columns, rows, differences y-x, sums x+y), each as: length, then label count label count ...
// output: id lnN residual   (residual clearly above 0 means no fractional solution was reached)
#include <cstdio>
#include <cmath>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
using namespace std;
int main(int argc,char**){ // with an argument: also print an integer certificate of impossibility when one is found
 char id[64];while(scanf("%63s",id)==1){map<int,int>ix[4];vector<double>t;for(int f=0;f<4;f++){int n;if(scanf("%d",&n)!=1)return 2;for(int i=0;i<n;i++){int l;double c;if(scanf("%d %lf",&l,&c)!=2)return 2;ix[f][l]=t.size();t.push_back(c);}}
  int R=t.size();vector<array<int,4>>E;for(auto&x:ix[0])for(auto&y:ix[1]){auto d=ix[2].find(y.first-x.first),s=ix[3].find(y.first+x.first);if(d!=ix[2].end()&&s!=ix[3].end())E.push_back({x.second,y.second,d->second,s->second});}
  vector<double>l(R,0.0),g(R),H((size_t)R*R),x(R),pr(E.size());double mu=1e-6;for(auto&p:ix[0])l[p.second]=-4;
  auto dual=[&](const vector<double>&y){double f=0;for(auto&e:E){double z=y[e[0]]+y[e[1]]+y[e[2]]+y[e[3]];f+=z>30?z:log1p(exp(z));}for(int i=0;i<R;i++)f-=y[i]*t[i]-0.5*mu*y[i]*y[i];return f;};
  double f=dual(l),ld=0;
  for(int it=0;it<80;it++){fill(H.begin(),H.end(),0);for(int i=0;i<R;i++)g[i]=t[i]-mu*l[i];for(size_t q=0;q<E.size();q++){auto&e=E[q];double z=l[e[0]]+l[e[1]]+l[e[2]]+l[e[3]],p=1/(1+exp(-z)),w=p*(1-p);pr[q]=p;for(int i:e){g[i]-=p;for(int j:e)H[(size_t)i*R+j]+=w;}}
    double res=0;for(int i=0;i<R;i++){res=max(res,fabs(g[i]));H[(size_t)i*R+i]+=mu;} ld=0;
    for(int j=0;j<R;j++){double*Aj=&H[(size_t)j*R];double s=Aj[j];for(int q=0;q<j;q++)s-=Aj[q]*Aj[q];if(s<1e-12)s=1e-12;double r=sqrt(s);Aj[j]=r;ld+=2*log(r);
      for(int i=j+1;i<R;i++){double*Ai=&H[(size_t)i*R];double w=0;for(int q=0;q<j;q++)w+=Ai[q]*Aj[q];Ai[j]=(Ai[j]-w)/r;}}
    if(res<1e-6)break;for(int i=0;i<R;i++){double s=g[i];for(int q=0;q<i;q++)s-=H[(size_t)i*R+q]*x[q];x[i]=s/H[(size_t)i*R+i];}for(int i=R-1;i>=0;i--){double s=x[i];for(int q=i+1;q<R;q++)s-=H[(size_t)q*R+i]*x[q];x[i]=s/H[(size_t)i*R+i];}
    double sl=0;for(int i=0;i<R;i++)sl+=g[i]*x[i];double st=1;vector<double>y(R);for(;;){for(int i=0;i<R;i++)y[i]=l[i]+st*x[i];double nf=dual(y);if(nf<=f-1e-4*st*sl||st<1e-9){l=y;f=nf;break;}st/=2;}if(sl<1e-10)break;}
  double S=0,mr=0;vector<double>ax(R,0);for(size_t q=0;q<E.size();q++){double p=pr[q];if(p>1e-300&&p<1)S-=p*log(p)+(1-p)*log1p(-p);for(int i:E[q])ax[i]+=p;}for(int i=0;i<R;i++)mr=max(mr,fabs(ax[i]-t[i]));
  if(argc>1){ // Farkas certificate: weights w with every admissible cell sum <= 0 and total weight of the required lines > 0
    double mxl=0;for(double z:l)mxl=max(mxl,fabs(z));vector<long long>w(R);for(int i=0;i<R;i++)w[i]=llround(l[i]/mxl*1e7);long long dl=-(1LL<<60);for(auto&e:E)dl=max(dl,w[e[0]]+w[e[1]]+w[e[2]]+w[e[3]]);for(auto&p:ix[0])w[p.second]-=dl;double val=0;for(int i=0;i<R;i++)val+=w[i]*t[i];
    if(val>0){printf("CERT %s",id);for(int f=0;f<4;f++){printf(" %zu",ix[f].size());for(auto&p:ix[f])printf(" %d %lld",p.first,w[p.second]);}puts("");}else printf("NOCERT %s %.4f\n",id,mr);fflush(stdout);continue;}
  printf("%s %.1f %.4f\n",id,S-0.5*(ld+R*log(2*M_PI)),mr);fflush(stdout);}}

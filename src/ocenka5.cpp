// Fast feasibility for kind 00 on Q_{4k+1} with NO assumption about the centre. Halved coordinates; the line set is averaged over the
// half-turn and the transposition, so a cell class is (|d|,|s|)=(u,v), u=v mod 2, and only magnitudes matter.
// residual 9 in quick mode = proved impossible in floating point (certificate found).
// stdin lines: id k d0 d1 s0 s1 e1 e2 e3 e4 (four excess sums).  output: id lnN residual  (lnN is only a rough score here)
#include <cstdio>
#include <cmath>
#include <cstdlib>
#include <vector>
#include <array>
#include <algorithm>
using namespace std;
int main(int argc,char**argv){bool quick=argc>1; double tol=argc>2?atof(argv[2]):0.002; int maxit=argc>3?atoi(argv[3]):70; // quick mode: only possible/impossible; then residual limit and number of steps
 int id,k,d0,d1,s0,s1,e[4];while(scanf("%d %d %d %d %d %d %d %d %d %d",&id,&k,&d0,&d1,&s0,&s1,e,e+1,e+2,e+3)==10){
  int T=2*k;vector<int>iu(T+1,-1),iv(T+1,-1),im(k+1);vector<double>t;auto rq=[](int x,int a,int b){return (x&1)?x<b:x<a;};vector<double>cv(T+1,0);
  for(int x=0;x<=T;x++){if(rq(x,d0,d1)){iu[x]=t.size();t.push_back(x?2:1);}cv[x]=rq(x,s0,s1)?(x?2:1):0;}for(int x:e)cv[abs(x)]+=1;for(int x=0;x<=T;x++)if(cv[x]>0){iv[x]=t.size();t.push_back(cv[x]);}for(int m=0;m<=k;m++){im[m]=t.size();t.push_back(m?4:2);}
  int R=t.size();struct Ed{int i[4];double cap;};vector<Ed>E;for(int u=0;u<=T;u++)if(iu[u]>=0)for(int v=u&1;v<=T;v+=2)if(iv[v]>=0){int a=(u+v)/2,b=abs(u-v)/2;if(a>k)continue;E.push_back({{iu[u],iv[v],im[a],im[b]},(u&&v)?4.0:(u||v)?2.0:1.0});}
  vector<double>l(R,0.),g(R),H((size_t)R*R),x(R),y(R),pr(E.size());double mu=argc>2?1e-9:1e-6;for(int u=0;u<=T;u++)if(iu[u]>=0)l[iu[u]]=-4;
  auto dual=[&](const vector<double>&w){double f=0;for(auto&q:E){double z=w[q.i[0]]+w[q.i[1]]+w[q.i[2]]+w[q.i[3]];f+=q.cap*(z>30?z:log1p(exp(z)));}for(int i=0;i<R;i++)f-=w[i]*t[i]-0.5*mu*w[i]*w[i];return f;};double f=dual(l),ld=0,res=0;bool cert=false;
  for(int it=0;it<maxit;it++){fill(H.begin(),H.end(),0);for(int i=0;i<R;i++)g[i]=t[i]-mu*l[i];for(size_t n=0;n<E.size();n++){auto&q=E[n];double z=l[q.i[0]]+l[q.i[1]]+l[q.i[2]]+l[q.i[3]],p=1/(1+exp(-z));pr[n]=p;double w=q.cap*p*(1-p);for(int a:q.i){g[a]-=q.cap*p;for(int b:q.i)H[(size_t)a*R+b]+=w;}}
    res=0;for(int i=0;i<R;i++)res=max(res,fabs(g[i]));for(int i=0;i<R;i++)H[(size_t)i*R+i]+=mu;ld=0;
    if(quick){ // stop as soon as the answer is certain: a Farkas certificate (impossible) or a small residual (possible)
      double dl=-1e300,val=0;for(auto&q:E)dl=max(dl,l[q.i[0]]+l[q.i[1]]+l[q.i[2]]+l[q.i[3]]);for(int i=0;i<R;i++)val+=l[i]*t[i];if(val-dl*(2*k+1)>(argc>2?1e-8:1e-6)*(1+fabs(val))){cert=true;break;} if(res<tol)break; }
    const int NB=64;for(int s=0;s<R;s+=NB){int z=min(R,s+NB); // blocked Cholesky, lower triangle
      for(int j=s;j<z;j++){double*A=&H[(size_t)j*R];double v=A[j];for(int q=s;q<j;q++)v-=A[q]*A[q];if(v<1e-12)v=1e-12;double r=sqrt(v);A[j]=r;ld+=2*log(r);for(int i=j+1;i<R;i++){double*B=&H[(size_t)i*R];double w=0;for(int q=s;q<j;q++)w+=B[q]*A[q];B[j]=(B[j]-w)/r;}}
      for(int jb=z;jb<R;jb+=NB){int je=min(R,jb+NB);for(int i=jb;i<R;i++){double*B=&H[(size_t)i*R];int top=min(je,i+1);for(int j=jb;j<top;j++){double*A=&H[(size_t)j*R];double w=0;for(int q=s;q<z;q++)w+=B[q]*A[q];B[j]-=w;}}}}
    if(res<1e-5)break;for(int i=0;i<R;i++){double s=g[i];for(int q=0;q<i;q++)s-=H[(size_t)i*R+q]*x[q];x[i]=s/H[(size_t)i*R+i];}for(int i=R-1;i>=0;i--){double s=x[i];for(int q=i+1;q<R;q++)s-=H[(size_t)q*R+i]*x[q];x[i]=s/H[(size_t)i*R+i];}
    double sl=0;for(int i=0;i<R;i++)sl+=g[i]*x[i];double st=1;for(;;){for(int i=0;i<R;i++)y[i]=l[i]+st*x[i];double nf=dual(y);if(nf<=f-1e-4*st*sl||st<1e-9){l=y;f=nf;break;}st/=2;}if(sl<1e-10)break;}
  double S=0;for(size_t n=0;n<E.size();n++){double p=pr[n];if(p>1e-300&&p<1)S-=E[n].cap*(p*log(p)+(1-p)*log1p(-p));}vector<double>ax(R,0);double mr=0;for(size_t n=0;n<E.size();n++)for(int a:E[n].i)ax[a]+=E[n].cap*pr[n];for(int i=0;i<R;i++)mr=max(mr,fabs(ax[i]-t[i]));
  printf("%d %.1f %.7f\n",id,(S-0.5*(ld+R*log(2*M_PI)))/2,cert?9.0:mr);fflush(stdout);}}

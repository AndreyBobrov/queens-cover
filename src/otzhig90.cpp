// Split the labels L into pairs {u,v} (same parity) so that (u+v)/2 and |u-v|/2 give every magnitude of M exactly once.
// Constant temperature with learned multipliers, as otzhig2.cpp, on half as many objects.
// Whenever the cost is at most 8 an exact test looks for one exchange that finishes the placement (it must remove every surplus magnitude).
// args: seed seconds T eta.  stdin: r L_1..L_r M_1..M_r
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <chrono>
#include <algorithm>
using namespace std;
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline uint32_t below(uint32_t n){return (uint32_t)(((rnd()>>32)*(uint64_t)n)>>32);}
int main(int argc,char**argv){
  uint64_t seed=strtoull(argv[1],0,10); double lim=atof(argv[2]),T=argc>3?atof(argv[3]):0.6,eta=argc>4?atof(argv[4]):0.02;
  for(int i=0;i<4;i++){seed+=0x9e3779b97f4a7c15ULL;uint64_t z=seed;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}
  int r; if(scanf("%d",&r)!=1) return 2; vector<int>L(r); int M=0; for(int&x:L){if(scanf("%d",&x)!=1) return 2; M=max(M,x+1);} vector<int> c(M+1,0),want(M+1,0); for(int i=0,x;i<r;i++){if(scanf("%d",&x)!=1) return 2; if(x>M) return 2; want[x]=1;}
  sort(L.begin(),L.end(),[](int a,int b){return (a&1)!=(b&1)?(a&1)<(b&1):a<b;}); int ne=0; for(int x:L) ne+=!(x&1); if(ne&1){puts("BADPARITY");return 2;}
  for(int i=ne-1;i>0;i--) swap(L[i],L[below(i+1)]); for(int i=r-1;i>ne;i--) swap(L[i],L[ne+below(i-ne+1)]);
  vector<float> g(M+1,0.f); vector<int64_t> acc(M+1,0); vector<float> lg(65536); for(int i=0;i<65536;i++) lg[i]=(float)(-T*log((i+0.5)/65536));
  for(int i=0;i<r;i+=2){c[(L[i]+L[i+1])/2]++;c[abs(L[i]-L[i+1])/2]++;} int cost=0,best=1<<30; for(int m=0;m<=M;m++) cost+=(c[m]-want[m])*(c[m]-want[m]);
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; int ns=0; double hist[16]={0};
  auto done=[&](uint64_t it){printf("FOUND it=%llu sec=%.2f\n",(unsigned long long)it,el());for(int i=0;i<r;i+=2)printf("%d %d\n",L[i],L[i+1]);};
  if(cost==0){done(0);return 0;}
  vector<int> hi(r/2),lo(r/2); auto upd=[&](int i){hi[i]=(L[2*i]+L[2*i+1])/2;lo[i]=abs(L[2*i]-L[2*i+1])/2;}; for(int i=0;i<r/2;i++) upd(i); uint64_t low=0; const int h=r/2,he=ne/2;
  auto finish=[&]()->bool{ int D[4],nd=0; for(int m=0;m<=M;m++) for(int e=c[m]-want[m];e>0;e--){if(nd==4) return false; D[nd++]=m;} low++;
    for(int p=0;p<h;p++) if(hi[p]==D[0]||lo[p]==D[0]){ int R[4],nr=0; bool a=0,b=0; for(int i=0;i<nd;i++){if(!a&&D[i]==hi[p])a=1;else if(!b&&D[i]==lo[p])b=1;else R[nr++]=D[i];} if(nr>2) continue;
      int q0=p<he?0:he,q1=p<he?he:h; for(int q=q0;q<q1;q++){ if(q==p) continue; if(nr==1&&hi[q]!=R[0]&&lo[q]!=R[0]) continue; if(nr==2&&!((hi[q]==R[0]&&lo[q]==R[1])||(hi[q]==R[1]&&lo[q]==R[0]))) continue;
        for(int z=0;z<2;z++){ int x=L[2*p],y=L[2*p+1],u=L[2*q+z],v=L[2*q+1-z],o[4]={hi[p],lo[p],hi[q],lo[q]},w[4]={(x+u)/2,abs(x-u)/2,(y+v)/2,abs(y-v)/2},d=0; for(int m:o){d+=1-2*(c[m]-want[m]);c[m]--;} for(int m:w){d+=1+2*(c[m]-want[m]);c[m]++;}
          if(cost+d==0){L[2*p+1]=u;L[2*q+z]=y;return true;} for(int m:w)c[m]--;for(int m:o)c[m]++; } } } return false; };
  for(uint64_t it=0;;it++){
    if((it&255)==0){ for(int m=0;m<=M;m++) acc[m]+=c[m]-want[m]; ns++; hist[min(cost/2,15)]++; if(ns==400){for(int m=0;m<=M;m++){g[m]+=(float)(eta*acc[m]/ns);acc[m]=0;} ns=0;}
      if((it&0xfffff)==0&&el()>lim){double t=0;for(double h:hist)t+=h;printf("NONE best=%d it=%llu T=%.2f ln p(cost 4,6,..):",best,(unsigned long long)it,T);for(int i=2;i<12;i++)printf(" %.1f",hist[i]?log(hist[i]/t):-99.);printf(" low states %.1e\n",(double)low);return 1;} }
    int a=below(r),b=a<ne?below(ne):ne+below(r-ne); if((a^b)<2) continue; int p=L[a^1],q=L[b^1],x=L[a],y=L[b]; // swap x and y
    int o[4]={(x+p)/2,abs(x-p)/2,(y+q)/2,abs(y-q)/2},w[4]={(y+p)/2,abs(y-p)/2,(x+q)/2,abs(x-q)/2}; int d=0; float dg=0;
    for(int m:o){d+=1-2*(c[m]-want[m]);c[m]--;dg-=g[m];} for(int m:w){d+=1+2*(c[m]-want[m]);c[m]++;dg+=g[m];}
    if(d+dg<=lg[rnd()&65535]){L[a]=y;L[b]=x;cost+=d;if(cost<best)best=cost;upd(a>>1);upd(b>>1);if(cost==0||(cost<=8&&finish())){done(it);return 0;}}
    else {for(int m:w)c[m]--;for(int m:o)c[m]++;}
  } }

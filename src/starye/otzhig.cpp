// Simulated annealing for symmetric 0-covers of Q_{4k+1}.
// stdin: k, then list U (|d| labels) and list V (|s| labels), halved coordinates.
// Each pair (u,v), u=v mod 2, uses coordinate magnitudes (u+v)/2 and |u-v|/2; all of 1..k must be hit twice.
// args: seed seconds [T0 T1 first_span]. Output: "FOUND iterations seconds" and the pairs, or "NONE best".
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
  uint64_t seed=strtoull(argv[1],0,10); double lim=atof(argv[2]);
  for(int i=0;i<4;i++){seed+=0x9e3779b97f4a7c15ULL;uint64_t z=seed;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}
  int k; if(scanf("%d",&k)!=1) return 2; vector<int>U(k),V(k);
  for(int&x:U) if(scanf("%d",&x)!=1) return 2;
  for(int&x:V) if(scanf("%d",&x)!=1) return 2;
  auto par=[](int a,int b){return (a&1)!=(b&1)?(a&1)<(b&1):a<b;};
  sort(U.begin(),U.end(),par); sort(V.begin(),V.end(),par);
  int ne=0; for(int x:U) ne+=!(x&1); int nv=0; for(int x:V) nv+=!(x&1); if(ne!=nv){puts("BADPARITY");return 2;}
  vector<int> c(4*k+8,0); auto cst=[&](int m){int w=(m>=1&&m<=k)?2:0; int d=c[m]-w; return d*d;};
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  uint64_t it=0; int best=1<<30; double span=argc>5?atof(argv[5]):2e7;
  for(int run=0;;run++){
    for(int i=ne-1;i>0;i--) swap(V[i],V[below(i+1)]);
    for(int i=k-1;i>ne;i--) swap(V[i],V[ne+below(i-ne+1)]);
    fill(c.begin(),c.end(),0); for(int i=0;i<k;i++){c[(U[i]+V[i])/2]++;c[abs(U[i]-V[i])/2]++;}
    int cost=0; for(int m=0;m<(int)c.size();m++) cost+=cst(m);
    double T0=argc>3?atof(argv[3]):1.5,T1=argc>4?atof(argv[4]):0.22; uint64_t N=(uint64_t)span; double T=T0; vector<double> ex(64);
    for(uint64_t j=0;j<N;j++,it++){
      if((j&8191)==0){T=T0*pow(T1/T0,(double)j/N); for(int q=0;q<64;q++) ex[q]=exp(-q/T);
        if((j&0xfffff)==0&&el()>lim){printf("NONE best=%d it=%llu\n",best,(unsigned long long)it);return 1;}}
      int a=below(k),b; if(a<ne){ if(ne<2) continue; b=below(ne);} else { if(k-ne<2) continue; b=ne+below(k-ne);} if(a==b||V[a]==V[b]) continue;
      int o[4]={(U[a]+V[a])/2,abs(U[a]-V[a])/2,(U[b]+V[b])/2,abs(U[b]-V[b])/2};
      int w[4]={(U[a]+V[b])/2,abs(U[a]-V[b])/2,(U[b]+V[a])/2,abs(U[b]-V[a])/2};
      int d=0; for(int m:o){d-=cst(m);c[m]--;d+=cst(m);} for(int m:w){d-=cst(m);c[m]++;d+=cst(m);}
      if(d<=0||(d<64&&(rnd()>>11)*0x1.0p-53<ex[d])){swap(V[a],V[b]);cost+=d; if(cost<best)best=cost;
        if(cost==0){printf("FOUND it=%llu sec=%.2f run=%d\n",(unsigned long long)it,el(),run);for(int i=0;i<k;i++)printf("%d %d\n",U[i],V[i]);return 0;}}
      else {for(int m:w)c[m]--;for(int m:o)c[m]++;}
    }
    span=min(span*1.5,1e9);
  }
}

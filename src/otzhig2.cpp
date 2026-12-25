// Constant-temperature search with learned corrections (one multiplier per coordinate magnitude).
// Input as otzhig.cpp (k = number of pairs), optionally followed by the list A of magnitudes used by the core, one entry per use. args: seed seconds T eta
// Energy: sum (c_m-2)^2 + g_m (c_m-2). g_m is adjusted so that the average of c_m tends to 2; a solution has energy 0 for any g.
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
  uint64_t seed=strtoull(argv[1],0,10); double lim=atof(argv[2]),T=argc>3?atof(argv[3]):0.5,eta=argc>4?atof(argv[4]):0.02; bool odd=argc>5; // odd: labels are doubled and u/2+v/2 must be odd (placements on odd rows and columns)
 
  for(int i=0;i<4;i++){seed+=0x9e3779b97f4a7c15ULL;uint64_t z=seed;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}
  int k; if(scanf("%d",&k)!=1) return 2; vector<int>U(k),V(k);
  for(int&x:U) if(scanf("%d",&x)!=1) return 2;
  for(int&x:V) if(scanf("%d",&x)!=1) return 2;
  auto cl=[&](int x,int f){return odd?((x/2)&1)^f:x&1;}; auto srt=[&](vector<int>&W,int f){sort(W.begin(),W.end(),[&](int a,int b){int p=cl(a,f),q=cl(b,f);return p!=q?p<q:a<b;});};
  srt(U,0); srt(V,1);
  int ne=0,nv=0; for(int x:U) ne+=!cl(x,0); for(int x:V) nv+=!cl(x,1); if(ne!=nv){puts("BADPARITY");return 2;}
  int kk=k,na=0; if(scanf("%d",&na)==1) kk=k+na/2; int M=2*kk+4; vector<int> c(M,0),want(M,0); for(int m=1;m<=kk;m++) want[m]=2;
  for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1) return 2; want[x]--;}
  vector<float> g(M,0.f); vector<int64_t> acc(M,0); vector<float> lg(65536); for(int i=0;i<65536;i++) lg[i]=(float)(-T*log((i+0.5)/65536));
  for(int i=ne-1;i>0;i--) swap(V[i],V[below(i+1)]);
  for(int i=k-1;i>ne;i--) swap(V[i],V[ne+below(i-ne+1)]);
  for(int i=0;i<k;i++){c[(U[i]+V[i])/2]++;c[abs(U[i]-V[i])/2]++;}
  int cost=0,best=1<<30; for(int m=0;m<M;m++) cost+=(c[m]-want[m])*(c[m]-want[m]);
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  int ns=0; double hist[16]={0}; 
  for(uint64_t it=0;;it++){
    if((it&255)==0){
      for(int m=0;m<M;m++) acc[m]+=c[m]-want[m]; ns++; hist[min(cost/2,15)]++;
      if(ns==400){double e=eta; for(int m=0;m<M;m++){g[m]+=(float)(e*acc[m]/ns);acc[m]=0;} ns=0;}
      if((it&0xfffff)==0&&el()>lim){double t=0;for(double h:hist)t+=h;printf("NONE best=%d it=%llu T=%.2f low=%.2e\n",best,(unsigned long long)it,T,(hist[2]+hist[3])/t);return 1;}
    }
    int a=below(k),b; if(a<ne) b=below(ne); else b=ne+below(k-ne); if(a==b||V[a]==V[b]) continue;
    int o[4]={(U[a]+V[a])/2,abs(U[a]-V[a])/2,(U[b]+V[b])/2,abs(U[b]-V[b])/2};
    int w[4]={(U[a]+V[b])/2,abs(U[a]-V[b])/2,(U[b]+V[a])/2,abs(U[b]-V[a])/2};
    int d=0; float dg=0; for(int m:o){d+=1-2*(c[m]-want[m]);c[m]--;dg-=g[m];} for(int m:w){d+=1+2*(c[m]-want[m]);c[m]++;dg+=g[m];}
    if(d+dg<=lg[rnd()&65535]){swap(V[a],V[b]);cost+=d; if(cost<best)best=cost;
      if(cost==0){printf("FOUND it=%llu sec=%.2f run=0\n",(unsigned long long)it,el());for(int i=0;i<k;i++)printf("%d %d\n",U[i],V[i]);return 0;}}
    else {for(int m:w)c[m]--;for(int m:o)c[m]++;}
  }
}

// Search without any symmetry, for any kind of placement. A placement is a matching of difference labels with sum labels:
// column (s-d)/2, row (s+d)/2. Energy: sum over columns and rows of (count-want)^2 + g*(count-want), with g learned on the way.
// args: seed seconds T eta parity  (parity p: d/2+s/2 = p mod 2 for every queen).  stdin: one line as for ocenka4.
// output: FOUND ... then "column row" lines, or NONE.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <chrono>
#include <algorithm>
using namespace std; static uint64_t s4[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t rnd(){uint64_t r=rotl(s4[1]*5,7)*9,t=s4[1]<<17;s4[2]^=s4[0];s4[3]^=s4[1];s4[1]^=s4[2];s4[0]^=s4[3];s4[2]^=t;s4[3]=rotl(s4[3],45);return r;}
static inline uint32_t below(uint32_t n){return (uint32_t)(((rnd()>>32)*(uint64_t)n)>>32);}
int main(int c,char**v){uint64_t sd=strtoull(v[1],0,10);double lim=atof(v[2]),T=atof(v[3]),eta=atof(v[4]);int par=atoi(v[5]);for(int i=0;i<4;i++){sd+=0x9e3779b97f4a7c15ULL;uint64_t z=sd;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s4[i]=z^(z>>31);}
  char id[64];if(scanf("%63s",id)!=1)return 2;const int O=4096;vector<int>want(2*O*2,0),L[2];for(int f=0;f<4;f++){int n;if(scanf("%d",&n)!=1)return 2;for(int i=0;i<n;i++){int l,q;if(scanf("%d %d",&l,&q)!=2)return 2;if(f<2)want[f*2*O+O+l]+=q;else for(int j=0;j<q;j++)L[f-2].push_back(l);}}
  auto&D=L[0];auto&S=L[1];int m=D.size();if((int)S.size()!=m){puts("BADSIZE");return 2;}auto odd=[](int l){return (l/2)&1;};
  sort(D.begin(),D.end(),[&](int a,int b){return odd(a)<odd(b)||(odd(a)==odd(b)&&a<b);});sort(S.begin(),S.end(),[&](int a,int b){int x=odd(a)^par,y=odd(b)^par;return x<y||(x==y&&a<b);});
  int ne=0,nv=0;for(int l:D)ne+=!odd(l);for(int l:S)nv+=!(odd(l)^par);if(ne!=nv){puts("BADPARITY");return 2;}
  vector<int>cnt(4*O,0);vector<float>g(4*O,0.f);vector<int>act;auto X=[&](int d,int s){return O+(s-d)/2;};auto Y=[&](int d,int s){return 3*O+(s+d)/2;};
  for(int i=ne-1;i>0;i--)swap(S[i],S[below(i+1)]);for(int i=m-1;i>ne;i--)swap(S[i],S[ne+below(i-ne+1)]);for(int i=0;i<m;i++){cnt[X(D[i],S[i])]++;cnt[Y(D[i],S[i])]++;}
  int B=0;for(int l:D)B=max(B,abs(l));for(int l:S)B=max(B,abs(l));for(int f=0;f<2;f++)for(int x=-B;x<=B;x++)act.push_back(f*2*O+O+x);int na=act.size();vector<int64_t>acc(na,0);
  int cost=0,best=1<<30;for(int a:act)cost+=(cnt[a]-want[a])*(cnt[a]-want[a]);vector<float>lg(65536);for(int i=0;i<65536;i++)lg[i]=(float)(-T*log((i+0.5)/65536));
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};int ns=0;double low=0,tot=0;
  for(uint64_t it=0;;it++){if((it&1023)==0){for(int i=0;i<na;i++)acc[i]+=cnt[act[i]]-want[act[i]];ns++;tot++;low+=cost<=6;if(ns==400){for(int i=0;i<na;i++){g[act[i]]+=(float)(eta*acc[i]/ns);acc[i]=0;}ns=0;}if((it&0xfffff)==0&&el()>lim){printf("NONE best=%d it=%llu low=%.2e\n",best,(unsigned long long)it,low/tot);return 1;}}
    int a=below(m),b=a<ne?below(ne):ne+below(m-ne);if(a==b||S[a]==S[b])continue;int o[4]={X(D[a],S[a]),Y(D[a],S[a]),X(D[b],S[b]),Y(D[b],S[b])},w[4]={X(D[a],S[b]),Y(D[a],S[b]),X(D[b],S[a]),Y(D[b],S[a])};
    int d=0;float dg=0;for(int z:o){d+=1-2*(cnt[z]-want[z]);cnt[z]--;dg-=g[z];}for(int z:w){d+=1+2*(cnt[z]-want[z]);cnt[z]++;dg+=g[z];}
    if(d+dg<=lg[rnd()&65535]){swap(S[a],S[b]);cost+=d;if(cost<best)best=cost;if(cost==0){printf("FOUND it=%llu sec=%.2f\n",(unsigned long long)it,el());for(int i=0;i<m;i++)printf("%d %d\n",(S[i]-D[i])/2,(S[i]+D[i])/2);return 0;}}
    else{for(int z:w)cnt[z]--;for(int z:o)cnt[z]++;}}}

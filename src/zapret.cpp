// Lattice obstruction for symmetric label sets. stdin lines: n k |U| U.. |V| V.. |A| A..
// Is (each U once, each V once, every magnitude 1..k twice minus its entries in A) an INTEGER combination of admissible pairs?
// Checked modulo prime powers. "NO mod q" proves that no placement of this symmetric type exists for the set.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
using namespace std; typedef long long ll;
static ll inv(ll a,ll q){ll t=0,nt=1,r=q,nr=((a%q)+q)%q;while(nr){ll d=r/nr;ll x=t-d*nt;t=nt;nt=x;x=r-d*nr;r=nr;nr=x;}return (t%q+q)%q;}
static bool solvable(vector<vector<ll>> M,ll p,int e){
  int m=M.size(),n=M[0].size()-1; ll q=1; for(int i=0;i<e;i++) q*=p; for(auto&r:M) for(ll&x:r) x%=q; int r=0; ll pl=1;
  for(int lev=0;lev<e;lev++,pl*=p){
    while(r<m){ int pi=-1,pj=-1; for(int i=r;i<m&&pi<0;i++) for(int j=0;j<n;j++) if(M[i][j]%(pl*p)){pi=i;pj=j;break;}
      if(pi<0) break; swap(M[r],M[pi]); ll u=inv(M[r][pj]/pl,q); for(ll&x:M[r]) x=x*u%q;
      for(int i=r+1;i<m;i++){ ll f=M[i][pj]/pl%q; if(f) for(int j=0;j<=n;j++) M[i][j]=((M[i][j]-f*M[r][j])%q+q)%q; } r++; }
    for(int i=r;i<m;i++) if(M[i][n]%(pl*p)) return false;
  }
  return true; }
int main(){ int n,k,a; while(scanf("%d %d %d",&n,&k,&a)==3){ vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2;int b;if(scanf("%d",&b)!=1)return 2;vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2;
    int na;if(scanf("%d",&na)!=1)return 2;vector<char>tk(k+1,0);for(int x;na--;){if(scanf("%d",&x)!=1)return 2;tk[x]++;}
    map<int,int>cu,cv;for(int x:U)cu[x]++;for(int x:V)cv[x]++; int R=cu.size()+cv.size()+k; vector<vector<ll>>M(R); int i=0;
    for(auto&u:cu){int j=0;for(auto&v:cv){ if(!((u.first^v.first)&1)){int s=(u.first+v.first)/2,d=abs(u.first-v.first)/2; if(s>=1&&s<=k&&d>=1&&d<=k&&tk[s]<2&&tk[d]<2){ for(auto&r:M) r.push_back(0); M[i].back()++;M[cu.size()+j].back()++;M[cu.size()+cv.size()+s-1].back()++;M[cu.size()+cv.size()+d-1].back()++;}} j++;} i++;}
    i=0;for(auto&u:cu)M[i++].push_back(u.second);for(auto&v:cv)M[i++].push_back(v.second);for(int m=1;m<=k;m++)M[i++].push_back(2-tk[m]);
    const int P[][2]={{2,12},{3,7},{5,5},{7,4},{11,3},{13,3}}; const char*res="ok"; static char buf[64];
    for(auto&pe:P) if(!solvable(M,pe[0],pe[1])){snprintf(buf,64,"NO mod %d^%d",pe[0],pe[1]);res=buf;break;}
    printf("%d %s\n",n,res);fflush(stdout);} }

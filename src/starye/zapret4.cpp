// Lattice test for any set of lines. Input as ocenka4 (id, then columns, rows, differences, sums as "length label count ...").
// Is the line vector an integer combination of cells? Tries a random part of the cells first, then all of them, so both answers are certain (modulo the prime powers tried).
#include <cstdio>
#include <vector>
#include <map>
#include <array>
#include <random>
#include <algorithm>
using namespace std; typedef unsigned int u32;
static u32 inv(u32 a,u32 q){long long t=0,nt=1,r=q,nr=a%q;while(nr){long long d=r/nr,x=t-d*nt;t=nt;nt=x;x=r-d*nr;r=nr;nr=x;}return (t%(long long)q+q)%q;}
static bool solvable(vector<vector<u32>> M,u32 p,int e){int m=M.size(),n=M[0].size()-1;u32 q=1;for(int i=0;i<e;i++)q*=p;for(auto&r:M)for(u32&x:r)x%=q;int r=0;u32 pl=1;
  for(int lev=0;lev<e;lev++,pl*=p){while(r<m){int pi=-1,pj=-1;for(int i=r;i<m&&pi<0;i++)for(int j=0;j<n;j++)if(M[i][j]%(pl*p)){pi=i;pj=j;break;}if(pi<0)break;swap(M[r],M[pi]);u32 u=inv(M[r][pj]/pl,q);for(u32&x:M[r])x=x*u%q;
      for(int i=r+1;i<m;i++){u32 f=M[i][pj]/pl%q;if(f){f=q-f;u32*a=M[i].data(),*b=M[r].data();for(int j=0;j<=n;j++)a[j]=(a[j]+f*b[j])%q;}}r++;}
    for(int i=r;i<m;i++)if(M[i][n]%(pl*p))return false;}return true;}
int main(){char id[64];while(scanf("%63s",id)==1){map<int,int>ix[4];vector<u32>t;for(int f=0;f<4;f++){int n;if(scanf("%d",&n)!=1)return 2;for(int i=0;i<n;i++){int l,c;if(scanf("%d %d",&l,&c)!=2)return 2;ix[f][l]=t.size();t.push_back(c);}}
  int R=t.size();vector<array<int,4>>E;for(auto&x:ix[0])for(auto&y:ix[1]){auto d=ix[2].find(y.first-x.first),s=ix[3].find(y.first+x.first);if(d!=ix[2].end()&&s!=ix[3].end())E.push_back({x.second,y.second,d->second,s->second});}
  mt19937 g(1);shuffle(E.begin(),E.end(),g);const auto full=E;const char*r="ok";static char b[32];for(int pass=0;pass<2;pass++){E=full;if(!pass&&E.size()>3u*R)E.resize(3*R);r="ok";vector<vector<u32>>M(R,vector<u32>(E.size()+1,0));for(size_t j=0;j<E.size();j++)for(int i:E[j])M[i][j]++;for(int i=0;i<R;i++)M[i].back()=t[i];
  const int P[][2]={{2,9},{3,5},{5,3},{7,2},{11,2}};for(auto&p:P)if(!solvable(M,p[0],p[1])){snprintf(b,32,"NO %d",p[0]);r=b;break;}if(r!=b)break;}printf("%s %s\n",id,r);fflush(stdout);}}

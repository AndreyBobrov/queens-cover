// Lattice obstruction for asymmetric placements. stdin lines: id k d0 d1 s0 s1 e1 e2 e3 e4 (halved coordinates).
// Rows and columns -k..k once each, required differences once, required sums once plus the 4 excess sums.
// Tries a random part of the cells first, then all of them, so both answers are certain (modulo the prime powers tried).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
using namespace std; typedef unsigned int u32; typedef unsigned long long u64;
static u32 inv(u32 a,u32 q){long long t=0,nt=1,r=q,nr=a%q;while(nr){long long d=r/nr,x=t-d*nt;t=nt;nt=x;x=r-d*nr;r=nr;nr=x;}return (t%(long long)q+q)%q;}
static bool solvable(vector<vector<u32>> M,u32 p,int e){int m=M.size(),n=M[0].size()-1;u32 q=1;for(int i=0;i<e;i++)q*=p;for(auto&r:M)for(u32&x:r)x%=q;int r=0;u32 pl=1;
  for(int lev=0;lev<e;lev++,pl*=p){while(r<m){int pi=-1,pj=-1;for(int i=r;i<m&&pi<0;i++)for(int j=0;j<n;j++)if(M[i][j]%(pl*p)){pi=i;pj=j;break;}if(pi<0)break;swap(M[r],M[pi]);u32 u=inv(M[r][pj]/pl,q);for(u32&x:M[r])x=x*u%q;
      for(int i=r+1;i<m;i++){u32 f=M[i][pj]/pl%q;if(f){f=q-f;u32*a=M[i].data(),*b=M[r].data();for(int j=0;j<=n;j++)a[j]=(a[j]+f*b[j])%q;}}r++;}
    for(int i=r;i<m;i++)if(M[i][n]%(pl*p))return false;}return true;}
int main(){int id,k,d0,d1,s0,s1,e[4];while(scanf("%d %d %d %d %d %d %d %d %d %d",&id,&k,&d0,&d1,&s0,&s1,e,e+1,e+2,e+3)==10){int Z=2*k,W=2*Z+1,L=2*k+1;vector<int>D(W,0),S(W,0);
    for(int x=-Z;x<=Z;x++){int m=abs(x);D[x+Z]=(m&1)?m<d1:m<d0;S[x+Z]=(m&1)?m<s1:m<s0;}for(int x:e)S[x+Z]++; vector<int>iD(W,-1),iS(W,-1);int R=2*L;for(int x=0;x<W;x++)if(D[x])iD[x]=R++;for(int x=0;x<W;x++)if(S[x])iS[x]=R++;
    vector<array<int,4>>E;for(int x=-k;x<=k;x++)for(int y=-k;y<=k;y++)if(D[y-x+Z]&&S[y+x+Z])E.push_back({x+k,L+y+k,iD[y-x+Z],iS[y+x+Z]});mt19937 g(1);shuffle(E.begin(),E.end(),g);const auto full=E;const char*r="ok";static char b[32];for(int pass=0;pass<2;pass++){E=full;if(!pass&&E.size()>3u*R)E.resize(3*R);r="ok";
    vector<vector<u32>>M(R,vector<u32>(E.size()+1,0));for(size_t j=0;j<E.size();j++)for(int i:E[j])M[i][j]++;for(int i=0;i<2*L;i++)M[i].back()=1;for(int x=0;x<W;x++){if(D[x])M[iD[x]].back()=D[x];if(S[x])M[iS[x]].back()=S[x];}
    const int P[][2]={{2,9},{3,5},{5,3},{7,2},{11,2}};for(auto&p:P)if(!solvable(M,p[0],p[1])){snprintf(b,32,"NO %d",p[0]);r=b;break;}if(r!=b)break;}printf("%d %s\n",id,r);fflush(stdout);}}

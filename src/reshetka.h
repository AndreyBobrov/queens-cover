// Is M x = b (last column) solvable modulo p^e? Used to reject label sets that no integer combination of pairs can produce.
#pragma once
#include <vector>
#include <algorithm>
using namespace std; typedef long long ll;
static ll inv(ll a,ll q){ll t=0,nt=1,r=q,nr=((a%q)+q)%q;while(nr){ll d=r/nr,x=t-d*nt;t=nt;nt=x;x=r-d*nr;r=nr;nr=x;}return (t%q+q)%q;}
static bool solvable(vector<vector<ll>> M,ll p,int e){
  int m=M.size(),n=M[0].size()-1,r=0; ll q=1,pl=1; for(int i=0;i<e;i++) q*=p; for(auto&w:M) for(ll&x:w) x%=q;
  for(int lev=0;lev<e;lev++,pl*=p){
    while(r<m){ int pi=-1,pj=-1; for(int i=r;i<m&&pi<0;i++) for(int j=0;j<n;j++) if(M[i][j]%(pl*p)){pi=i;pj=j;break;}
      if(pi<0) break; swap(M[r],M[pi]); ll u=inv(M[r][pj]/pl,q); for(ll&x:M[r]) x=x*u%q;
      for(int i=r+1;i<m;i++){ ll f=M[i][pj]/pl%q; if(f) for(int j=0;j<=n;j++) M[i][j]=((M[i][j]-f*M[r][j])%q+q)%q; } r++; }
    for(int i=r;i<m;i++) if(M[i][n]%(pl*p)) return false; }
  return true; }

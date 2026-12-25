// Asymmetric cores for Q_{4k+1}: 7 queens on rows and columns {0,+-p,+-q,+-r} (halved coordinates), the other k-3 pairs symmetric.
// Difference labels of the core: 0 and three +- pairs. Sum labels: 0, one +- pair t, and four excess labels.
// args: k seed keep part parts.  stdin: options "d0 d1 s0 s1 R" (4 excess sums with sum 0 and sum of squares 2R).
// output: option | instance (k U V A) | core queens
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
#include <algorithm>
#include <string>
using namespace std;
struct Opt{int d0,d1,s0,s1;long R;vector<char>U,V;};
int main(int argc,char**argv){ int k=atoi(argv[1]); mt19937_64 g(atoi(argv[2])); size_t keep=atoi(argv[3]); int part=atoi(argv[4]),parts=atoi(argv[5]);
  vector<Opt> O; Opt o; while(scanf("%d %d %d %d %ld",&o.d0,&o.d1,&o.s0,&o.s1,&o.R)==5){o.U.assign(4*k+4,0);o.V=o.U;for(int i=1;i<4*k;i++){o.U[i]=(i&1)?i<o.d1:i<o.d0;o.V[i]=(i&1)?i<o.s1:i<o.s0;}O.push_back(o);}
  vector<string> out; size_t seen=0; int idx=0;
  for(int p=1;p<=k;p++)for(int q=p+1;q<=k;q++)for(int r=q+1;r<=k;r++){ if(idx++%parts!=part)continue; int X[7]={-r,-q,-p,0,p,q,r},P[7]={0,1,2,3,4,5,6};
    do{ int d[7],s[7],zero=0; for(int i=0;i<7;i++){d[i]=X[P[i]]-X[i];s[i]=X[P[i]]+X[i];zero+=!d[i];} if(zero!=1)continue;
      bool ok=true; int um[3],nu=0; for(int i=0;i<7&&ok;i++){int same=0,opp=0;for(int j=0;j<7;j++){same+=d[j]==d[i];opp+=d[j]==-d[i];}if(same!=1||opp!=1)ok=false;else if(d[i]>0)um[nu++]=d[i];} if(!ok)continue;
      int z=-1;for(int i=0;i<7;i++)if(!s[i])z=i; if(z<0)continue; long sq=0;for(int i=0;i<7;i++)sq+=(long)s[i]*s[i];
      for(int i=0;i<7;i++)if(s[i]>0){ int t=s[i];bool has=false;for(int j=0;j<7;j++)has|=s[j]==-t; if(!has)continue; bool dup=false;for(int j=0;j<i;j++)dup|=s[j]==t; if(dup)continue;
        for(size_t w=0;w<O.size();w++){auto&o=O[w]; if(sq-2L*t*t!=2*o.R||!o.V[t]||!o.U[um[0]]||!o.U[um[1]]||!o.U[um[2]])continue;
          seen++; size_t at=out.size(); if(out.size()>=keep){at=g()%seen; if(at>=keep)continue;} else out.emplace_back();
          string L=to_string(w)+" | "+to_string(k); vector<int>u,v; int eu=0,ev=0; for(int x=1;x<4*k;x++){if(o.U[x]&&x!=um[0]&&x!=um[1]&&x!=um[2]){u.push_back(x);eu+=!(x&1);}if(o.V[x]&&x!=t){v.push_back(x);ev+=!(x&1);}}
          if(eu!=ev||u.size()!=v.size()){L="BAD";} L+=" "+to_string(u.size());for(int x:u)L+=" "+to_string(x);L+=" "+to_string(v.size());for(int x:v)L+=" "+to_string(x);
          L+=" 3 "+to_string(p)+" "+to_string(q)+" "+to_string(r)+" |"; for(int c=0;c<7;c++)L+=" "+to_string(X[c])+" "+to_string(X[P[c]]); out[at]=L; } }
    }while(next_permutation(P,P+7)); }
  fprintf(stderr,"%zu\n",seen); for(auto&L:out)if(L!="BAD")puts(L.c_str()); }

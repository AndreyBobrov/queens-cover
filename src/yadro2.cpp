// Find asymmetric cores for a given quadruple of excess sums, by annealing.
// Core: 2a+1 queens on rows and columns {0,+-m1..+-ma}; differences 0 and a +- pairs from U; sums 0, a-2 +- pairs from V, and the 4 excess sums.
// args: k d0 d1 s0 s1 e1 e2 e3 e4 a seed seconds maxcores.  output: instance (k U V A) | core queens
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <set>
#include <random>
#include <chrono>
#include <algorithm>
using namespace std;
int main(int c,char**v){ if(c<14)return 2; int q=1; int k=atoi(v[q++]),d0=atoi(v[q++]),d1=atoi(v[q++]),s0=atoi(v[q++]),s1=atoi(v[q++]),e[4];for(int&x:e)x=atoi(v[q++]); int a=atoi(v[q++]);mt19937 g(atoi(v[q++]));double lim=atof(v[q++]);size_t mx=atoi(v[q++]);
  int Z=2*k+2,N=2*a+1; vector<int>D(2*Z+1,0),S(2*Z+1,0); auto inU=[&](int x){return (x&1)?x<d1:x<d0;};auto inV=[&](int x){return (x&1)?x<s1:x<s0;};
  auto loc=[&](vector<int>&C,int m,bool ok){ if(!m)return 2*abs(C[Z]-1); int p=C[Z+m],n=C[Z-m]; int r=abs(p-n)+max(0,p-1)+max(0,n-1)+max(0,-p)+max(0,-n); if(!ok)r+=abs(p)+abs(n); return r;};
  auto LD=[&](int m){return loc(D,m,inU(m));};auto LS=[&](int m){return loc(S,m,inV(m));};
  uniform_real_distribution<double> r01(0,1); set<vector<int>> seen; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  while(el()<lim&&seen.size()<mx){ vector<int>mag(k);for(int i=0;i<k;i++)mag[i]=i+1;shuffle(mag.begin(),mag.end(),g);vector<char>used(k+1,0);vector<int>X(N),P(N);X[0]=0;for(int i=0;i<a;i++){X[1+2*i]=mag[i];X[2+2*i]=-mag[i];used[mag[i]]=1;}for(int i=0;i<N;i++)P[i]=i;shuffle(P.begin(),P.end(),g);
    fill(D.begin(),D.end(),0);fill(S.begin(),S.end(),0);for(int x:e)S[Z+x]--; for(int i=0;i<N;i++){D[Z+X[P[i]]-X[i]]++;S[Z+X[P[i]]+X[i]]++;} int cost=0;for(int m=0;m<=Z;m++)cost+=LD(m)+LS(m); static int gb=1<<30; static long runs=0; runs++;
    auto add=[&](int i,int w){int d=X[P[i]]-X[i],s=X[P[i]]+X[i];cost-=LD(abs(d));D[Z+d]+=w;cost+=LD(abs(d));cost-=LS(abs(s));S[Z+s]+=w;cost+=LS(abs(s));};
    const int IT=c>16?atoi(v[16]):3000000; const double TA=c>14?atof(v[14]):1.3,TB=c>15?atof(v[15]):0.6; double T=TA; for(int it=0;it<IT;it++){ if(!(it&1023)){T=TA*pow(TB/TA,(double)it/IT);if(!(it&0xffff)&&el()>lim)break;} int old=cost;
      if(g()%2){int i=g()%N,j=g()%N;if(i==j)continue;add(i,-1);add(j,-1);swap(P[i],P[j]);add(i,1);add(j,1);if(cost>old&&r01(g)>exp((old-cost)/T)){add(i,-1);add(j,-1);swap(P[i],P[j]);add(i,1);add(j,1);}}
      else {int sl=g()%a,m=1+g()%k;if(used[m])continue;int o=X[1+2*sl];static vector<int>w;w.clear();for(int i=0;i<N;i++)if((i-1)/2==sl&&i>0){w.push_back(i);}else if(P[i]>0&&(P[i]-1)/2==sl)w.push_back(i);
        for(int i:w)add(i,-1);X[1+2*sl]=m;X[2+2*sl]=-m;for(int i:w)add(i,1); if(cost>old&&r01(g)>exp((old-cost)/T)){for(int i:w)add(i,-1);X[1+2*sl]=o;X[2+2*sl]=-o;for(int i:w)add(i,1);}else{used[abs(o)]=0;used[m]=1;}}
      if(cost<gb){gb=cost;fprintf(stderr,"best %d at %.1fs run %ld\n",gb,el(),runs);} if(!cost){ vector<pair<int,int>>Q;for(int i=0;i<N;i++)Q.push_back({X[i],X[P[i]]});sort(Q.begin(),Q.end());vector<int>key;for(auto&p:Q){key.push_back(p.first);key.push_back(p.second);}
        if(seen.insert(key).second){vector<int>u,w,A;for(int m=1;m<=Z;m++){if(inU(m)&&!D[Z+m])u.push_back(m);if(inV(m)&&!S[Z+m])w.push_back(m);}for(int m=1;m<=k;m++)if(used[m])A.push_back(m);
          printf("%d %zu",k,u.size());for(int x:u)printf(" %d",x);printf(" %zu",w.size());for(int x:w)printf(" %d",x);printf(" %zu",A.size());for(int x:A)printf(" %d",x);printf(" |");for(int x:key)printf(" %d",x);puts("");fflush(stdout);} break;} } }
}

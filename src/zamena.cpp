// What can stand in for the queen in the centre? m queens (m odd) whose rows, columns, differences and sums are each {0, +-a, +-b, ...}: together they
// occupy row 0, column 0 and both central diagonals, and everything else in opposite pairs. The conditions are linear, so a solution can be scaled freely.
// A type says which queens are opposite in rows, in columns, in differences and in sums; for every type the linear system is solved exactly.
// Queens: 0 has column 0, 1 has row 0, 2 has difference 0, 3 has sum 0. None with 5 queens; one family with 7 (two free numbers); 72 shapes with 9; many families with 11.
// usage: zamena m [random types [seed]]     output: "m 2 0 x y x' y' ..." a family (queen = a(x,y)+b(x',y'), halved), "m d M x y ..." a single shape (or a member of a larger family)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <set>
#include <map>
#include <algorithm>
#include <random>
#include <numeric>
using namespace std; typedef long long ll; typedef vector<int> Mt;
static void gen(int m,int fix,Mt&p,vector<Mt>&out){int i=0;while(i<m&&(i==fix||p[i]>=0))i++;if(i==m){out.push_back(p);return;}for(int j=i+1;j<m;j++)if(j!=fix&&p[j]<0){p[i]=j;p[j]=i;gen(m,fix,p,out);p[i]=p[j]=-1;}}
int main(int ac,char**av){int m=atoi(av[1]);ll sample=ac>2?atoll(av[2]):0;mt19937_64 rg(ac>3?atoi(av[3]):1);vector<Mt> G[4];for(int f=0;f<4;f++){Mt p(m,-1);gen(m,f,p,G[f]);} // G[0] columns, 1 rows, 2 differences, 3 sums
  vector<Mt> D;{set<vector<int>> seen;for(auto&a:G[2]){vector<int> key;for(int i:{0,1,3})key.push_back(a[i]<4?a[i]:9);if(seen.insert(key).second)D.push_back(a);}} // up to renaming the queens 4..m-1
  const int h=(m-1)/2; map<int,ll> dim; set<vector<array<ll,4>>> fam; map<vector<pair<int,int>>,int> shapes; ll tot=0; vector<array<int,2>> vd(m),vs(m);
  auto test=[&](const Mt&d,const Mt&s,const Mt&x,const Mt&y){ tot++; int c=0;for(int i=0;i<m;i++){if(i==2){vd[i]={0,0};}else if(d[i]>i){vd[i]={c,1};vd[d[i]]={c,-1};c++;}}for(int i=0;i<m;i++){if(i==3){vs[i]={0,0};}else if(s[i]>i){vs[i]={c,1};vs[s[i]]={c,-1};c++;}}
    ll A[16][16]={};int r=0;auto add=[&](int i,int sg){A[r][vs[i][0]]+=vs[i][1];A[r][vd[i][0]]+=sg*vd[i][1];};add(0,-1);r++;for(int i=0;i<m;i++)if(i!=0&&x[i]>i){add(i,-1);add(x[i],-1);r++;}add(1,1);r++;for(int i=0;i<m;i++)if(i!=1&&y[i]>i){add(i,1);add(y[i],1);r++;}
    int piv[16],rk=0;for(int q=0;q<c&&rk<r;q++){int b=-1;for(int i=rk;i<r;i++)if(A[i][q]){b=i;break;}if(b<0)continue;swap(A[b],A[rk]);for(int i=0;i<r;i++)if(i!=rk&&A[i][q]){ll f=A[i][q],g=A[rk][q],t=__gcd(llabs(f),llabs(g));f/=t;g/=t;ll z=0;for(int j=0;j<c;j++){A[i][j]=A[i][j]*g-A[rk][j]*f;z=__gcd(z,llabs(A[i][j]));}if(z>1)for(int j=0;j<c;j++)A[i][j]/=z;}piv[rk++]=q;}
    int nd=c-rk;if(!nd)return;vector<int> fr;for(int q=0,i=0;q<c;q++){if(i<rk&&piv[i]==q)i++;else fr.push_back(q);} // random or unit combination of the free unknowns
    if(nd==2){ vector<array<ll,4>> F(m);ll g=0;for(int w=0;w<2;w++){vector<ll> v(c,0);ll L=1;for(int i=0;i<rk;i++)L=L/__gcd(L,llabs(A[i][piv[i]]))*llabs(A[i][piv[i]]);v[fr[w]]=L;for(int i=0;i<rk;i++)v[piv[i]]=-A[i][fr[w]]*L/A[i][piv[i]];ll h=0;for(ll z:v)h=__gcd(h,llabs(z));for(ll&z:v)z/=h;for(int i=0;i<m;i++){ll dd=i==2?0:vd[i][1]*v[vd[i][0]],ss=i==3?0:vs[i][1]*v[vs[i][0]];F[i][2*w]=ss-dd;F[i][2*w+1]=ss+dd;}}
      bool ok=true;for(int i=0;i<m&&ok;i++)for(int j=0;j<i&&ok;j++){auto&p=F[i],&q=F[j];auto eq=[&](ll a,ll b,ll c2,ll d2){return a==c2&&b==d2;};if(eq(p[0],p[2],q[0],q[2])||eq(p[1],p[3],q[1],q[3])||eq(p[1]-p[0],p[3]-p[2],q[1]-q[0],q[3]-q[2])||eq(p[1]+p[0],p[3]+p[2],q[1]+q[0],q[3]+q[2]))ok=false;}
      if(ok){dim[2]++;sort(F.begin(),F.end());fam.insert(F);} return; }
    for(int rep=0;rep<(nd==1?1:12);rep++){vector<ll> v(c,0);ll L=1;for(int i=0;i<rk;i++)L=L/__gcd(L,llabs(A[i][piv[i]]))*llabs(A[i][piv[i]]);for(int q:fr)v[q]=nd==1?L:L*((ll)(rg()%9)-4);for(int i=0;i<rk;i++){ll z=0;for(int q:fr)z+=A[i][q]*v[q];v[piv[i]]=-z/A[i][piv[i]];}
      ll g=0;for(ll z:v)g=__gcd(g,llabs(z));if(!g)continue;for(ll&z:v)z/=g;vector<array<ll,4>> Q(m);bool ok=true;for(int i=0;i<m;i++){ll dd=vd[i][1]*v[vd[i][0]],ss=vs[i][1]*v[vs[i][0]];if(i==2)dd=0;if(i==3)ss=0;Q[i]={ss-dd,ss+dd,2*dd,2*ss};}
      for(int f=0;f<4&&ok;f++){set<ll> S;for(auto&z:Q)S.insert(z[f]);ok=(int)S.size()==m;for(ll z:S)if(!S.count(-z))ok=false;}if(!ok)continue;g=0;for(auto&z:Q)g=__gcd(g,__gcd(llabs(z[0]),llabs(z[1])));
      vector<pair<int,int>> best;for(int t=0;t<8;t++){vector<pair<int,int>> P;for(auto&z:Q){int a=z[0]/g,b=z[1]/g;if(t&1)a=-a;if(t&2)b=-b;if(t&4)swap(a,b);P.push_back({a,b});}sort(P.begin(),P.end());if(best.empty()||P<best)best=P;} dim[nd]++;int&w=shapes[best];w=max(w,nd);} };
  if(!sample){for(auto&d:D)for(auto&s:G[3])for(auto&x:G[0])for(auto&y:G[1])test(d,s,x,y);}else for(ll t=0;t<sample;t++)test(D[rg()%D.size()],G[3][rg()%G[3].size()],G[0][rg()%G[0].size()],G[1][rg()%G[1].size()]);
  vector<pair<int,vector<pair<int,int>>>> L;for(auto&z:shapes){int M=0;for(auto&p:z.first)M=max({M,abs(p.first),abs(p.second)});L.push_back({M,z.first});}sort(L.begin(),L.end());fprintf(stderr,"%d queens: %lld types, %zu shapes, by dimension",m,tot,L.size());for(auto&z:dim)fprintf(stderr," %d:%lld",z.first,z.second);fprintf(stderr,", families of dimension 2: %zu\n",fam.size());
  for(auto&F:fam){printf("%d 2 0",m);for(auto&q:F)printf(" %lld %lld %lld %lld",q[0],q[1],q[2],q[3]);puts("");}
  for(auto&z:L){printf("%d %d %d",m,shapes[z.second],z.first);for(auto&p:z.second)printf(" %d %d",p.first,p.second);puts("");} }

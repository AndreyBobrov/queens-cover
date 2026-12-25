// Catalogue of knots with 2m queens for a given quadruple of excess sums (halved coordinates).
// Queens i=0..2m-1 have difference d_i and sum s_i. Queens 0..3 carry the excess sums; the others pair up with s_i+s_j=0.
// A knot type is three more perfect matchings: equal and opposite rows, columns and differences. Each type gives linear equations
//   d_i+d_j=0 (differences), d_i+d_j=s_i+s_j (columns x=(s-d)/2 opposite), d_i+d_j=-(s_i+s_j) (rows y=(s+d)/2 opposite).
// args: m limit [seed [seconds [odd]]].  seconds=0: full list.  With a seed the types are visited in random order; with seconds, random types are sampled (for m=6).  stdin: id k d0 d1 s0 s1 e1 e2 e3 e4.  output: id x y x y ...   Types with a one-parameter family are scanned.
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <array>
#include <set>
#include <algorithm>
#include <random>
#include <chrono>
using namespace std; typedef array<int,12> Mt;
static int N; static vector<Mt> all;
static void gen(Mt&p){int i=0;while(i<N&&p[i]>=0)i++;if(i==N){all.push_back(p);return;}for(int j=i+1;j<N;j++)if(p[j]<0){p[i]=j;p[j]=i;gen(p);p[i]=p[j]=-1;}}
static bool disj(const Mt&a,const Mt&b){for(int i=0;i<N;i++)if(a[i]==b[i])return false;return true;}
int main(int c,char**v){int m=atoi(v[1]);size_t lim=atol(v[2]);N=2*m;int seed=c>3?atoi(v[3]):0;double sec=c>4?atof(v[4]):0;bool odd=c>5; // odd: rows and columns of odd number, k is the largest coordinate, labels are board labels (even)
  Mt rs;rs.fill(-1);for(int i=4;i<N;i+=2){rs[i]=i+1;rs[i+1]=i;}
  vector<Mt>G;mt19937 rg(seed);if(sec<=0){Mt p;p.fill(-1);gen(p);for(auto&a:all)if(disj(a,rs))G.push_back(a);if(seed)shuffle(G.begin(),G.end(),rg);}
  int id,k,d0,d1,s0,s1,e[4];while(scanf("%d %d %d %d %d %d %d %d %d %d",&id,&k,&d0,&d1,&s0,&s1,e,e+1,e+2,e+3)==10){
    auto inU=[&](int x){x=abs(x);if(odd){if(x&1)return false;x/=2;if(!x)return true;}return x&&((x&1)?x<d1:x<d0);};auto inV=[&](int x){x=abs(x);if(odd){if(x&1)return false;x/=2;}return x&&((x&1)?x<s1:x<s0);}; set<vector<int>>out; int nt=m-2,U=m+nt;
    auto solve=[&](const Mt&D,const Mt&Xm,const Mt&Ym){ int di[12],sg[12],q=0;for(int i=0;i<N;i++)if(D[i]>i){di[i]=di[D[i]]=q++;sg[i]=1;sg[D[i]]=-1;} double A[12][13];int r=0;const Mt*X=&Xm,*Y=&Ym;
        for(int w=0;w<2;w++){const Mt&M=w?*Y:*X;double z=w?-1:1;for(int i=0;i<N;i++)if(M[i]>i){int j=M[i];double*R=A[r++];for(int t=0;t<=U;t++)R[t]=0;for(int t:{i,j}){R[di[t]]+=sg[t];if(t<4)R[U]+=z*e[t];else R[m+(t-4)/2]-=z*((t&1)?-1:1);}}}
        int piv[12],rk=0;for(int col=0;col<U;col++)piv[col]=-1;bool bad=false;
        for(int col=0;col<U&&rk<r;col++){int b=-1;for(int i=rk;i<r;i++)if(fabs(A[i][col])>1e-9){b=i;break;}if(b<0)continue;if(b!=rk)for(int t=0;t<=U;t++)swap(A[b][t],A[rk][t]);double f=A[rk][col];for(int t=col;t<=U;t++)A[rk][t]/=f;for(int i=0;i<r;i++)if(i!=rk&&fabs(A[i][col])>1e-9){double g=A[i][col];for(int t=col;t<=U;t++)A[i][t]-=g*A[rk][t];}piv[col]=rk++;}
        for(int i=rk;i<r;i++)if(fabs(A[i][U])>1e-6){bad=true;break;} if(bad||U-rk>1)return; int fr=-1;for(int col=0;col<U;col++)if(piv[col]<0)fr=col;
        int lo=fr<0?0:-2*k,hi=fr<0?0:2*k; for(int g=lo;g<=hi&&out.size()<lim;g++){ int val[12];bool ok=true;for(int col=0;col<U&&ok;col++){double x=col==fr?g:A[piv[col]][U]-(fr<0?0:A[piv[col]][fr]*g);int z=(int)lround(x);if(fabs(x-z)>1e-6)ok=false;val[col]=z;}
          if(!ok)continue; for(int j=0;j<m&&ok;j++)if(!inU(val[j]))ok=false;for(int j=0;j<nt&&ok;j++)if(!inV(val[m+j]))ok=false;for(int i=0;i<m&&ok;i++)for(int j=0;j<i;j++)if(abs(val[i])==abs(val[j]))ok=false;for(int i=0;i<nt&&ok;i++)for(int j=0;j<i;j++)if(abs(val[m+i])==abs(val[m+j]))ok=false; if(!ok)continue;
          vector<pair<int,int>>Q;for(int i=0;i<N&&ok;i++){int d=sg[i]*val[di[i]],s=i<4?e[i]:((i&1)?-1:1)*val[m+(i-4)/2];if((s-d)&1){ok=false;break;}int x=(s-d)/2,y=(s+d)/2;if(!x||!y||abs(x)>k||abs(y)>k||(odd&&(!(x&1)||!(y&1))))ok=false;Q.push_back({x,y});} if(!ok)continue;
          for(int i=0;i<N&&ok;i++)for(int j=0;j<i;j++)if(Q[i].first==Q[j].first||Q[i].second==Q[j].second){ok=false;break;} if(!ok)continue; sort(Q.begin(),Q.end());vector<int>key;for(auto&t:Q){key.push_back(t.first);key.push_back(t.second);}out.insert(key);} };
    if(sec<=0){for(auto&D:G){if(out.size()>=lim)break;vector<const Mt*>H;for(auto&a:G)if(disj(a,D))H.push_back(&a);for(auto*X:H){if(out.size()>=lim)break;for(auto*Y:H)if(disj(*X,*Y))solve(D,*X,*Y);}}}
    else{auto t0=chrono::steady_clock::now();auto rm=[&](Mt&a){int w[12];for(int i=0;i<N;i++)w[i]=i;for(int i=N-1;i>0;i--)swap(w[i],w[rg()%(i+1)]);a.fill(-1);for(int i=0;i<N;i+=2){a[w[i]]=w[i+1];a[w[i+1]]=w[i];}};
      Mt D,X,Y;for(long it=0;out.size()<lim;it++){if(!(it&4095)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec)break;do rm(D);while(!disj(D,rs));do rm(X);while(!disj(X,rs)||!disj(X,D));do rm(Y);while(!disj(Y,rs)||!disj(Y,D)||!disj(Y,X));solve(D,X,Y);}}
    for(auto&key:out){printf("%d",id);for(int x:key)printf(" %d",x);puts("");}fflush(stdout);} }

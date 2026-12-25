// Knots WITHOUT a queen in the centre, kind 00 (halved coordinates): 2m+1 queens. The central column, row, difference and sum
// (label 0) are taken by different queens. Sums: 0, the four excess sums, and m-2 pairs +-t; differences and columns: 0 and m pairs.
// Chain: order the queens at random; neighbours alternately have opposite columns and opposite differences. This fixes every
// difference as a linear form in the unknown t's and makes columns and differences right by construction. Then guess the queen with
// row 0 and a few pairs with opposite rows, solve for the t's exactly, and test whether all rows are symmetric.
// args: m limit seed seconds.  stdin: id k d0 d1 s0 s1 e1 e2 e3 e4.  output: id x y x y ...
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <algorithm>
#include <random>
#include <chrono>
using namespace std; typedef long long ll;
int main(int c,char**v){const int m=atoi(v[1]),N=2*m+1,nt=m-2;size_t lim=atol(v[2]);mt19937 rg(atoi(v[3]));double sec=atof(v[4]);
  int id,k,d0,d1,s0,s1,e[5]={0};while(scanf("%d %d %d %d %d %d %d %d %d %d",&id,&k,&d0,&d1,&s0,&s1,e+1,e+2,e+3,e+4)==10){
    auto inU=[&](int x){x=abs(x);return x&&((x&1)?x<d1:x<d0);};auto inV=[&](int x){x=abs(x);return x&&((x&1)?x<s1:x<s0);};
    set<vector<int>>out;auto t0=chrono::steady_clock::now();ll tries=0,sym=0;int S[16][6]={},D[16][6],W[16][6],p[16];
    for(int i=0;i<5;i++)S[i][0]=e[i];for(int i=5;i<N;i++)S[i][1+(i-5)/2]=(i&1)?1:-1;for(int i=0;i<N;i++)p[i]=i;
    while(out.size()<lim){if(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec)break;
      for(int rep=0;rep<256;rep++){for(int i=N-1;i>0;i--)swap(p[i],p[rg()%(i+1)]);if(!p[0]||!p[N-1])continue;
        for(int j=0;j<=nt;j++){int d=0;D[p[0]][j]=0;for(int i=1;i<N;i++){d=(i&1)?S[p[i-1]][j]+S[p[i]][j]-d:-d;D[p[i]][j]=d;}}
        for(int i=0;i<N;i++)for(int j=0;j<=nt;j++)W[i][j]=S[i][j]+D[i][j];           // W = 2*row
        for(int g=0;g<24;g++){tries++;int w[16];for(int i=0;i<N;i++)w[i]=i;for(int i=0;i<2*nt-1&&i<N-1;i++)swap(w[i],w[i+rg()%(N-i)]);
          ll A[5][6];for(int r=0;r<nt;r++)for(int j=0;j<=nt;j++)A[r][j]=r?W[w[2*r-1]][j]+W[w[2*r]][j]:W[w[0]][j];
          bool ok=true;int t[6]={1};                                                   // fraction-free elimination, small integers
          for(int q=0;q<nt&&ok;q++){int b=-1;for(int r=q;r<nt;r++)if(A[r][q+1]){b=r;break;}if(b<0){ok=false;break;}if(b!=q)for(int j=0;j<=nt;j++)swap(A[b][j],A[q][j]);for(int r=0;r<nt;r++)if(r!=q&&A[r][q+1]){ll f=A[r][q+1],h=A[q][q+1];for(int j=0;j<=nt;j++)A[r][j]=A[r][j]*h-A[q][j]*f;}}
          if(!ok)continue;for(int q=0;q<nt;q++){if(A[q][0]%A[q][q+1]){ok=false;break;}ll z=-A[q][0]/A[q][q+1];if(z>4*k||z<-4*k||!inV((int)z)){ok=false;break;}t[q+1]=(int)z;}if(!ok)continue;
          int R[16],so[16];for(int i=0;i<N;i++){R[i]=0;for(int j=0;j<=nt;j++)R[i]+=W[i][j]*t[j];so[i]=R[i];}sort(so,so+N);for(int i=0;i<=m&&ok;i++)if(so[i]+so[N-1-i])ok=false;for(int i=1;i<N&&ok;i++)if(so[i]==so[i-1])ok=false;if(!ok)continue;sym++;
          vector<pair<int,int>>Q;set<int>xs,ds,ts;for(int i=0;i<N&&ok;i++){int s=0,d=0;for(int j=0;j<=nt;j++){s+=S[i][j]*t[j];d+=D[i][j]*t[j];}if((s-d)&1){ok=false;break;}int x=(s-d)/2,y=(s+d)/2;if(abs(x)>k||abs(y)>k||!xs.insert(x).second||!ds.insert(d).second||(d&&!inU(d)))ok=false;if(i>=5&&!ts.insert(s).second)ok=false;Q.push_back({x,y});}if(!ok)continue;
          sort(Q.begin(),Q.end());for(auto&z:Q)if(binary_search(Q.begin(),Q.end(),make_pair(-z.first,-z.second)))ok=false;if(!ok)continue;vector<int>key;for(auto&z:Q){key.push_back(z.first);key.push_back(z.second);}out.insert(key);}}}
    for(auto&key:out){printf("%d",id);for(int x:key)printf(" %d",x);puts("");}fflush(stdout);fprintf(stderr,"tries %lld, symmetric rows %lld\n",tries,sym);}}

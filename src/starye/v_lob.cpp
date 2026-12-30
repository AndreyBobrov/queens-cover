// Brute force for small odd boards: every orthodox placement of m=(n+1)/2 queens that covers the board; prints its line sets
// in the format of perebor (index left out), once each. Same symmetry restrictions. Independent of the lemma.  args: n
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
#include <string>
#include <algorithm>
using namespace std;
int main(int c,char**v){int n=atoi(v[1]),h=(n-1)/2,m=(n+1)/2;long cnt=0;set<string>out;
  for(int kind=0;kind<3;kind++){int px=kind==0?0:1,py=kind==1?1:0;vector<int>X,Y;for(int x=-h;x<=h;x++){if((x&1)==px)X.push_back(x);if((x&1)==py)Y.push_back(x);}int xa=m-X.size(),xb=m-Y.size();if(xa<0||xb<0||xa>1||xb>1)continue;
    for(int a=xa?-h:0;a<=(xa?h:0);a++)for(int b=xb?-h:0;b<=(xb?h:0);b++){if(px==py&&xa&&(a<0||abs(b)>a))continue;if(px!=py&&((xb&&b<0)||(xa&&a<0)))continue;
      auto x=X,y=Y;if(xa)x.push_back(a);if(xb)y.push_back(b);sort(x.begin(),x.end());sort(y.begin(),y.end());
      vector<pair<int,int>>need;for(int p=-h;p<=h;p++)if(!count(x.begin(),x.end(),p))for(int q=-h;q<=h;q++)if(!count(y.begin(),y.end(),q))need.push_back({q-p+2*h,q+p+2*h});
      do{vector<char>D(4*h+1,0),S(4*h+1,0);for(int i=0;i<m;i++){D[y[i]-x[i]+2*h]=1;S[y[i]+x[i]+2*h]=1;}bool ok=true;for(auto&z:need)if(!D[z.first]&&!S[z.second]){ok=false;break;}if(!ok)continue;cnt++;
        map<int,int>M[4];for(int i=0;i<m;i++){M[0][x[i]]++;M[1][y[i]]++;M[2][y[i]-x[i]]++;M[3][y[i]+x[i]]++;}string s=to_string(px)+to_string(py)+":"+to_string(xa?a:9999)+":"+to_string(xb?b:9999);for(auto&f:M){s+=" "+to_string(f.size());for(auto&p:f)s+=" "+to_string(p.first)+" "+to_string(p.second);}out.insert(s);
      }while(next_permutation(y.begin(),y.end()));}}
  for(auto&s:out)puts(s.c_str());fprintf(stderr,"n=%d placements %ld, different line sets %zu\n",n,cnt,out.size());}

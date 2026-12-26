// Tries every stand-in for the centre queen (zamena.txt) on the sets of lines given by "linii n t lo hi empty m" and keeps the ones whose queens all stand in natural places:
// the log-odds of a queen are the multipliers of its two diagonals, its row and its column added up (about -3 to -5 is usual, below -14 is refused).
// usage: linii ... | mesta n zamena.txt per_shape most      output: set total worst shape x y x y ...
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <algorithm>
#include <fstream>
#include <sstream>
#include <iostream>
#include <string>
#include <cmath>
using namespace std; typedef long long ll;
int main(int ac,char**av){int n=atoi(av[1]),k=(n-1)/4,pf=atoi(av[3]),top=atoi(av[4]);struct F{int m,d;vector<array<int,4>> q;};vector<F> fs;{ifstream f(av[2]);string l;while(getline(f,l)){istringstream s(l);F a;int M;s>>a.m>>a.d>>M;for(int i=0;i<a.m;i++){array<int,4> q{};if(M==0&&a.d==2)s>>q[0]>>q[1]>>q[2]>>q[3];else{s>>q[0]>>q[1];q[0]*=2;q[1]*=2;a.d=1;}a.q.push_back(q);}fs.push_back(a);}}
  string l1;int set=0;while(getline(cin,l1)){istringstream s(l1);double sp;int p,e[4];s>>sp>>p>>e[0]>>e[1]>>e[2]>>e[3];int q=k-p;vector<double> lu(2*k+1),lv(2*k+1),lm(k+1);{string t;getline(cin,t);istringstream z(t);for(auto*v:{&lu,&lv,&lm})for(double&x:*v)z>>x;}
    for(int z=1;z<=2*k;z++){if(z>(z%2?2*q-1:2*p))lu[z]=-1e4;if(z>(z%2?2*q-3:2*p-2))lv[z]=-1e4;}
    struct R{double s,w;int f;vector<pair<int,int>> q;};vector<R> best;
    for(size_t fi=0;fi<fs.size();fi++){auto&f=fs[fi];vector<R> mine;int M1=0,M2=0;for(auto&z:f.q){M1=max({M1,abs(z[0]),abs(z[1])});M2=max({M2,abs(z[2]),abs(z[3])});}
      int A=f.d==1?2*k/M1:4*k,B=f.d==1?0:4*k; for(int a=(f.d==1?1:0);a<=A;a++)for(int b=-B;b<=B;b++){if(!a&&b<=0)continue; double w=0,sw[2]={0,0},ww[2]={0,0};bool ok=true;int X[16],Y[16];for(int i=0;i<f.m&&ok;i++){int x=a*f.q[i][0]+b*f.q[i][2],y=a*f.q[i][1]+b*f.q[i][3];if((x|y)&1||abs(x)>2*k||abs(y)>2*k){ok=false;break;}X[i]=x/2;Y[i]=y/2;}if(!ok)continue;
          for(int i=0;i<f.m;i++){int d=abs(Y[i]-X[i]),t=abs(X[i]+Y[i]);double c=lm[abs(X[i])]+lm[abs(Y[i])];double o0=lu[d]+lv[t]+c,o1=lu[t]+lv[d]+c;sw[0]+=o0;sw[1]+=o1;ww[0]=min(ww[0],o0);ww[1]=min(ww[1],o1);}
          for(int g=0;g<2;g++){if(ww[g]<-14)continue;for(int i=0;i<f.m&&ok;i++)for(int j=0;j<i&&ok;j++)if(X[i]==X[j]||Y[i]==Y[j]||X[i]-Y[i]==X[j]-Y[j]||X[i]+Y[i]==X[j]+Y[j])ok=false;if(!ok)break;R r;r.s=sw[g];r.w=ww[g];r.f=fi;for(int i=0;i<f.m;i++)r.q.push_back({g?-X[i]:X[i],Y[i]});mine.push_back(r);}}
      sort(mine.begin(),mine.end(),[](const R&a,const R&b){return a.s>b.s;});if((int)mine.size()>pf)mine.resize(pf);for(auto&r:mine)best.push_back(r);}
    sort(best.begin(),best.end(),[](const R&a,const R&b){return a.s>b.s;});vector<int> fams;for(auto&r:best)fams.push_back(r.f);sort(fams.begin(),fams.end());fams.erase(unique(fams.begin(),fams.end()),fams.end());if(getenv("SAY"))fprintf(stderr,"set %d (lines %.1f): members with every queen above -14: %zu from %zu shapes; best per queen %.2f\n",set,sp,best.size(),fams.size(),best.empty()?0.:best[0].s/best[0].q.size());
    for(int i=0;i<(int)best.size()&&i<top;i++){printf("%d %.1f %.1f %d",set,best[i].s,best[i].w,best[i].f);for(auto&z:best[i].q)printf(" %d %d",z.first,z.second);puts("");}set++;}}

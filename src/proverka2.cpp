// Second, independent checker: walks every queen's 8 rays over an explicit board and counts squares not reached.
// usage: proverka2 n < "x y" lines (zero-based). Shares no code with the search.
#include <iostream>
#include <vector>
#include <set>
#include <cstdlib>
int main(int argc,char**argv){
  int n=std::atoi(argv[1]); std::vector<std::vector<char>> hit(n,std::vector<char>(n,0)); std::set<std::pair<int,int>> q; int x,y; bool bad=false;
  while(std::cin>>x>>y){ if(x<0||y<0||x>=n||y>=n) bad=true; else q.insert({x,y}); }
  for(auto&p:q) for(int dx=-1;dx<=1;dx++) for(int dy=-1;dy<=1;dy++){ int a=p.first,b=p.second; do{ hit[a][b]=1; a+=dx;b+=dy; }while((dx||dy)&&a>=0&&b>=0&&a<n&&b<n); }
  long miss=0; for(auto&r:hit) for(char c:r) miss+=!c;
  std::cout<<"n="<<n<<" queens="<<q.size()<<" need="<<(n+1)/2<<" uncovered="<<miss<<(bad?" OUT_OF_BOARD":"")<<((miss==0&&!bad&&(int)q.size()==(n+1)/2)?" OK":" FAIL")<<"\n"; return 0; }

// Knots for placements that are quarter-turn symmetric outside the knot (halved coordinates, n=4k+1, centre queen).
// A half-turn symmetric placement is a bijection between difference labels U and sum labels V: the pair (u,v) uses the coordinate
// magnitudes (u+v)/2 and |u-v|/2, and every magnitude 1..k is used twice. A quarter-turn orbit is a 2-cycle u<->v.
// The knot is a set of paths from the labels of V\U to the labels of U\V through common labels, and optionally one more cycle of length >=3; inside it every magnitude is used twice or not at all.
// The rest (common labels L, magnitudes M, each once) must be split into 2-cycles; a lattice test modulo prime powers rejects impossible rests.
// args: cmin cmax seconds limit seed [cycle].  stdin: k |U| U.. |V| V..   output: c  path labels (paths separated by -1, a cycle starts with -2 and ends with its first label)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <map>
#include <set>
#include <random>
#include <algorithm>
#include <chrono>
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
static int k,c,P; static vector<int> com,st,en,cnt; static vector<char> free_; static set<vector<int>> out; static vector<int> path; static size_t lim; static mt19937 rg;
static chrono::steady_clock::time_point t0; static double sec; static bool stop_; static long nodes,tested; static int first_;
static bool rest_ok(){ vector<int>L,M; for(int x:com) if(free_[x]) L.push_back(x); for(int m=1;m<=k;m++) if(!cnt[m]) M.push_back(m); if(L.size()!=M.size()||L.size()%2) return false;
  map<int,int> im; for(size_t i=0;i<M.size();i++) im[M[i]]=L.size()+i; int R=L.size()+M.size(); vector<vector<ll>> A(R);
  for(size_t i=0;i<L.size();i++) for(size_t j=i+1;j<L.size();j++) if(!((L[i]^L[j])&1)){ auto a=im.find((L[i]+L[j])/2),b=im.find((L[j]-L[i])/2); if(a==im.end()||b==im.end()) continue; for(auto&r:A) r.push_back(0); A[i].back()=A[j].back()=1; A[a->second].back()++; A[b->second].back()++; }
  for(auto&r:A) r.push_back(1); return solvable(A,2,8)&&solvable(A,3,3)&&solvable(A,5,2); }
static void go(int p,int cur,int left,int open,vector<int>&len,int in){ // p: path index, left: steps left overall, in: steps left in this path
  if(stop_) return; if(!(++nodes&1023)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec){stop_=true;return;}
  if(in==0){ if(p+1==(int)len.size()){ if(open==0){tested++; if(rest_ok()){out.insert(path); if(out.size()>=lim) stop_=true;}} return; }
    if(p+1<P){ path.push_back(-1); path.push_back(st[p+1]); go(p+1,st[p+1],left,open,len,len[p+1]); path.pop_back(); path.pop_back(); return; }
    vector<int> S; for(int x:com) if(free_[x]) S.push_back(x); shuffle(S.begin(),S.end(),rg);          // the cycle: first label is its smallest
    for(int x:S){ first_=x; free_[x]=0; path.push_back(-2); path.push_back(x); go(p+1,x,left,open,len,len[p+1]); path.pop_back(); path.pop_back(); free_[x]=1; if(stop_) return; } return; }
  auto step=[&](int y){ if(p==P&&in>1&&y<first_) return; int a=(cur+y)/2,b=abs(cur-y)/2; if(a>k||!b||cnt[a]>1||cnt[b]>1) return; int no=open+(cnt[a]?-1:1)+(cnt[b]?-1:1); if(no>2*(left-1)) return;
    cnt[a]++; cnt[b]++; bool lab=in>1; if(lab) free_[y]=0; path.push_back(y); go(p,y,left-1,no,len,in-1); path.pop_back(); if(lab) free_[y]=1; cnt[a]--; cnt[b]--; };
  if(in==1){ step(p==P?first_:en[p]); return; }
  if(open+2<=2*(left-1)){ vector<int> C; for(int x:com) if(free_[x]&&!((x^cur)&1)&&x!=cur) C.push_back(x); shuffle(C.begin(),C.end(),rg); for(int y:C){step(y); if(stop_) return;} }
  else { set<int> C; for(int m=1;m<=k;m++) if(cnt[m]==1) for(int y:{2*m-cur,cur-2*m,cur+2*m}) if(y>0&&y<(int)free_.size()&&free_[y]&&y!=cur) C.insert(y); vector<int>D(C.begin(),C.end()); shuffle(D.begin(),D.end(),rg); for(int y:D){step(y); if(stop_) return;} } }
int main(int ac,char**v){ int c0=atoi(v[1]),c1=atoi(v[2]); sec=atof(v[3]); lim=atol(v[4]); rg.seed(atoi(v[5])); bool cyc=ac>6; int a,b; if(scanf("%d %d",&k,&a)!=2) return 2; vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2;if(scanf("%d",&b)!=1)return 2;vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2;
  multiset<int> A(U.begin(),U.end()),B(V.begin(),V.end()); for(int x:U){auto i=B.find(x);if(i!=B.end()){B.erase(i);A.erase(A.find(x));com.push_back(x);}} st.assign(B.begin(),B.end()); en.assign(A.begin(),A.end()); P=st.size();
  sort(com.begin(),com.end()); if(adjacent_find(com.begin(),com.end())!=com.end()){puts("REPEATED");return 1;} // an excess label equal on both sides and to a required one: not handled
  free_.assign(4*k+4,0); for(int x:com) free_[x]=1; cnt.assign(4*k+4,0); t0=chrono::steady_clock::now();
  if(P==0&&k%2==0&&rest_ok()) puts("0");
  sort(en.begin(),en.end()); 
  for(c=c0;c<=c1;c++) if((k-c)%2==0&&c>=P&&(P||(cyc&&c>2))){ stop_=false; out.clear(); nodes=tested=0; t0=chrono::steady_clock::now(); vector<int> e0=en;
    do{ bool par=true; for(int i=0;i<P;i++) par&=!((st[i]^en[i])&1); if(!par) continue; vector<int> len(P,1); 
        // all compositions of c into P parts
        vector<vector<int>> W; if(P==1) W.push_back({c}); else for(int i=1;i<c;i++) W.push_back({i,c-i}); shuffle(W.begin(),W.end(),rg);
        if(cyc){ vector<vector<int>> X; if(!P) X.push_back({c}); else for(int z=3;z<=c-P;z++){ if(P==1) X.push_back({c-z,z}); else for(int i=1;i<c-z;i++) X.push_back({i,c-z-i,z}); } W=X; shuffle(W.begin(),W.end(),rg); }
        for(auto&w:W){ if(P){path.assign(1,st[0]); go(0,st[0],c,0,w,w[0]);} else {path.clear(); go(-1,0,c,0,w,0);} if(stop_) break; } } while(!stop_&&next_permutation(en.begin(),en.end())); en=e0;
    fprintf(stderr,"c=%d closed knots %ld, pass lattice %zu, %.1fs%s\n",c,tested,out.size(),chrono::duration<double>(chrono::steady_clock::now()-t0).count(),stop_?" (stopped)":" (complete)");
    for(auto&q:out){printf("%d",c);for(int x:q)printf(" %d",x);puts("");} fflush(stdout); } }

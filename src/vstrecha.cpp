// Long chains for quarter-turn knots by meeting in the middle (same task as uzly90.cpp, one or two paths, no cycle).
// The labels of V\U and U\V are joined by a short path of i pairs in the smaller parity class and a long path of j pairs in the larger one.
// Every magnitude must end up used twice or not at all, so the xor of random 64-bit keys of the used magnitudes is 0. Beginnings of 5 pairs are
// stored in one shared table (a slot: 50 bits of labels, 14 bits of tag), endings of j-5 pairs are sampled and looked up by all threads.
// Hits are checked exactly, then by the lattice test.   Labels must be below 1024.
// args: i j seconds limit seed threads [log2 slots].  stdin as uzly90 with |A| given, then optionally a list "u v u v .." of allowed pairs (difference label, sum label).  output: c path -1 path
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
#include <set>
#include <random>
#include <chrono>
#include <array>
#include <atomic>
#include <mutex>
#include <thread>
#include "reshetka.h"
int main(int ac,char**v){ int I=atoi(v[1]),J=atoi(v[2]); double sec=atof(v[3]); size_t lim=atol(v[4]); int seed=atoi(v[5]),W=atoi(v[6]),bits=ac>7?atoi(v[7]):26; mt19937_64 rg(seed); int k,a,b; if(scanf("%d %d",&k,&a)!=2) return 2;
  vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2;if(scanf("%d",&b)!=1)return 2;vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2; vector<int> base(4*k+4,0); int na=0; if(scanf("%d",&na)==1) for(int q=0,x;q<na;q++){if(scanf("%d",&x)!=1)return 2;base[x]++;}
  vector<vector<char>> allow(4*k+4,vector<char>(4*k+4,1)); { int x,y; bool first=true; while(scanf("%d %d",&x,&y)==2){ if(first) for(auto&r:allow) fill(r.begin(),r.end(),0); first=false; allow[x][y]=1; } }
  multiset<int> A(U.begin(),U.end()),B(V.begin(),V.end()); vector<int> cl[2]; for(int x:U){auto q=B.find(x);if(q!=B.end()){B.erase(q);A.erase(A.find(x));cl[x&1].push_back(x);}}
  if(A.size()!=B.size()||A.size()<1||A.size()>2||J<7||(U.size()-I-J)%2) return 1; int big=cl[1].size()>cl[0].size(),s[2]={0,0},e[2]={0,0}; for(int x:B){if(s[x&1])return 1;s[x&1]=x;} for(int x:A){if(e[x&1])return 1;e[x&1]=x;}
  if(!s[big]||!e[big]||!s[!big]!=!e[!big]||(I>0)!=(s[!big]>0)) return 1;
  auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  vector<uint64_t> H(4*k+4),G(4*k+4); for(auto&x:H)x=rg(); for(auto&x:G)x=rg(); uint64_t T=0; for(size_t m=0;m<base.size();m++) if(base[m]&1) T^=H[m];
  auto key=[&](int x,int y,uint64_t&h){int p=(x+y)/2,q=abs(x-y)/2;if(p>k||!q||base[p]>1||base[q]>1)return false;h=H[p]^H[q];return true;};
  vector<pair<uint64_t,vector<int>>> S; { vector<int> p{s[!big]}; auto f=[&](auto&&self,int left,uint64_t h)->void{ uint64_t w; if(left==1){if(allow[e[!big]][p.back()]&&key(p.back(),e[!big],w)){S.push_back({h^w,p});S.back().second.push_back(e[!big]);}return;} for(int y:cl[!big]){bool u=false;for(int z:p)u|=z==y;if(u||!allow[y][p.back()]||!key(p.back(),y,w))continue;p.push_back(y);self(self,left-1,h^w);p.pop_back();} }; if(I) f(f,I,T); else S.push_back({T,{}}); }
  if(S.empty()) return 0; shuffle(S.begin(),S.end(),rg); if(S.size()>200) S.resize(200);
  const vector<int>&C=cl[big]; const int nc=C.size(); size_t slots=size_t(1)<<bits,mask=slots-1,cap=slots*0.65; vector<uint64_t> K(slots,0); atomic<size_t> stored{0}; atomic<int> nx{0};
  // nxt[x]: labels that can follow x, prv[x]: labels that can precede x, with the keys of the pair; along a path the earlier label is the sum
  vector<vector<pair<int,uint64_t>>> nxt(4*k+4),prv(4*k+4); { vector<int> from=C; from.push_back(s[big]); from.push_back(e[big]); for(int x:from) if(nxt[x].empty()&&prv[x].empty()) for(int y:C){uint64_t w; if(y!=x&&key(x,y,w)){if(allow[y][x])nxt[x].push_back({y,w}); if(allow[x][y])prv[x].push_back({y,w});}} }
  double deg=0; for(int x:C) deg+=nxt[x].size(); deg/=nc; double keep=min(1.0,cap/(nxt[s[big]].size()*pow(deg,4)*0.9)); int s0=s[big],e0=e[big];
  auto fill=[&](int id){ mt19937_64 r(seed*1000+id); uint64_t thr=keep>=1?~0ull:(uint64_t)(keep*1.8446744e19); vector<pair<int,int>> jobs; for(size_t i=0;i<nxt[s0].size();i++) for(size_t j=0;j<nxt[nxt[s0][i].first].size();j++) jobs.push_back({i,j});
    for(int t;(t=nx++)<(int)jobs.size();){ auto[x,h1]=nxt[s0][jobs[t].first]; auto[y,h2]=nxt[x][jobs[t].second]; if(stored>cap) return; for(auto[z,h3]:nxt[y]) if(z!=x) for(auto[w,h4]:nxt[z]) if(w!=x&&w!=y) for(auto[q,h5]:nxt[w]) if(q!=x&&q!=y&&q!=z){ if(keep<1&&r()>thr) continue;
      uint64_t c=h1^h2^h3^h4^h5^G[q],val=(c&~((1ull<<50)-1))|(uint64_t)x|(uint64_t)y<<10|(uint64_t)z<<20|(uint64_t)w<<30|(uint64_t)q<<40; size_t i=c&mask; for(;;i=(i+1)&mask) if(!K[i]&&__sync_bool_compare_and_swap(&K[i],0ull,val)) break; stored++; } } };
  { vector<thread> th; for(int i=0;i<W;i++) th.emplace_back(fill,i); for(auto&t:th) t.join(); } double tf=el();
  set<vector<int>> seen; mutex mx; atomic<long> hits{0}; long closed=0,good=0; atomic<uint64_t> looks{0}; int nb=J-5; atomic<bool> stop{false};
  auto check=[&](const vector<int>&sp,uint64_t pt,const int*q){ vector<int> lp{s0}; for(int z=0;z<5;z++) lp.push_back((pt>>(10*z))&1023); for(int z=nb-1;z>=0;z--) lp.push_back(q[z]); for(size_t i=0;i<lp.size();i++) for(size_t j=0;j<i;j++) if(lp[i]==lp[j]) return; vector<int> n=base; for(const vector<int>*p:initializer_list<const vector<int>*>{&sp,&lp}) for(size_t z=0;z+1<p->size();z++){n[((*p)[z]+(*p)[z+1])/2]++;n[abs((*p)[z]-(*p)[z+1])/2]++;} for(int x:n) if(x!=0&&x!=2) return; hits++;
    vector<int> full(sp); if(I) full.push_back(-1); full.insert(full.end(),lp.begin(),lp.end()); lock_guard<mutex> g(mx); if(stop||!seen.insert(full).second) return; closed++; set<int> d(lp.begin(),lp.end()); for(int x:sp) d.insert(x);
    vector<int>L,M; for(auto&c:cl) for(int x:c) if(!d.count(x)) L.push_back(x); for(int m=1;m<=k;m++) if(!n[m]) M.push_back(m); if(L.size()!=M.size()||L.size()%2) return; map<int,int> im; for(size_t z=0;z<M.size();z++) im[M[z]]=L.size()+z; vector<vector<ll>> R(L.size()+M.size());
    for(size_t x=0;x<L.size();x++) for(size_t y=x+1;y<L.size();y++) if(!((L[x]^L[y])&1)){auto f=im.find((L[x]+L[y])/2),g=im.find(abs(L[y]-L[x])/2);if(f==im.end()||g==im.end())continue;for(auto&r:R)r.push_back(0);R[x].back()=R[y].back()=1;R[f->second].back()++;R[g->second].back()++;} for(auto&r:R)r.push_back(1);
    if(!(solvable(R,2,8)&&solvable(R,3,3)&&solvable(R,5,2))) return; good++; printf("%d",I+J); for(int x:full) printf(" %d",x); puts(""); if((size_t)good>=lim) stop=true; };
  // ending: q[0]=e, q[1..nb-1] free, then the join label x (the last label of a stored beginning)
  atomic<int> job{0}; const bool whole=pow(deg,nb-1)*deg*S.size()/(4e7*W)<sec; // the full space fits: enumerate it once
  auto work=[&](int id){ mt19937_64 r(seed*7777+id); int q[16]; q[0]=e0; const int fr=nb-1; const size_t Q=S.size(); vector<uint64_t> kb(Q*(nc+1)); vector<int> xb(nc+1); uint64_t my=0;
    auto last=[&](int p,uint64_t hh){ int m=0; for(auto[x,w]:prv[p]){ uint64_t t=hh^w^G[x]; for(size_t i=0;i<Q;i++){uint64_t c=t^S[i].first;kb[m*Q+i]=c;__builtin_prefetch(&K[c&mask]);} xb[m++]=x; } my+=m*Q;
      for(int u=0;u<m;u++) for(size_t i=0;i<Q;i++){ uint64_t c=kb[u*Q+i]; for(size_t z=c&mask;K[z];z=(z+1)&mask) if(((K[z]^c)>>50)==0&&(int)((K[z]>>40)&1023)==xb[u]) check(S[i].second,K[z],q); } };
    auto rec=[&](auto&&self,int z,uint64_t hh)->void{ if(stop||(z==fr&&el()>sec+tf)) return; if(z>fr){last(q[fr],hh);return;} for(auto[x,w]:prv[q[z-1]]){bool u=false;for(int t=1;t<z;t++)u|=q[t]==x;if(u)continue;q[z]=x;self(self,z+1,hh^w);} };
    if(fr==0){ if(id==0) last(e0,0); }
    else if(whole){ for(int t;(t=job++)<(int)prv[e0].size();){auto[x,w]=prv[e0][t];q[1]=x;rec(rec,2,w);} }
    else while(!stop&&el()<sec+tf){ uint64_t h=0; bool ok=true; int z=1; for(;z<=fr-1&&ok;z++){auto&N=prv[q[z-1]];if(N.empty()){ok=false;break;}auto[x,w]=N[r()%N.size()];for(int t=1;t<z;t++)ok&=q[t]!=x;q[z]=x;h^=w;} if(ok) rec(rec,fr,h); }
    looks+=my; };
  { vector<thread> th; for(int i=0;i<W;i++) th.emplace_back(work,i); for(auto&t:th) t.join(); }
  fprintf(stderr,"i=%d j=%d stored %.1e (%.0f%%, %.1fs) short %zu lookups %.1e%s closed %ld good %ld %.1fs\n",I,J,(double)stored,100*keep,tf,S.size(),(double)looks,whole?" (all)":"",closed,good,el()); }

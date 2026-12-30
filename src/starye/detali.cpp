// Quarter-turn knots assembled from parts (halved coordinates, n=4k+1).
// Open magnitudes are those used once so far: by the core queens, or by a short path that joins a label of V\U to a label of U\V.
// A set of L open magnitudes can be closed by one cycle of L labels in which every pair contains exactly one of them: going round the cycle,
// the next label is 2m+C or 2m-C (up to sign), and the other magnitudes of the pairs must match among themselves.
// For L=4 a cycle exists whenever g-h = +-x+-y. This holds identically for the core (a+b=p+q) and for a path A->t->B with any t.
// Such parts can be chained, A->t->B and B->t'->C. The number of pairs of odd labels in a closed part is even, so an odd path has an even length.
// Parts: core, even path, odd path with 1..3 pairs; they are closed separately or together (up to 8 open magnitudes) and combined.
// Longer cycles leave a free parameter and give many more parts; they are found by a depth-first search over plausible pairs, part by part.
// args: how_many [most pairs in a path [seconds for the search [most pairs in a part]]].  stdin: k |U| U.. |V| V.. |A| A..  u v weight ...    output: c path -1 path -2 cycle .. , best product of weights first
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <map>
#include <set>
#include <bitset>
#include <functional>
#include <chrono>
#include <random>
#include <array>
#include "../reshetka.h"
typedef bitset<2048> Bs; struct Part{ Bs lab,mag; vector<vector<int>> seg; double lp; int c; };  // seg: path labels, or cycle labels preceded by -2
static int k; static vector<vector<float>> lw; static vector<char> com; static vector<int> comv; static Bs coreMag;
static double pairlw(int late,int early){ return lw[late][early]; } // the earlier label of a path is a sum, the later one a difference
static vector<int> colOnly,rowOnly; // core magnitudes used as a column / as a row only: inside a closed part they must be linked in mixed pairs
static bool orient(const vector<vector<int>>&seg){ map<int,vector<int>> ad; vector<pair<int,int>> P; for(auto&g:seg){ bool cy=g[0]==-2; int f=cy?1:0,n=g.size(); for(int i=f;i<n;i++){int a=g[i],b; if(i+1<n)b=g[i+1];else if(cy)b=g[f];else break; P.push_back({(a+b)/2,abs(a-b)/2});ad[P.back().first].push_back(P.size()-1);ad[P.back().second].push_back(P.size()-1);} }
  for(int m0:colOnly){ int m=m0,i=-1; for(;;){int j=-1;for(int e:ad[m])if(e!=i)j=e;if(j<0)break;i=j;m=P[j].first==m?P[j].second:P[j].first;} if(find(rowOnly.begin(),rowOnly.end(),m)==rowOnly.end()) return false; } return true; }
static void close_(const vector<int>&op,const Part&base,vector<Part>&out){ const int L=op.size(); if(L==0){out.push_back(base);return;} if(L<4||L>8) return; int ord[8],c[9],s[9]; bool used[8]={0}; set<vector<int>> seen;
  auto leaf=[&](){ int cc=c[L],lo=0,hi=0; if(cc){lo=hi=s[L]>0?-cc/2:cc/2;} else {lo=0;hi=comv.size()-1;}
    for(int z=lo;z<=hi;z++){ int X=cc?z:comv[z],C[8]; bool ok=true; for(int i=0;i<L&&ok;i++){C[i]=abs(s[i]*X+c[i]); ok=C[i]>0&&C[i]<=2*k&&com[C[i]]&&!base.lab[C[i]]; for(int j=0;j<i&&ok;j++) ok=C[i]!=C[j];} if(!ok) continue;
      int in[8]; for(int i=0;i<L&&ok;i++){int a=C[i],b=C[(i+1)%L],p=(a+b)/2,q=abs(a-b)/2,m=op[ord[i]]; if(p==m) in[i]=q; else if(q==m) in[i]=p; else {ok=false;break;} ok=in[i]>0&&in[i]<=k&&!base.mag[in[i]];} if(!ok) continue;
      for(int i=0;i<L&&ok;i++){int n=0;for(int j=0;j<L;j++)n+=in[j]==in[i];ok=n==2;} if(!ok) continue; double f=0,g=0; for(int i=0;i<L;i++){f+=pairlw(C[(i+1)%L],C[i]);g+=pairlw(C[i],C[(i+1)%L]);} if(max(f,g)<-1e5) continue;
      vector<int> cy{-2}; if(f>=g) cy.insert(cy.end(),C,C+L); else for(int i=L-1;i>=0;i--) cy.push_back(C[i]); vector<int> key(C,C+L); rotate(key.begin(),min_element(key.begin(),key.end()),key.end()); if(key[1]>key[L-1]) reverse(key.begin()+1,key.end()); if(!seen.insert(key).second) continue;
      Part p=base; for(int i=0;i<L;i++){p.lab[C[i]]=1;p.mag[in[i]]=1;} p.seg.push_back(cy); p.lp+=max(f,g); p.c+=L; if((base.mag&coreMag).any()&&!orient(p.seg)) continue; out.push_back(p); } };
  function<void(int)> go=[&](int i){ if(i==L){leaf();return;} for(int j=(i==0?0:1);j<(i==0?1:L);j++) if(!used[j]){used[j]=1;ord[i]=j;for(int t:{1,-1}){s[i+1]=t*s[i];c[i+1]=t*c[i]+2*op[j];go(i+1);}used[j]=0;} };
  s[0]=1;c[0]=0;go(0); }
// one part by depth-first search: core magnitudes (optional), one path st->en (optional), one cycle (optional); c pairs at most
static vector<vector<int>> after; static mt19937 rg(1);
static void dfsPart(int st,int en,bool core,int m,int z,double sec,vector<Part>&out,size_t cap){ // path of m pairs, cycle of z labels
  vector<char> cnt(2*k+2,0),used(2*k+2,0); int open=0; if(core) for(int x=0;x<2048&&x<=k;x++) if(coreMag[x]){cnt[x]=1;open++;} if(!core) for(int x=1;x<=k;x++) if(coreMag[x]) cnt[x]=2; auto t0=chrono::steady_clock::now(); long nodes=0; bool stop=false; vector<int> pa,cy;
  auto emit=[&](double lp){ Part p; p.lp=lp; p.c=m+z; for(int x:pa)p.lab[x]=1; for(int x:cy)p.lab[x]=1; for(int x=1;x<=k;x++) if(cnt[x]&&(core||!coreMag[x])) p.mag[x]=1; if(!pa.empty())p.seg.push_back(pa); if(!cy.empty()){vector<int> q{-2};q.insert(q.end(),cy.begin(),cy.end());p.seg.push_back(q);} if(core&&!orient(p.seg)) return; out.push_back(p); if(out.size()>=cap) stop=true; };
  function<void(int,int,int,double)> go=[&](int cur,int in,int left,double lp){ // in: pairs left in this segment, left: pairs left overall
    if(stop) return; if(!(++nodes&1023)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec){stop=true;return;}
    if(in==0){ if(left==0){if(!open)emit(lp);return;} vector<int> S(comv); shuffle(S.begin(),S.end(),rg); for(int x:S) if(!used[x]){used[x]=1;cy.assign(1,x);go(x,z,left,lp);cy.clear();used[x]=0;if(stop)return;} return; }
    bool cyc=left<=z&&z>0; auto step=[&](int y,bool last){ double w=lw[y][cur]; if(w<-1e5) return; int a=(cur+y)/2,b=abs(cur-y)/2; if(a>k||!b||cnt[a]>1||cnt[b]>1) return; int d=(cnt[a]?-1:1)+(cnt[b]?-1:1); if(open+d>2*(left-1)) return; cnt[a]++;cnt[b]++;open+=d; if(!last){used[y]=1;(cyc?cy:pa).push_back(y);} else if(!cyc) pa.push_back(y); go(y,in-1,left-1,lp+w); if(!last){used[y]=0;(cyc?cy:pa).pop_back();} else if(!cyc) pa.pop_back(); open-=d;cnt[a]--;cnt[b]--; };
    if(in==1){step(cyc?cy[0]:en,true);return;}
    if(open+2<=2*(left-1)){ vector<int> C(after[cur]); shuffle(C.begin(),C.end(),rg); for(int y:C) if(!used[y]){step(y,false);if(stop)return;} }
    else for(int q=1;q<=k;q++) if(cnt[q]==1) for(int y:{2*q-cur,cur-2*q,cur+2*q}) if(y>0&&y<=2*k&&com[y]&&!used[y]&&y!=cur){step(y,false);if(stop)return;} };
  if(m){pa.assign(1,st);go(st,m,m+z,0);} else go(0,0,z,0); }
struct Path{ vector<int> l; vector<int> op; Part base; };
static vector<Path> paths(int st,int en,int m){ vector<Path> R; vector<int> p{st}; function<void(double)> f=[&](double w){ int left=m-(int)p.size()+1; if(left==1){ double x=pairlw(en,p.back()); if(x<-1e5) return; p.push_back(en); map<int,int> n; bool ok=true; for(size_t i=0;i+1<p.size();i++){int a=(p[i]+p[i+1])/2,b=abs(p[i]-p[i+1])/2; ok&=a<=k&&b>0; n[a]++;n[b]++;}
      Path q; q.base.lp=w+x; q.base.c=m; for(auto&z:n){ok&=z.second<3&&!coreMag[z.first]; if(ok&&z.second==1)q.op.push_back(z.first); if(ok)q.base.mag[z.first]=1;} if(ok){q.l=p; for(int z:p) q.base.lab[z]=1; q.base.seg.push_back(p); R.push_back(q);} p.pop_back(); return; }
    for(int y:comv) if(!((y^st)&1)&&find(p.begin(),p.end(),y)==p.end()){ double x=pairlw(y,p.back()); if(x<-1e5) continue; p.push_back(y); f(w+x); p.pop_back(); } }; f(0); return R; }
static bool join(const Part&a,const Part&b,Part&r){ if((a.lab&b.lab).any()||(a.mag&b.mag).any()) return false; r=a; r.lab|=b.lab; r.mag|=b.mag; r.seg.insert(r.seg.end(),b.seg.begin(),b.seg.end()); r.lp+=b.lp; r.c+=b.c; return true; }
static void best(vector<Part>&v,size_t n){ // parts with the same labels and magnitudes are interchangeable: keep one of each
  sort(v.begin(),v.end(),[](const Part&a,const Part&b){return a.lp>b.lp;}); set<pair<size_t,size_t>> seen; size_t w=0; hash<Bs> h; for(size_t i=0;i<v.size()&&w<n;i++) if(seen.insert({h(v[i].lab),h(v[i].mag)}).second){ if(w!=i) v[w]=v[i]; w++; } v.resize(w); }
int main(int ac,char**v){ size_t want=atol(v[1]); int mm=ac>2?atoi(v[2]):3; double sec=ac>3?atof(v[3]):8; int cm=ac>4?atoi(v[4]):8; int a,b,na; if(scanf("%d %d",&k,&a)!=2) return 2; vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&b)!=1)return 2;vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&na)!=1)return 2; map<int,int> cnt; for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1)return 2;cnt[x]++;(i<na/2?colOnly:rowOnly).push_back(x);} { vector<int> a,b; for(int x:colOnly)if(cnt[x]==1)a.push_back(x); for(int x:rowOnly)if(cnt[x]==1)b.push_back(x); colOnly=a;rowOnly=b; }
  lw.assign(2*k+2,vector<float>(2*k+2,-1e6f)); {int x,y;double w; while(scanf("%d %d %lf",&x,&y,&w)==3) lw[x][y]=log(w);} multiset<int> A(U.begin(),U.end()),B(V.begin(),V.end()); com.assign(2*k+2,0); for(int x:U){auto q=B.find(x);if(q!=B.end()){B.erase(q);A.erase(A.find(x));com[x]=1;comv.push_back(x);}} 
  vector<int> core; for(auto&z:cnt){coreMag[z.first]=1;if(z.second==1)core.push_back(z.first);} if(A.size()!=B.size()||A.size()>2) return 1; int st[2]={0,0},en[2]={0,0},np=0; for(int x:B){if(st[x&1])return 1;st[x&1]=x;np++;} for(int x:A){if(en[x&1])return 1;en[x&1]=x;} for(int z:{0,1}) if(!st[z]!=!en[z]) return 1;
  for(int x:A) com[x]=0; for(int x:B) com[x]=0; comv.clear(); for(int x=1;x<=2*k;x++) if(com[x]) comv.push_back(x);
  Part zero; zero.lp=0; zero.c=0; Part cb=zero; cb.mag=coreMag; // lists[mask]: parts that close core (bit 2), even path (bit 0), odd path (bit 1)
  vector<Part> ls[8]; vector<Path> P[2]; for(int z:{0,1}) if(st[z]) for(int m=1;m<=mm;m++) for(auto&p:paths(st[z],en[z],m)) P[z].push_back(p);
  auto uni=[&](vector<const Path*> ps,bool withcore,vector<Part>&out){ Part base=withcore?cb:zero; vector<int> op=withcore?core:vector<int>(); for(auto*p:ps){Part r; if(!join(base,p->base,r)) return; base=r; op.insert(op.end(),p->op.begin(),p->op.end());} if(op.size()>8) return; close_(op,base,out); };
  if(!core.empty()) uni({},true,ls[4]); for(int z:{0,1}) for(auto&p:P[z]){ uni({&p},false,ls[1<<z]); if(!core.empty()&&p.op.size()+core.size()<=(p.l.size()>2&&P[z].size()>200?6:8)) uni({&p},true,ls[4|1<<z]); }
  for(int z:{0,1}) if(st[z]) for(int y:comv) if(!((y^st[z])&1)){ vector<Part> f,g; for(auto&p:paths(st[z],y,2)) close_(p.op,p.base,f); if(f.empty()) continue; for(auto&p:paths(y,en[z],2)) close_(p.op,p.base,g); best(f,60); best(g,60); for(auto&b:g) b.lab[y]=0; for(auto&a:f) for(auto&b:g){Part r; if(join(a,b,r)) ls[1<<z].push_back(r);} }
  if(st[0]&&st[1]) for(auto&p:P[0]) for(auto&q:P[1]){ size_t t=p.op.size()+q.op.size(); if(t<=6) uni({&p,&q},false,ls[3]); if(!core.empty()&&t+core.size()<=8) uni({&p,&q},true,ls[7]); }
  after.assign(2*k+2,{}); for(int x=1;x<=2*k;x++) for(int y:comv) if(y!=x&&lw[y][x]>-1e5) after[x].push_back(y);
  { vector<array<int,3>> W; for(int m=1;m<=4;m++) for(int z=0;m+z<=cm;z++) if(z==0||z>=3) for(int q:{0,1}) if(st[q]) W.push_back({1<<q,m,z}); if(!core.empty()){ for(int z=3;z<=cm-1;z++) W.push_back({4,0,z}); for(int m=1;m<=3;m++) for(int z=0;m+z<=cm;z++) if(z==0||z>=3) for(int q:{0,1}) if(st[q]) W.push_back({4|1<<q,m,z}); }
    for(auto[mask,m,z]:W){ int q=mask&1?0:1; vector<Part> f; dfsPart(m?st[q]:0,m?en[q]:0,mask&4,m,z,sec/W.size()*2,f,20000); best(f,400); ls[mask].insert(ls[mask].end(),f.begin(),f.end()); } }
  const int all=(core.empty()?0:4)|(st[0]?1:0)|(st[1]?2:0); fprintf(stderr,"parts: core %zu even %zu odd %zu both %zu core+even %zu core+odd %zu all %zu",ls[4].size(),ls[1].size(),ls[2].size(),ls[3].size(),ls[5].size(),ls[6].size(),ls[7].size()); for(auto&l:ls) best(l,500);
  vector<Part> R; const size_t cap=300000; auto add=[&](const Part&p){ if((U.size()-p.c)%2==0){R.push_back(p); if(R.size()>cap) best(R,cap/3);} };
  function<void(int,const Part&)> comb=[&](int left,const Part&cur){ if(!left){add(cur);return;} int low=left&-left; for(int m=1;m<8;m++) if((m&left)==m&&(m&low)) for(auto&p:ls[m]){Part r;if(join(cur,p,r)) comb(left^m,r);} }; comb(all,zero); best(R,want*4); size_t good=0,tried=0;
  for(auto&p:R){ if(good>=want) break; tried++; vector<int>L,M; for(int x:comv) if(!p.lab[x]) L.push_back(x); for(int m=1;m<=k;m++) if(!p.mag[m]&&!coreMag[m]) M.push_back(m); if(L.size()!=M.size()||L.size()%2) continue; map<int,int> im; for(size_t z=0;z<M.size();z++) im[M[z]]=L.size()+z; vector<vector<ll>> Q(L.size()+M.size());
    for(size_t x=0;x<L.size();x++) for(size_t y=x+1;y<L.size();y++) if(!((L[x]^L[y])&1)){auto f=im.find((L[x]+L[y])/2),g=im.find((L[y]-L[x])/2);if(f==im.end()||g==im.end())continue;for(auto&r:Q)r.push_back(0);Q[x].back()=Q[y].back()=1;Q[f->second].back()++;Q[g->second].back()++;} for(auto&r:Q)r.push_back(1);
    if(!(solvable(Q,2,8)&&solvable(Q,3,3)&&solvable(Q,5,2))) continue; good++; printf("%d",p.c); bool first=true; for(auto&g:p.seg) if(g[0]!=-2){ if(!first) printf(" -1"); first=false; for(int x:g) printf(" %d",x);} for(auto&g:p.seg) if(g[0]==-2){ for(int x:g) printf(" %d",x); printf(" %d",g[1]);} puts(""); }
  fprintf(stderr," | combined %zu, lattice test %zu of %zu\n",R.size(),good,tried); }

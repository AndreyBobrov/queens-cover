// Quarter-turn knots joined from two halves (halved coordinates, n=4k+1). Successor of detali.cpp, which found boards 317 and 337.
// A pair joins two labels of the same parity, so even and odd labels interact only through the magnitudes they use. For each parity we list
// half-knots: paths from the labels of V\U to the labels of U\V (up to 3 of this parity) plus at most one cycle, leaving few open magnitudes.
// An even and an odd half with the same open magnitudes close each other. The core queens (magnitudes used once) are closed by a half of the larger
// class or by a separate cycle. Why both halves are needed: an odd half that closes on its own satisfies A^2+B^2 = 2 mod 16 for its ends A, B.
// args: how_many seconds seed [most pairs in a half [threads [most open magnitudes]]].  stdin: k |U| U.. |V| V.. |A| A.. (core: columns first, then rows)  u v weight ...
// output: c path -1 path -2 cycle ..   (a cycle ends with its first label), most plausible first
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <map>
#include <set>
#include <bitset>
#include <array>
#include <random>
#include <chrono>
#include <functional>
#include <unordered_map>
#include <thread>
#include <mutex>
#include <atomic>
#include "reshetka.h"
typedef bitset<1024> Bs; struct Half{ short l[20]; char np,m[3],z,par,core; float lp; uint64_t x; int pairs()const{int t=z;for(int i=0;i<np;i++)t+=m[i];return t;} int cyc()const{int t=0;for(int i=0;i<np;i++)t+=m[i]+1;return t;} }; // l: labels of every path with both ends, then cycle labels
static int k; static vector<vector<float>> lw; static vector<char> com; static vector<int> cls[2],colOnly,rowOnly; static vector<vector<int>> after; static vector<char> isCore; static vector<uint64_t> key; static vector<int> st[2],en[2]; static int lim_[2]; static mt19937_64 rg;
static vector<vector<int>> segs(const Half&h){ vector<vector<int>> r; int o=0; for(int i=0;i<h.np;i++){r.push_back(vector<int>(h.l+o,h.l+o+h.m[i]+1));o+=h.m[i]+1;} if(h.z){int f=o; vector<int> q{-2}; q.insert(q.end(),h.l+f,h.l+f+h.z); q.push_back(q[1]); r.push_back(q);} return r; }
static void pairsOf(const vector<vector<int>>&s,vector<pair<int,int>>&P){ for(auto&g:s) for(size_t i=g[0]==-2?1:0;i+1<g.size();i++) P.push_back({(g[i]+g[i+1])/2,abs(g[i]-g[i+1])/2}); }
static bool orient(const vector<vector<int>>&s){ if(colOnly.empty()) return true; vector<pair<int,int>> P; pairsOf(s,P); map<int,vector<int>> ad; for(size_t i=0;i<P.size();i++){ad[P[i].first].push_back(i);ad[P[i].second].push_back(i);}
  for(int m0:colOnly){ int m=m0,i=-1; for(;;){int j=-1;for(int e:ad[m])if(e!=i)j=e;if(j<0)break;i=j;m=P[j].first==m?P[j].second:P[j].first;} if(find(rowOnly.begin(),rowOnly.end(),m)==rowOnly.end()) return false; } return true; }
static bool halves(int par,bool core,const vector<int>&ms,const vector<int>&ends,int z,double sec,int maxopen,vector<Half>&out,size_t cap,mt19937_64&rg){ // true: the list is complete
  vector<char> cnt(2*k+2,0),used(2*k+2,0); int open=0,big=0; const int lim=lim_[!par]; for(int x=1;x<=k;x++) if(isCore[x]){ if(core){cnt[x]=1;open++;big+=x>lim;} else cnt[x]=2; }
  auto t0=chrono::steady_clock::now(); long nodes=0; bool stop=false; Half h; h.np=ms.size();int total=z;for(size_t i=0;i<ms.size();i++){h.m[i]=ms[i];total+=ms[i];} const int cyAt=h.cyc();h.z=z;h.par=par;h.core=core; int pos=0; size_t from=out.size();
  auto emit=[&](float lp){ h.lp=lp; h.x=0; for(int q=1;q<=k;q++) if(cnt[q]==1) h.x^=key[q]; out.push_back(h); if(out.size()-from>2*cap){ nth_element(out.begin()+from,out.begin()+from+cap,out.end(),[](const Half&a,const Half&b){return a.lp>b.lp;}); out.resize(from+cap); } };
  function<void(int,int,int,int,float)> go=[&](int seg,int cur,int in,int left,float lp){ if(stop) return; if(!(++nodes&4095)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec){stop=true;return;}
    if(in==0){ if(left==0){emit(lp);return;} if(seg+1<h.np){h.l[pos++]=st[par][seg+1];go(seg+1,st[par][seg+1],ms[seg+1],left,lp);pos--;return;} vector<int> S(cls[par]); shuffle(S.begin(),S.end(),rg); for(int x:S) if(!used[x]){used[x]=1;h.l[pos++]=x;go(h.np,x,z,left,lp);pos--;used[x]=0;if(stop)return;} return; }
    bool cy=seg==h.np; int first=cy?h.l[cyAt]:0; auto step=[&](int y,bool last){ float w=lw[y][cur]; if(w<-1e5) return; if(cy&&!last&&y<first) return; int a=(cur+y)/2,b=abs(cur-y)/2; if(a>k||!b||cnt[a]>1||cnt[b]>1) return; int da=cnt[a]?-1:1,db=cnt[b]?-1:1; int no=open+da+db,nb=big+(a>lim?da:0)+(b>lim?db:0); if(nb>2*(left-1)||no>2*(left-1)+maxopen) return;
        cnt[a]++;cnt[b]++;int so=open,sb=big;open=no;big=nb; bool put=!last||!cy; if(!last)used[y]=1; if(put)h.l[pos++]=y; go(seg,y,in-1,left-1,lp+w); if(put)pos--; if(!last)used[y]=0; open=so;big=sb;cnt[a]--;cnt[b]--; };
    if(in==1){step(cy?first:en[par][ends[seg]],true);return;}
    if(open+2>2*(left-1)+maxopen||big>2*(left-1)){ for(int q=1;q<=k;q++) if(cnt[q]==1){int y3[3]={2*q-cur,cur-2*q,cur+2*q}; for(int y:y3) if(y>0&&y<=2*k&&com[y]&&!used[y]&&y!=cur){ int o=abs(y-cur)/2==q?(y+cur)/2:abs(y-cur)/2; if(o<q&&o>0&&cnt[o]==1) continue; step(y,false);if(stop)return;}} } // a pair must close something; one closing two is taken once
    else { vector<int>&C=after[cur]; int n=C.size(),o=n?rg()%n:0; for(int i=0;i<n;i++){int y=C[(i+o)%n]; if(!used[y]){step(y,false);if(stop)return;}} } };
  if(h.np){h.l[pos++]=st[par][0];go(0,st[par][0],ms[0],total,0);} else if(z) go(-1,0,0,z,0); else emit(0); return !stop; }
int main(int ac,char**v){ size_t want=atol(v[1]); double sec=atof(v[2]); rg.seed(atoi(v[3])); int cm=ac>4?atoi(v[4]):7,nt=ac>5?atoi(v[5]):1,mo=ac>6?atoi(v[6]):4; int a,b,na; if(scanf("%d %d",&k,&a)!=2) return 2; vector<int>U(a);for(int&x:U)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&b)!=1)return 2;vector<int>V(b);for(int&x:V)if(scanf("%d",&x)!=1)return 2; if(scanf("%d",&na)!=1)return 2; vector<int> A(na); map<int,int> mult; for(int&x:A){if(scanf("%d",&x)!=1)return 2;mult[x]++;}
  if(2*k>=1024) return 1; lw.assign(2*k+2,vector<float>(2*k+2,-1e6f)); {int x,y;double w; while(scanf("%d %d %lf",&x,&y,&w)==3) lw[x][y]=log(w);} multiset<int> D(U.begin(),U.end()),B(V.begin(),V.end()); com.assign(2*k+2,0); vector<int> all; for(int x:U){auto q=B.find(x);if(q!=B.end()){B.erase(q);D.erase(D.find(x));com[x]=1;}}
  for(int x:B){st[x&1].push_back(x);com[x]=0;} for(int x:D){en[x&1].push_back(x);com[x]=0;} for(int z:{0,1}) if(st[z].size()!=en[z].size()||st[z].size()>3) return 1; for(int x=1;x<=2*k;x++) if(com[x]) cls[x&1].push_back(x);
  isCore.assign(k+1,0); for(auto&q:mult){ if(q.second>2) return 1; isCore[q.first]=1; } bool dbl=false; for(auto&q:mult) dbl|=q.second==2; if(dbl) return 1; for(int i=0;i<na;i++) (i<na/2?colOnly:rowOnly).push_back(A[i]);
  key.resize(k+1); for(auto&x:key)x=rg(); after.assign(2*k+2,{}); for(int x=1;x<=2*k;x++) for(int y:cls[x&1]) if(y!=x&&lw[y][x]>-1e5) after[x].push_back(y); for(int p:{0,1}){vector<int> c(cls[p]);c.insert(c.end(),st[p].begin(),st[p].end());c.insert(c.end(),en[p].begin(),en[p].end());sort(c.rbegin(),c.rend());lim_[p]=c.size()>1?(c[0]+c[1])/2:0;}
  const int big=cls[1].size()>cls[0].size(),sm=!big; vector<Half> S[2],L[2],C; // S[0]: smaller class; L[c]: larger class without / with the core; C: the core closed by one cycle
  // every shape (path lengths, matching of the ends, cycle length) is a job; unfinished jobs are repeated from other random starts until the time is over
  struct Job{ int par; bool core; vector<int> ms,ends; int z; bool lone; }; vector<Job> W; auto shapes=[&](int par,bool core){ const int P=st[par].size(); vector<int> ms; function<void(int)> f=[&](int sum){ if((int)ms.size()==P){ vector<int> e(P); for(int i=0;i<P;i++)e[i]=i; do for(int z=0;sum+z<=(P?cm:min(cm,6));z++) if(z==0||z>=3) W.push_back({par,core,ms,e,z,false}); while(next_permutation(e.begin(),e.end())); return; } for(int m=1;m<=4&&sum+m+(P-1-(int)ms.size())<=cm;m++){ms.push_back(m);f(sum+m);ms.pop_back();} }; f(0); };
  shapes(sm,false); shapes(big,false); if(na){ shapes(big,true); for(int p:{0,1}) for(int z=3;z<=8;z++) W.push_back({p,true,{},{},z,true}); }
  { vector<char> full(W.size(),0); vector<size_t> got(W.size(),0); mutex mx; atomic<size_t> nx{0}; atomic<int> nf{0}; auto T0=chrono::steady_clock::now(); const uint64_t sd=atoi(v[3]); shuffle(W.begin(),W.end(),rg); const double slice=max(.05,min(.5,sec*nt/W.size()/2));
    auto work=[&](){ for(;nf<(int)W.size();){ size_t t=nx++; int i=t%W.size(); if(chrono::duration<double>(chrono::steady_clock::now()-T0).count()>sec) return; if(full[i]) continue; auto&w=W[i]; mt19937_64 g(sd*100003+t); vector<Half> f; bool ok=halves(w.par,w.core,w.ms,w.ends,w.z,slice*(1+t/W.size()),w.lone?0:mo,f,w.lone?2000:40000,g); lock_guard<mutex> l(mx); if(full[i]) continue; if(ok){ full[i]=1; nf++; }
        auto&dst=w.lone?C:w.par==sm?S[0]:L[w.core]; if(dst.size()>6000000) continue; if(w.lone){ for(auto&h:f) if(h.x==0&&orient(segs(h))) dst.push_back(h); } else dst.insert(dst.end(),f.begin(),f.end()); } };
    vector<thread> th; for(int i=0;i<nt;i++) th.emplace_back(work); for(auto&t:th) t.join(); fprintf(stderr,"shapes %zu, complete %d; ",W.size(),(int)nf); }
  fprintf(stderr,"halves: small %zu, large %zu, large with core %zu, core %zu",S[0].size(),L[0].size(),L[1].size(),C.size());
  unordered_multimap<uint64_t,int> ix; ix.reserve(S[0].size()*2); for(size_t i=0;i<S[0].size();i++) ix.insert({S[0][i].x,(int)i});
  struct Kn{ float lp; vector<Half> h; }; vector<Kn> R; size_t joins=0; const size_t cap=30000; auto cmp=[](const Kn&a,const Kn&b){return a.lp>b.lp;};
  auto lab=[&](const Half&h){Bs s;int o=0; for(int p=0;p<h.np;p++){for(int i=1;i<h.m[p];i++)s[h.l[o+i]]=1;o+=h.m[p]+1;} for(int i=0;i<h.z;i++)s[h.l[o+i]]=1; return s;}; auto two=[&](const Half&h,Bs&once){ // magnitudes used twice; once: open ones
    vector<pair<int,int>> P; pairsOf(segs(h),P); Bs o,t; auto add=[&](int m){if(o[m])t[m]=1;o[m]=!o[m];}; if(h.core)for(int m=1;m<=k;m++)if(isCore[m])add(m); for(auto&p:P){add(p.first);add(p.second);} once=o; return t; };
  double tj=0; auto t0=chrono::steady_clock::now(); size_t steps=0; for(int c:{0,1}){ if(c==0&&na&&C.empty()) continue; if(c==1&&!na) continue; for(auto&x:L[c]){ if((++steps&1023)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sec*.6) break; auto[f,g]=ix.equal_range(x.x); if(f==g) continue; Bs o1,o2,t1=two(x,o1),l1=lab(x); int tries=0; for(auto i=f;i!=g&&tries<400;++i){ auto&y=S[0][i->second]; tries++; if((U.size()-x.pairs()-y.pairs())%2&&!(c==0&&na)) continue; Bs t2=two(y,o2); if(o1!=o2||(t1&t2).any()||(t1&o2).any()||(t2&o1).any()) continue;
        Bs mg=t1|t2|o1,lb=l1|lab(y); if(c==1||!na){ if(c==1&&!orient([&]{auto s=segs(x);auto s2=segs(y);s.insert(s.end(),s2.begin(),s2.end());return s;}())) continue; joins++; R.push_back({x.lp+y.lp,{x,y}}); }
        else { int nc=0; for(auto&w:C){ if((U.size()-x.pairs()-y.pairs()-w.z)%2) continue; if((lb&lab(w)).any()) continue; Bs o3,t3=two(w,o3); if((mg&t3).any()) continue; joins++; R.push_back({x.lp+y.lp+w.lp,{x,y,w}}); if(++nc>=8) break; } }
        if(R.size()>2*cap){nth_element(R.begin(),R.begin()+cap,R.end(),cmp);R.resize(cap);} } } }
  sort(R.begin(),R.end(),cmp); size_t good=0,tried=0; hash<Bs> hb; set<pair<size_t,size_t>> seen;
  for(auto&q:R){ if(good>=want) break; Bs lb,mg; vector<vector<int>> s; int c=0; for(auto&h:q.h){lb|=lab(h);Bs o,t=two(h,o);mg|=t|o;c+=h.pairs();for(auto&g:segs(h))s.push_back(g);} if(!seen.insert({hb(lb),hb(mg)}).second) continue; tried++; if(tried>want*6) break;
    vector<int> Lb,M; for(int x=1;x<=2*k;x++) if(com[x]&&!lb[x]) Lb.push_back(x); for(int m=1;m<=k;m++) if(!mg[m]) M.push_back(m); if(Lb.size()!=M.size()||Lb.size()%2) continue; map<int,int> im; for(size_t z=0;z<M.size();z++) im[M[z]]=Lb.size()+z; vector<vector<ll>> Q(Lb.size()+M.size());
    for(size_t x=0;x<Lb.size();x++) for(size_t y=x+1;y<Lb.size();y++) if(!((Lb[x]^Lb[y])&1)){auto f=im.find((Lb[x]+Lb[y])/2),g=im.find((Lb[y]-Lb[x])/2);if(f==im.end()||g==im.end())continue;for(auto&r:Q)r.push_back(0);Q[x].back()=Q[y].back()=1;Q[f->second].back()++;Q[g->second].back()++;} for(auto&r:Q)r.push_back(1);
    if(!(solvable(Q,2,8)&&solvable(Q,3,3)&&solvable(Q,5,2))) continue; good++; printf("%d",c); bool first=true; for(auto&g:s) if(g[0]!=-2){ if(!first) printf(" -1"); first=false; for(int x:g) printf(" %d",x);} for(auto&g:s) if(g[0]==-2) for(int x:g) printf(" %d",x); puts(""); }
  fprintf(stderr," | joined %zu, distinct %zu, lattice test %zu\n",joins,tried,good); }

// Exact search with backtracking for the main class of a leftover, see perebor_ostatka.cpp. Used there and in dostroyka.cpp.
#pragma once
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <random>
#include <vector>
struct Dfs{ struct O{uint8_t r,c;uint16_t a,b;float w;}; int n,M; vector<O> op; vector<uint16_t> L; vector<int> st; // списки вариантов по строкам, столбцам, величинам подряд
  vector<uint8_t> al; vector<int16_t> cnt; vector<int8_t> av,hard; vector<uint8_t> open; vector<uint16_t> trail; vector<int> pick; long nodes,limit; vector<float> pr; int items; vector<int> mg;
  // пункты: 0..n-1 строки, n..2n-1 столбцы, 2n.. величины (сжатые номера)
  template<class Rest_> void init(const Rest_&l,double minp){ n=l.Uh.size(); vector<int> id(l.N+1,-1); mg.clear(); op.clear(); av.clear();hard.clear(); vector<vector<uint16_t>> by(2*n); auto mag=[&](int m){ if(id[m]<0){id[m]=mg.size();mg.push_back(m);av.push_back(l.rest[m]);hard.push_back(l.h[m]);by.emplace_back();} return id[m]; };
    for(int m=1;m<=l.k;m++)if(l.h[m]&&l.rest[m]>0)mag(m); for(int r=0;r<n;r++)for(int c=0;c<n;c++){ int u=l.Uh[r],v=l.Vh[c]; float p=l.p[u][v]; if(!l.may[u][v]||p<minp)continue; int a=(u+v)/2,b=abs(u-v)/2; if(a==b||l.rest[a]<1||l.rest[b]<1)continue; int x=mag(a),y=mag(b); uint16_t e=op.size(); op.push_back({(uint8_t)r,(uint8_t)c,(uint16_t)(2*n+x),(uint16_t)(2*n+y),logf(p)}); by[r].push_back(e);by[n+c].push_back(e);by[2*n+x].push_back(e);by[2*n+y].push_back(e); }
    items=by.size(); st.assign(items+1,0); L.clear(); for(int i=0;i<items;i++){st[i]=L.size();L.insert(L.end(),by[i].begin(),by[i].end());} st[items]=L.size(); al.assign(op.size(),1); cnt.assign(items,0); for(int i=0;i<items;i++)cnt[i]=st[i+1]-st[i]; pick.assign(n,-1); pr.resize(op.size()); base_av=av; base_cnt=cnt; }
  vector<int8_t> base_av; vector<int16_t> base_cnt;
  inline bool kill(int e){ al[e]=0; trail.push_back(e); const O&o=op[e]; bool ok=true; if(--cnt[o.r]==0&&pick[o.r]<0)ok=false; if(--cnt[n+o.c]==0&&open[o.c])ok=false; const int x=o.a-2*n,y=o.b-2*n; if(--cnt[o.a]<av[x]&&hard[x])ok=false; if(--cnt[o.b]<av[y]&&hard[y])ok=false; return ok; }
  void undo(size_t t){ while(trail.size()>t){ int e=trail.back();trail.pop_back(); al[e]=1; const O&o=op[e]; cnt[o.r]++;cnt[n+o.c]++;cnt[o.a]++;cnt[o.b]++; } }
  bool put(int e){ const O&o=op[e]; pick[o.r]=o.c; open[o.c]=0; bool ok=true; const int x=o.a-2*n,y=o.b-2*n; av[x]--;av[y]--; al[e]=0; trail.push_back(e); cnt[o.r]--;cnt[n+o.c]--;cnt[o.a]--;cnt[o.b]--; if((hard[x]&&cnt[o.a]<av[x])||(hard[y]&&cnt[o.b]<av[y]))ok=false;
    auto all=[&](int i){ for(int q=st[i];q<st[i+1];q++){int f=L[q]; if(al[f])ok&=kill(f);} }; all(o.r);all(n+o.c); if(!av[x])all(o.a); if(!av[y])all(o.b); return ok; }
  void take(int e){ const O&o=op[e]; pick[o.r]=-1; open[o.c]=1; av[o.a-2*n]++;av[o.b-2*n]++; }
  bool rec(int left){ if(!left){ for(size_t x=0;x<av.size();x++)if(hard[x]&&av[x])return false; return true; } if(++nodes>limit)return false; int bs=1<<30,bi=-1; for(int r=0;r<n;r++)if(pick[r]<0&&cnt[r]<bs){bs=cnt[r];bi=r;} for(int c=0;c<n;c++)if(open[c]&&cnt[n+c]<bs){bs=cnt[n+c];bi=n+c;} for(size_t x=0;x<av.size();x++)if(hard[x]&&av[x]>0){ int d=cnt[2*n+x]-av[x]+1; if(d<bs){bs=d;bi=2*n+x;} } if(bs<=0)return false;
    const size_t t0=trail.size(); bool res=false; for(;;){ int e=-1; float b=-1e30f; for(int q=st[bi];q<st[bi+1];q++){int f=L[q]; if(al[f]&&pr[f]>b){b=pr[f];e=f;}} if(e<0)break; const size_t t=trail.size(); if(put(e)&&rec(left-1)){res=true;break;} undo(t); take(e); if(nodes>limit)break; if(!kill(e))break; } if(!res)undo(t0); return res; }
  bool run(double beta,long lim){ av=base_av;cnt=base_cnt; fill(al.begin(),al.end(),1); fill(pick.begin(),pick.end(),-1); open.assign(n,1); trail.clear(); nodes=0;limit=lim; uniform_real_distribution<float> un(1e-9f,1.f); for(size_t e=0;e<op.size();e++)pr[e]=beta*op[e].w-logf(-logf(un(rg))); return rec(n); }
};

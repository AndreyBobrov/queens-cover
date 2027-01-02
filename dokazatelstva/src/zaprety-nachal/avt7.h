// Рецензент 7. Автомат крайней строки 0 при первых трёх свободных строках ровно 0, a, b. Написан с нуля по определению.
// Состояние перед столбцом x: Q (бит i: q(x-1-i)), F (бит i: r(x+i) вынуждена), i < b.
// Потери: l (строка 0), s (столбцы 0 и W на строках 1..b). Годно, если l <= lm, l+s <= sm.
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64; typedef unsigned u32;
struct Duga{int to; unsigned char cl,cs,q,r,e;};
struct Avt{
  int a,b,lm,sm; int K; int kod[4][6]; int kl[32],ks[32];
  int porcha=0; // 1: боковая потеря дважды; 2: без net_kuska; 3: лишняя единица в размерах классов (смотрит вызывающий)
  int n=0,nst=0;              // живых узлов всего, из них начальных (x = 0..b), они идут первыми по возрастанию x
  vector<int> xs;             // x начального узла
  vector<u32> key;            // состояние
  vector<vector<Duga>> g;     // дуги
  vector<vector<Duga>> kon;   // дуги в конец (to = -1)
  vector<u32> fw,bw;          // маски пар (l,s): израсходовано до узла; нужно после
  vector<int> nach;           // узлы x = 0
  map<pair<int,u64>,int> idst; unordered_map<u32,int> idx; // для проверки перебором
  // бесплатные компоненты
  vector<int> comp; vector<vector<int>> scc; vector<int> cyc; vector<int> nxt; // cyc[c] = длина цикла или 0
  vector<int> order; // компоненты в топологическом порядке бесплатных дуг
  size_t dost=0;
  bool zan(int y)const{return y>=1&&y<b&&y!=a;}
  void pary(){K=0;memset(kod,-1,sizeof kod);for(int l=0;l<=lm;l++)for(int s=0;l+s<=sm;s++){kl[K]=l;ks[K]=s;kod[l][s]=K++;}}
  u32 sdv(u32 m,int cl,int cs)const{ if(!cl&&!cs)return m; u32 o=0; for(u32 t=m;t;t&=t-1){int c=__builtin_ctz(t);int l=kl[c]+cl,s=ks[c]+cs; if(l<=lm&&l+s<=sm)o|=1u<<kod[l][s];} return o;}
  // шаг по столбцу: выбор (q,r,e). Возвращает false, если нельзя.
  bool shag(u32 st,int q,int r,int e,u32&ns,int&cl)const{
    u32 Q=st&((1u<<b)-1),F=st>>b;
    if((F&1)&&!r)return false; if(e&&!(q|r))return false;
    u32 nF=F>>1; if(e){ if(!(Q>>(a-1)&1))nF|=1u<<(a-1); if(!(Q>>(b-1)&1))nF|=1u<<(b-1);}
    u32 nQ=((Q<<1)|q)&((1u<<b)-1); ns=nQ|(nF<<b); cl=q+r-e; return true;}
  bool konec(u32 st,int q,int r,int&cl,int&cs)const{ // столбец W: e = 1
    u32 ns; if(!shag(st,q,r,1,ns,cl))return false; u32 Q=st&((1u<<b)-1),nF=ns>>b; cs=0; // nF бит y-1: r(W+y)
    for(int y=1;y<=b;y++){int v=(Q>>(y-1)&1)+(nF>>(y-1)&1)-(zan(y)?0:1); if(v<0)return false; cs+=v;} return true;}
  void postroit(int a_,int b_,int lm_,int sm_){
    a=a_;b=b_;lm=lm_;sm=sm_;pary();
    struct W{u32 st;int fl;u32 m;};
    // начальные слои. fl: бит 0 = q(-a), бит 1 = q(-b), нужны до столбцов a и b
    vector<vector<u64>> sk(b+2); vector<vector<u32>> sm_m(b+2);
    vector<vector<vector<Duga>>> sg(b+1);
    { for(u32 Q=0;Q<(1u<<b);Q++){int s=0;for(int y=1;y<b;y++)if(zan(y))s+=Q>>(y-1)&1; if(porcha==1)s*=2; if(s>sm)continue;
        u64 f=(Q>>(a-1)&1)|((Q>>(b-1)&1)<<1); sk[0].push_back((u64)Q|(f<<(2*b))); sm_m[0].push_back(1u<<kod[0][s]);} }
    u64 sm1=(1ull<<(2*b))-1;
    for(int x=0;x<=b;x++){
      unordered_map<u64,int> id; id.reserve(sk[x].size()*2); sg[x].resize(sk[x].size());
      for(size_t i=0;i<sk[x].size();i++){u32 st=sk[x][i]&sm1;int fl=sk[x][i]>>(2*b);
        for(int q=0;q<2;q++)for(int r=0;r<2;r++)for(int e=(x==0);e<2;e++){u32 ns;int cl;if(!shag(st,q,r,e,ns,cl))continue;int cs=0;
          if(x>=1){ if(zan(x))cs=r; else {int qy=(x==a)?(fl&1):(fl>>1&1); cs=qy+r-1; if(cs<0)continue;} 
          }
          int nf=fl; if(x>=a)nf&=~1; if(x>=b)nf=0;
          u32 nm=sdv(sm_m[x][i],cl,cs); if(!nm)continue; u64 k2=(u64)ns|((u64)nf<<(2*b));
          auto it=id.find(k2);int j; if(it==id.end()){j=sk[x+1].size();id[k2]=j;sk[x+1].push_back(k2);sm_m[x+1].push_back(0);}else j=it->second;
          sm_m[x+1][j]|=nm; sg[x][i].push_back({j,(unsigned char)cl,(unsigned char)cs,(unsigned char)q,(unsigned char)r,(unsigned char)e});}}
    }
    // установившаяся часть
    vector<int> ix((size_t)1<<(2*b),-1); vector<u32> sk2; vector<u32> f2; 
    vector<int> q_; vector<char> inq;
    auto add=[&](u32 st,u32 m){int i=ix[st]; if(i<0){i=ix[st]=sk2.size();sk2.push_back(st);f2.push_back(0);inq.push_back(0);} if(m&~f2[i]){f2[i]|=m;if(!inq[i]){inq[i]=1;q_.push_back(i);}} return i;};
    vector<int> vh(sk[b+1].size()); for(size_t i=0;i<sk[b+1].size();i++)vh[i]=add((u32)(sk[b+1][i]&sm1),sm_m[b+1][i]);
    while(!q_.empty()){ vector<int> cur;cur.swap(q_); for(int i:cur){inq[i]=0; u32 st=sk2[i],m=f2[i];
        for(int q=0;q<2;q++)for(int r=0;r<2;r++)for(int e=0;e<2;e++){u32 ns;int cl;if(!shag(st,q,r,e,ns,cl))continue;u32 nm=sdv(m,cl,0);if(nm)add(ns,nm);}}}
    dost=sk2.size();
    // назад
    size_t M=sk2.size(); vector<u32> b2(M,0); vector<u32> pst(M+1,0);
    auto dugi=[&](u32 st,auto f){for(int q=0;q<2;q++)for(int r=0;r<2;r++)for(int e=0;e<2;e++){u32 ns;int cl;if(!shag(st,q,r,e,ns,cl)||cl>lm)continue;int j=ix[ns];if(j>=0)f(j,cl,q,r,e);}};
    for(size_t i=0;i<M;i++)dugi(sk2[i],[&](int j,int,int,int,int){pst[j+1]++;});
    for(size_t i=0;i<M;i++)pst[i+1]+=pst[i]; vector<u32> pr(pst[M]); {vector<u32> p(pst.begin(),pst.end()-1); for(size_t i=0;i<M;i++)dugi(sk2[i],[&](int j,int cl,int,int,int){pr[p[j]++]=(u32)i*4+cl;});}
    vector<int> wl; vector<char> iw(M,0);
    auto fit=[&](u32 f,u32 bb){ for(u32 t=f;t;t&=t-1){int c=__builtin_ctz(t); if(sdv(bb,kl[c],ks[c]))return true;} return false;};
    for(size_t i=0;i<M;i++){u32 m=0;for(int q=0;q<2;q++)for(int r=0;r<2;r++){int cl,cs;if(konec(sk2[i],q,r,cl,cs)&&cl<=lm&&cl+cs<=sm)m|=1u<<kod[cl][cs];} if(m){b2[i]=m;wl.push_back(i);iw[i]=1;}}
    while(!wl.empty()){vector<int> cur;cur.swap(wl);for(int j:cur){iw[j]=0;u32 m=b2[j];for(u32 t=pst[j];t<pst[j+1];t++){int i=pr[t]>>2,cl=pr[t]&3;u32 nm=sdv(m,cl,0);if(nm&~b2[i]){b2[i]|=nm;if(!iw[i]){iw[i]=1;wl.push_back(i);}}}}}
    vector<int> nid(M,-1);
    // живые начальные
    vector<vector<u32>> sb(b+2); sb[b+1].resize(vh.size()); for(size_t i=0;i<vh.size();i++)sb[b+1][i]=b2[vh[i]];
    for(int x=b;x>=0;x--){sb[x].assign(sk[x].size(),0);for(size_t i=0;i<sk[x].size();i++)for(auto&d:sg[x][i])sb[x][i]|=sdv(sb[x+1][d.to],d.cl,d.cs);}
    vector<vector<int>> sid(b+1); n=0;
    for(int x=0;x<=b;x++){sid[x].assign(sk[x].size(),-1);for(size_t i=0;i<sk[x].size();i++)if(fit(sm_m[x][i],sb[x][i])){sid[x][i]=n++;xs.push_back(x);key.push_back(sk[x][i]&sm1);fw.push_back(sm_m[x][i]);bw.push_back(sb[x][i]);idst[{x,sk[x][i]}]=n-1;if(x==0)nach.push_back(n-1);}}
    nst=n;
    for(size_t i=0;i<M;i++)if(fit(f2[i],b2[i])){nid[i]=n++;key.push_back(sk2[i]);fw.push_back(f2[i]);bw.push_back(b2[i]);idx[sk2[i]]=n-1;}
    g.resize(n);kon.resize(n);
    for(int x=0;x<=b;x++)for(size_t i=0;i<sk[x].size();i++)if(sid[x][i]>=0)for(auto d:sg[x][i]){int t=x<b?sid[x+1][d.to]:nid[vh[d.to]]; if(t>=0){d.to=t;g[sid[x][i]].push_back(d);}}
    for(size_t i=0;i<M;i++)if(nid[i]>=0){int u=nid[i];
      dugi(sk2[i],[&](int j,int cl,int q,int r,int e){if(nid[j]>=0)g[u].push_back({nid[j],(unsigned char)cl,0,(unsigned char)q,(unsigned char)r,(unsigned char)e});});
      for(int q=0;q<2;q++)for(int r=0;r<2;r++){int cl,cs;if(konec(sk2[i],q,r,cl,cs)&&cl<=lm&&cl+cs<=sm)kon[u].push_back({-1,(unsigned char)cl,(unsigned char)cs,(unsigned char)q,(unsigned char)r,1});}}
    komponenty();
  }
  void komponenty(){ // Тарьян по бесплатным дугам установившейся части
    comp.assign(n,-1);nxt.assign(n,-1);vector<int> num(n,0),low(n,0),st;vector<pair<int,size_t>> dfs;int t=0;
    for(int s=nst;s<n;s++)if(!num[s]){dfs.push_back({s,0});num[s]=low[s]=++t;st.push_back(s);
      while(!dfs.empty()){int u=dfs.back().first;size_t&i=dfs.back().second;
        if(i<g[u].size()){auto&d=g[u][i++];if(d.cl)continue;int v=d.to;if(!num[v]){num[v]=low[v]=++t;st.push_back(v);dfs.push_back({v,0});}else if(comp[v]<0)low[u]=min(low[u],num[v]);}
        else{ if(low[u]==num[u]){vector<int> c;int v;do{v=st.back();st.pop_back();comp[v]=scc.size();c.push_back(v);}while(v!=u);scc.push_back(c);}
          dfs.pop_back();if(!dfs.empty()){int p=dfs.back().first;low[p]=min(low[p],low[u]);}}}}
    cyc.assign(scc.size(),0);
    for(size_t c=0;c<scc.size();c++){int in=0;for(int u:scc[c]){int k=0;for(size_t i=0;i<g[u].size();i++)if(!g[u][i].cl&&comp[g[u][i].to]==(int)c){k++;nxt[u]=i;}in+=k;if(k>1){printf("!! компонента не простой цикл\n");exit(3);}}
      if(in){ if(in!=(int)scc[c].size()){printf("!! компонента странная\n");exit(3);}
        vector<int> v;int u=scc[c][0];do{v.push_back(u);u=g[u][nxt[u]].to;}while(u!=scc[c][0]);scc[c]=v;cyc[c]=v.size();}}
    order.resize(scc.size());for(size_t i=0;i<order.size();i++)order[i]=scc.size()-1-i;}
  string risunok(int c)const{string s;for(int u:scc[c]){auto&d=g[u][nxt[u]];s+=d.q?'D':d.r?'P':'.';}return s;}
};

// К krajnyaya-stroka.md, раздел 4: цена узора на крайней строке (третья программа, написана по тексту).
// ./model5 L m [a b c ...]  : B (разности, суммы), NZ, наименьшая цена полного набора видов
// Модель полная: столбец, который может быть свободен, разрешено и занять (цена на 1 больше).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned u; typedef long long ll;
int Y,m,L; vector<int> T; u MQ; 
struct Anti{ // множества наибольших масок, по номерам
  vector<vector<u>> S; map<vector<u>,int> id; unordered_map<ll,int> mu, mo;
  int get(vector<u> v){ sort(v.begin(),v.end()); v.erase(unique(v.begin(),v.end()),v.end());
    vector<u> w; for(u a:v){bool d=false; for(u b:v) if(a!=b&&(a&b)==a){d=true;break;} if(!d) w.push_back(a);} 
    auto it=id.find(w); if(it!=id.end()) return it->second; int k=S.size(); S.push_back(w); id[w]=k; return k;}
  int uni(int a,int b){ if(a==b||b<0) return a; if(a<0) return b; if(a>b) swap(a,b); ll k=((ll)a<<32)|b; auto it=mu.find(k); if(it!=mu.end()) return it->second;
    vector<u> v=S[a]; v.insert(v.end(),S[b].begin(),S[b].end()); return mu[k]=get(v);}
  int orm(int a,u x){ if(!x) return a; ll k=((ll)a<<32)|x; auto it=mo.find(k); if(it!=mo.end()) return it->second;
    vector<u> v=S[a]; for(u&z:v) z|=x; return mo[k]=get(v);}
};
int main(int c,char**v){
  L=atoi(v[1]); m=atoi(v[2]); for(int i=3;i<c;i++) T.push_back(atoi(v[i])); Y=T.back(); MQ=(1u<<Y)-1;
  u NS=1u<<(2*Y), N=NS*m;
  auto allow=[&](u s,int q,int rn)->bool{ u Q=s&MQ,R=s>>Y; if(!(q|(R&1))) return false;
    for(int y:T){ int a=(Q>>(y-1))&1, b= y<Y ? (R>>y)&1 : rn; if(!(a|b)) return false;} return true;};
  auto nxt=[&](u s,int q,int rn)->u{ u Q=s&MQ,R=s>>Y; return (((Q<<1)|q)&MQ)|(((R>>1)|((u)rn<<(Y-1)))<<Y);};
  // z[s]: биты ходов цены 0 (номер хода q+2rn)
  vector<unsigned char> z(NS,0);
  for(u s=0;s<NS;s++) for(int t=0;t<4;t++){ int q=t&1,rn=t>>1,r=(s>>Y)&1; if(q+r==0||(q+r==1&&allow(s,q,rn))) z[s]|=1<<t; }
  // Тарьян
  vector<int> num(N,0),low(N),comp(N,-1); vector<unsigned char> it(N,0); vector<u> st,cs; int cnt=0,nc=0;
  auto go=[&](u n,int t)->u{ u s=n%NS, r=n/NS; return nxt(s,t&1,t>>1)+NS*((r+1)%m);};
  for(u root=0;root<N;root++) if(!num[root]){ cs.push_back(root); num[root]=low[root]=++cnt; st.push_back(root);
    while(!cs.empty()){ u n=cs.back(); if(it[n]<4){ int t=it[n]++; if(!(z[n%NS]>>t&1)) continue; u w=go(n,t);
        if(!num[w]){ num[w]=low[w]=++cnt; st.push_back(w); cs.push_back(w);} else if(comp[w]<0) low[n]=min(low[n],num[w]); }
      else { cs.pop_back(); if(low[n]==num[n]){ u w; do{ w=st.back(); st.pop_back(); comp[w]=nc; }while(w!=n); nc++; }
        if(!cs.empty()) low[cs.back()]=min(low[cs.back()],low[n]); } } }
  vector<int>().swap(num); vector<int>().swap(low);
  vector<int> beg(nc+1,0); for(u n=0;n<N;n++) beg[comp[n]+1]++; for(int i=0;i<nc;i++) beg[i+1]+=beg[i];
  vector<u> ord(N); { vector<int> p(beg.begin(),beg.end()-1); for(u n=0;n<N;n++) ord[p[comp[n]]++]=n; }
  // вид компонент
  vector<char> cyc(nc,0),hole(nc,0),solid(nc,0); vector<u> mask(nc,0); int ncyc=0;
  for(int k=0;k<nc;k++){ int step=0,sd=0,ss=0; for(int i=beg[k];i<beg[k+1];i++){ u n=ord[i],s=n%NS; int rs=n/NS;
      for(int t=0;t<4;t++) if(z[s]>>t&1){ if(comp[go(n,t)]!=k) continue; int q=t&1,r=(s>>Y)&1; step++; sd+=(q&&!r); ss+=(r&&!q);
        if(q) mask[k]|=1u<<rs; if(r) mask[k]|=1u<<(m+rs); if(q+r==0) hole[k]=1; } }
    if(step){ cyc[k]=1; ncyc++; if(sd==step) solid[k]=1; if(ss==step) solid[k]=2; } }
  map<u,int> mk; for(int k=0;k<nc;k++) if(cyc[k]&&!solid[k]) mk[mask[k]]++;
  const int INF=20000,NEG=-1;
  vector<vector<short>> bd(L+1,vector<short>(nc,0)),bs=bd,nz=bd; vector<vector<int>> an(L+1,vector<int>(nc,-1)); Anti A; int a0=A.get({0}); u full=(1u<<(2*m))-1;
  int Bd=0,Bs=0,NZ=NEG,cena=-1,NZs=0; 
  for(int l=0;l<=L;l++) for(int k=nc-1;k>=0;k--){ 
    int D=bd[l][k],S=bs[l][k],Z=nz[l][k]; int a=A.uni(an[l][k],a0);
    if(cyc[k]){ if(!solid[k]) a=A.orm(a,mask[k]); if(hole[k]) Z=INF; if(solid[k]==1) NZ=max(NZ,Z); }
    if(cena<0&&A.S[a].size()==1&&A.S[a][0]==full) cena=l;
    Bd=max(Bd,D); Bs=max(Bs,S);
    for(int i=beg[k];i<beg[k+1];i++){ u n=ord[i],s=n%NS; int rs=n/NS; for(int t=0;t<4;t++){ int q=t&1,r=(s>>Y)&1; bool al=allow(s,q,t>>1); u w=go(n,t); int kw=comp[w];
        for(int e=0;e<=(al?1:0);e++){ int p=q+r-e; if(p==0&&kw==k) continue; if(l+p>L) { int x=D+(q&&rs==0); (void)x; continue; }
          short x1=D+(q&&rs==0),x2=S+(r&&rs==0),x3=min(INF,Z+(e==0)); 
          auto up=[&](short&o,short x){ if(x>o) o=x; }; up(bd[l+p][kw],x1); up(bs[l+p][kw],x2); up(nz[l+p][kw],x3);
          int&o=an[l+p][kw]; o=A.uni(o,a); } } } }
  printf("0"); for(int y:T) printf(" %d",y); printf(" | L=%d m=%d | komponent %d | B razn %d summ %d | NZ %d | cena vseh vidov %s%d | antitsep %zu\n",L,m,ncyc,Bd,Bs,NZ,cena<0?">":"",cena<0?L:cena,A.S.size());
  if(getenv("VID")) for(auto&p:mk){ printf("  maska "); for(int i=0;i<2*m;i++){ if(i==m) printf("/"); putchar(p.first>>i&1?'1':'0'); } printf(" x%d\n",p.second);} }

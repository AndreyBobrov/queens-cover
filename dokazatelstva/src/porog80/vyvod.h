// Дешёвый вывод противоречия из «разность через клетку (0,p) занята, сумма через клетку (0,q) занята». Свободен ли столбец 0, заранее не известно.
// Цена вывода: сумма R_y по РАЗНЫМ использованным клеткам (X,y): столбец-исключение должен иметь потерю хотя бы в одной из них.
#include <vector>
#include <queue>
#include <cstring>
#include <algorithm>
#include <array>
using namespace std;
struct Vyvod{ int B; vector<int> dist,pa,pb,pc,metka; vector<char> gotov; int mk=0; const int INFV=1e9; vector<int> stek; vector<pair<int,int>> kletki; // последние использованные клетки
 int id(int typ,int zn,int x){ return ((typ*2+zn)*(2*B+1))+x+B; }
 int soedin(int f1,int f2,const int*t,const int*R,int n){ mk++; stek.clear(); if(f1>=0)stek.push_back(f1); if(f2>=0)stek.push_back(f2); vector<int> cl; while(!stek.empty()){ int f=stek.back(); stek.pop_back(); if(metka[f]==mk)continue; metka[f]=mk; if(pc[f]>=0){cl.push_back(pc[f]); if(pa[f]>=0)stek.push_back(pa[f]); if(pb[f]>=0)stek.push_back(pb[f]);} } sort(cl.begin(),cl.end()); cl.erase(unique(cl.begin(),cl.end()),cl.end()); int s=0; kletki.clear(); for(int c:cl){s+=R[c%64]; kletki.push_back({c/64-B,c%64});} return s; }
 int run(const int*t,int n,const int*R,int p,int q,int lim,int BB){ int b=run1(t,n,R,p,q,lim,BB,true); auto k1=kletki; if(b<=lim/4||b<150)return b; int c=run1(t,n,R,p,q,min(lim,b),BB,false); if(c<b)return c; kletki=k1; return b; }
 // общий вывод: из фактов (тип,знач,место) получить противоречие
 int runf(const int*t,int n,const int*R,const vector<array<int,3>>&fs,int lim,int BB){ fakt=&fs; int b=run1(t,n,R,0,0,lim,BB,true); auto k1=kletki; int c=run1(t,n,R,0,0,min(lim,b),BB,false); fakt=nullptr; if(c<b)return c; kletki=k1; return b; }
 const vector<array<int,3>>*fakt=nullptr;
 int run1(const int*t,int n,const int*R,int p,int q,int lim,int BB,bool mx){ B=BB; int M=6*(2*B+1); dist.assign(M,INFV); gotov.assign(M,0); pa.assign(M,-1); pb.assign(M,-1); pc.assign(M,-1); if((int)metka.size()<M)metka.assign(M,0),mk=0; priority_queue<pair<int,int>,vector<pair<int,int>>,greater<pair<int,int>>> pq; int best=lim; bool nash=false; int popyt=0;
  auto put=[&](int f,int c,int a,int b,int cl){ if(!gotov[f]&&c<dist[f]&&c<lim){dist[f]=c;pa[f]=a;pb[f]=b;pc[f]=cl;pq.push({c,f});} };
  if(fakt){ for(auto&a:*fakt)put(id(a[0],a[1],a[2]),0,-1,-1,-1); } else { put(id(0,1,-t[p]),0,-1,-1,-1); put(id(1,1,t[q]),0,-1,-1,-1); }
  while(!pq.empty()){ auto[c,f]=pq.top(); pq.pop(); if(gotov[f]||c>dist[f])continue; if(c>=best)break; gotov[f]=1; int typ=f/(2*(2*B+1)),zn=(f/(2*B+1))&1,x=f%(2*B+1)-B; int op=id(typ,1-zn,x); if(gotov[op]){ int u=soedin(f,op,t,R,n); if(u<best){best=u;nash=true; naid=kletki;} if(++popyt>=12)break; continue; }
   for(int i=0;i<n;i++){ int y=t[i],X= typ==0?x+y: typ==1?x-y: x; if(X-y<-B||X+y>B||X-y>B||X+y<-B||X<-B||X>B)continue; int cl=(X+B)*64+i; int F0=id(0,0,X-y),F1=id(0,1,X-y),G0=id(1,0,X+y),G1=id(1,1,X+y),S0=id(2,0,X),S1=id(2,1,X); int r=R[i];
     auto dva=[&](int a,int b,int to){ if(gotov[a]&&gotov[b]) put(to,(mx?max(dist[a],dist[b]):dist[a]+dist[b])+r,a,b,cl); };
     if(f==F1){put(S1,c+r,f,-1,cl);put(G0,c+r,f,-1,cl);} if(f==G1){put(S1,c+r,f,-1,cl);put(F0,c+r,f,-1,cl);} if(f==S0){put(F0,c+r,f,-1,cl);put(G0,c+r,f,-1,cl);} dva(F0,G0,S0); dva(S1,F0,G1); dva(S1,G0,F1); } }
  if(nash)kletki=naid; return best; } vector<pair<int,int>> naid; };

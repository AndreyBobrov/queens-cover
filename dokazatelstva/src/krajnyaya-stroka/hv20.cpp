// К krajnyaya-stroka.md, теорема 20 (вторая программа).
// Теорема 7г с дырами и линиями ниже (kraj-bez-progressij.md, раздел 6), быстрый обход: на каждом шаге правило, у которого меньше живых ветвей.
// ./hv20 k d h i m0 nado [сек]: верно ли, что разности заняты подряд не меньше чем до nado? В m(q) берётся только число k/q+const, поэтому ответ ДА остаётся верным при всех больших k.
// ./hv20 k d h i m0 0 [сек]: найти сам размах.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int k,d,h,i0,m0,M,LAM; double Q,mq[200]; long uz=0; double sek=50; bool stop_=false; chrono::steady_clock::time_point t0;
double m_(int q){ if(3.0*q*q+19>k){puts("модуль велик для этого k");exit(1);} return (q%2?(k-6.5)/q+9.0*q+2:(k-14.0)/q+6.5*q+7)+1.5*i0; }
bool hvat(const V&n){ for(int q=2;q<=M;q++)if(M%q==0){ double s=0; for(int u=0;u<q;u++){ double c=0; for(int r=u;r<M;r+=q)c+=min<double>(n[r],mq[M]+LAM); s+=min(c,mq[q]); } if(s+LAM<Q-1e-9)return false; } return true; }
struct Hh{size_t operator()(const V&v)const{uint64_t g=88172645463325252ULL;for(int x:v){g^=x;g*=0x9E3779B97F4A7C15ULL;g^=g>>29;}return g;}}; unordered_set<V,Hh> bylo;
bool isk(const V&n,int mn){ if(stop_)return false; if(!bylo.insert(n).second)return false; if((++uz&255)==0&&(chrono::duration<double>(chrono::steady_clock::now()-t0).count()>sek||bylo.size()>5000000)){stop_=true;return false;}
  vector<V> luch; int nl=99; for(int kp=0;kp<M&&nl>0;kp++){ int x=n[kp]; if(kp+M*x>=2*k-1)continue; for(int s=0;s<M&&nl>0;s++){ int t=(kp-s+M)%M,r=(s-t+M)%M,w1=(s+t-kp)/M,w2=(r-s+t)/M,P=LAM+1+(t%d?0:h); // правило 2: хотя бы одна граница
      pair<int,int> g[3]={{s,P+x-w1},{r,2*P+x-w1-w2},{t,LAM+2*(LAM+h)+1}}; int ng=t%d?3:2; bool est=false; for(int j=0;j<ng;j++)est|=n[g[j].first]<=g[j].second; if(est)continue; vector<V> w; for(int j=0;j<ng;j++)if(g[j].second>=mn){ V y=n; y[g[j].first]=g[j].second; if(hvat(y))w.push_back(y); } if((int)w.size()<nl){nl=w.size();luch=w;} } }
  if(nl==99)return true; sort(luch.begin(),luch.end(),[](const V&a,const V&b){return accumulate(a.begin(),a.end(),0L)>accumulate(b.begin(),b.end(),0L);}); for(auto&y:luch)if(isk(y,mn))return true; return false; }
int main(int c,char**v){ k=atoi(v[1]);d=atoi(v[2]);h=atoi(v[3]);i0=atoi(v[4]);m0=atoi(v[5]); int nado=atoi(v[6]); if(c>7)sek=atof(v[7]); M=2*d;LAM=8+2*i0; for(int q=2;q<=M;q++)if(M%q==0)mq[q]=m_(q); Q=k-4.5-1.5*i0-(1+h)*(18+4*i0+2*m0)-d; t0=chrono::steady_clock::now(); int verh=ceil(mq[M]+LAM),X=0,do_=nado?(nado+1+M-1)/M:100000; bool e=false;
  for(X=0;X<do_&&!stop_;X++){ for(int kp=0;kp<M&&!e;kp++){ bylo.clear(); V n(M,verh); n[kp]=X; if(hvat(n))e=isk(n,X);} if(e)break; }
  printf("k=%d d=%d h=%d i=%d m0=%d: ",k,d,h,i0,m0); if(stop_)printf("не успел (до хвоста %d)",X); else if(nado&&!e)printf("ДА, подряд не меньше чем до %d",nado); else printf("хвост %d, подряд до %d",X,M*X-1); printf("; узлов %ld, %.1f с\n",uz,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); return stop_?2:e?1:0; }

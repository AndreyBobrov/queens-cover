// К kraj-bez-progressij.md, теорема 7г: правило 2 на случайных накрытиях (первая программа). Строки jd свободны (кроме h), прочие любые. Запуск: ./ugol4 зерно секунды
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; struct St{ll n=0,v=0,e=0;}; map<string,St> Z; void z(const string&s,double l,double r){auto&a=Z[s];a.n++;a.v+=l>r+1e-9;a.e+=fabs(l-r)<1e-9;}
int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;}
int main(int c,char**v){ G.seed(atoi(v[1])); double T0=atof(v[2]); auto t0=chrono::steady_clock::now(); ll nn=0,sod=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ nn++; int d=rnd(1,4),M=2*d,w=rnd(20,120),hh=rnd(20,120); vector<char>E(w+1),F(hh+1); vector<char>D(M),Tc(M); double q=ur()*.06; int vid=rnd(0,2);
  for(int s=0;s<M;s++)D[s]=ur()<.6; // классы, накрытые у края разностями
  vector<int>kon(M); for(int s=0;s<M;s++)kon[s]=ur()<.5?w+1:rnd(0,w);
  set<int>U,V; for(int x=0;x<=w;x++)if(D[x%M]&&x<kon[x%M]){V.insert(-x);E[x]=ur()>q/3;} for(int x=0;x<=w;x++)if(!E[x]&&!V.count(-x))E[x]=ur()<(vid==0?.5:vid==1?.1:.9); E[0]=E[w]=1;
  for(int y=0;y<=hh;y++)F[y]=y%d==0?ur()>q/4:(D[(M-y%M)%M]?ur()>q:ur()<.1+.5*(vid==2)); F[0]=F[hh]=1;
  double ps=ur(); for(int y=0;y<=hh;y++)if(F[y])for(int x=0;x<=w;x++)if(E[x]&&!U.count(x+y)&&!V.count(y-x)){ bool diff=y>x?ur()>ps*.3:ur()<.1; if(diff)V.insert(y-x);else U.insert(x+y);}
  int Lc=0,La=0; for(int x=0;x<=w;x++)Lc+=U.count(x)+V.count(-x)-E[x]; for(int y=0;y<=hh;y++)La+=U.count(y)+V.count(y)-F[y];
  vector<int>n(M); for(int s=0;s<M;s++)while(s+M*n[s]<=w&&V.count(-s-M*n[s]))n[s]++;
  for(int kap=0;kap<M;kap++){ int x=n[kap]; for(int s=0;s<M;s++){ int t=((kap-s)%M+M)%M,w1=(s+t-kap)/M,r=((s-t)%M+M)%M,w2=(r-(s-t))/M; bool sv=t%d==0; int cnt=0,h=0,sam=0; for(int p=max(1,w1-x);;p++){ int i=p+x-w1; if(i>=n[s]||2*p+x-w1-w2>=n[r]||M*p-t>hh||s+M*i>w)break; 
        if(!sv){ // строка M*p-t обязана быть свободной или потерей столбца a, если клеток с решёткой достаточно
          int kl=0,dy=0; for(int a=0;2*a+p<n[t];a++){ if(M*(a+p)>hh)break; kl++; dy+=!F[M*(a+p)]; } if(kl-dy>Lc)z("разность M*p-t занята",!V.count(M*p-t),0); if(!V.count(M*p-t))continue; }
        else h+=!F[M*p-t]; cnt++; }
      if(cnt){ sod++; z("(*) число строк p <= потери",cnt,Lc+La+h); z("   порча: без потерь строки",cnt,La+h); z("   порча: без потерь столбца",cnt,Lc+h); } } } }
 printf("накрытий %lld, содержательных %lld\n",nn,sod); for(auto&[q,s]:Z)printf("%-45s случаев %10lld нарушений %8lld равенств %8lld\n",q.c_str(),s.n,s.v,s.e); }

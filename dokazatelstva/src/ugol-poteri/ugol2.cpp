// К ugol-poteri.md: лемма о кусках (раздел 5) и счёт сумм одной чётности (раздел 7, шаг 2) на случайных накрытиях.
// Запуск: ./ugol2 зерно секунды [polosa]. С третьим словом берутся узкие полосы с длинными кусками. Строки «порча» должны давать нарушения, но за секунды ловятся не все (ro=1 надёжно ловит test2).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; struct St{ll n=0,v=0,e=0;}; map<string,St> Z; void z(const string&s,double l,double r){auto&a=Z[s];a.n++;a.v+=l>r+1e-9;a.e+=fabs(l-r)<1e-9;}
int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;}
int main(int c,char**v){ G.seed(atoi(v[1])); double T0=atof(v[2]); auto t0=chrono::steady_clock::now(); ll nn=0; int maxN=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ nn++; int d=rnd(0,2)?1:rnd(2,3), w=rnd(6,70), h=rnd(6,50); vector<char>E(w+1),F(h+1); int vid=rnd(0,2); double p=ur()*.3; int m1=rnd(0,w),m2=rnd(m1,w);
  for(int x=0;x<=w;x++)E[x]=vid==0?ur()<.6: vid==1?(x%d==0?ur()>p:ur()<p/3):((x<=m1||x>=m2)?ur()>p/3:ur()<p/3); for(int y=0;y<=h;y++)F[y]=y%d==0?ur()>p/2:ur()<p/2; if(c>3){ h=rnd(4,9); d=1; for(int y=0;y<=h;y++)F[y]=y<3||ur()<.35; for(int x=0;x<=w;x++)E[x]=ur()<.5; } E[0]=E[w]=F[0]=F[h]=1;
  int O=w+2; vector<char>U(w+h+2),V(w+h+2*O); int L=rnd(0,w),c0=rnd(-w,h); int mode=c>3?3:rnd(0,2); int NN=rnd(1,5),per=2*NN+2*rnd(1,3); double sh=ur()<.5?0:ur()*.1;
  vector<pair<int,int>>kl; for(int y=0;y<=h;y++)if(F[y])for(int x=0;x<=w;x++)if(E[x])kl.push_back({x,y}); if(rnd(0,1))shuffle(kl.begin(),kl.end(),G);
  for(auto[x,y]:kl){ if(U[x+y]||V[y-x+O])continue; bool su=mode==3?((x-y+64*per)/2%(per/2))>=NN: mode==0?ur()<.5: mode==1?x>L:(abs(y-x-c0)>w/2); if(ur()<sh)su=!su; if(su)U[x+y]=1;else V[y-x+O]=1; } for(int i=rnd(0,3);i>0;i--){if(rnd(0,1))U[rnd(0,w+h)]=1;else V[rnd(0,w+h)+2]=1;}
  auto u=[&](int s){return s>=0&&s<=w+h+1&&U[s];}; auto r=[&](int q){return q+O>=0&&q+O<(int)V.size()&&V[q+O];}; vector<int>R(h+1); for(int y=0;y<=h;y++)if(F[y])for(int x=0;x<=w;x++)R[y]+=u(x+y)+r(y-x)-E[x];
  // куски разностей на строке f
  for(int f=0;f+2*d<=h;f++){ if(!(F[f]&&F[f+d]&&F[f+2*d]))continue; int sum=0,NM=0; for(int q=2*d;q<=w;q++){ if(!r(f-q)||r(f-q+2*d))continue; int N=0; while(q+2*d*N<=w&&r(f-q-2*d*N))N++; sum+=N; NM=max(NM,N);} if(!NM)continue;
    if(f+(NM+1)*d>h)continue; maxN=max(maxN,NM); double ro=1; int cc=0; for(int N=1;N<=NM;N++){cc+=F[f+(N+1)*d]; ro=max(ro,double(N)/cc);} int l=R[f]+R[f+d];
    z("куски: внутренних мест <= ro*l+d",sum,ro*l+d); z("  порча: без d",sum,ro*l); z("  порча: ro=1",sum,l+d); z("  порча: только строка f",sum,ro*R[f]+d); }
  // число сумм одной чётности: кусок K разностей вокруг нуля
  for(int pi=0;pi<2;pi++){ int om=pi; if(!r(om))continue; int la=om,ka=om; while(r(la+2))la+=2; while(r(ka-2))ka-=2; if(ka>0)continue; int li=0; for(int q=-w-1;q<=h;q++)if(((q-pi)%2==0)&&r(q)&&(q<ka||q>la))li++; int nU=0; for(int s=0;s<=w+h;s++)if((s-pi)%2==0)nU+=u(s);
    int A=0,B=0; for(int i=0;i<=w;i++)if((i-pi)%2==0&&i>-ka)A+=E[i]; for(int j=0;j<=h;j++)if((j-w-pi)%2==0&&j<w+ka)B+=F[j]; if(A+B<2)continue;
    z("суммы чётности >= низ+право-1-2*лишних",A+B-1-2*li,nU); z("  порча: без -1",A+B-2*li,nU); z("  порча: лишние один раз",A+B-1-li,nU); z("  порча: без лишних",A+B-1,nU); }
 }
 printf("накрытий %lld, самый длинный кусок %d\n",nn,maxN); for(auto&[q,s]:Z)printf("%-45s случаев %10lld нарушений %8lld равенств %8lld\n",q.c_str(),s.n,s.v,s.e); }

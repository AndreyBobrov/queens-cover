// К kraj-bez-progressij.md: короткие хвосты (7а) и правила 1 и 2 (7г) на случайных накрытиях, с настоящими потерями. Запуск: ./hvosty_isp зерно секунды. Строки «порча» должны давать нарушения
// Строка 0 и столбец 0 крайние. Строки jd свободны, кроме h. Хвост s: места s+2di строки 0 подряд с занятой разностью -(s+2di).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;} map<string,array<ll,3>> Z; void z(const char*s,ll l,ll r){auto&a=Z[s];a[0]++;a[1]+=l>r;a[2]+=l==r;}
int main(int c,char**v){ G.seed(atoi(v[1])); double T=atof(v[2]); auto t0=chrono::steady_clock::now(); ll nn=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ nn++; int d=rnd(1,4),M=2*d,W=rnd(3*M,90),H=rnd(3*M,120),O=W+1; vector<char>E(W+1),F(H+1),U(W+H+1),V(W+H+3); vector<int>n(M); double pe=ur()<.5?0:ur()*.15,pf=ur(),ph=ur()<.5?0:ur()*.08;
  for(int s=0;s<M;s++){n[s]=rnd(0,2)?rnd(0,(W-s)/M+1):rnd(0,3); for(int i=0;i<n[s]&&s+M*i<=W;i++)V[O-s-M*i]=1;}
  for(int x=0;x<=W;x++)E[x]=V[O-x]?ur()>=pe:ur()<.5; for(int y=0;y<=H;y++)F[y]=y%d==0?ur()>=ph:ur()<pf*(rnd(0,1)); E[0]=E[W]=F[0]=F[H]=1; if(d<=H)F[d]=1; if(2*d<=H)F[2*d]=1;
  double ps=ur(); int vid=rnd(0,2); for(int y=0;y<=H;y++)if(F[y])for(int x=0;x<=W;x++)if(E[x]&&!U[x+y]&&!V[O+y-x]){ bool raz= y>x? (vid==0?ur()>ps: vid==1? true: F[y-x]||ur()<.1) : false; if(raz)V[O+y-x]=1; else U[x+y]=1; }
  auto r0=[&](int x){return U[x]+V[O-x]-E[x];}; auto ra=[&](int y){return U[y]+V[O+y]-F[y];}; int L0=0,La=0; for(int x=0;x<=W;x++)L0+=r0(x); for(int y=0;y<=H;y++)La+=ra(y);
  for(int s=0;s<M;s++){ n[s]=0; while(s+M*n[s]<=W&&V[O-s-M*n[s]])n[s]++; }
  // 7а: хвост s, строки решётки y=Mj, j<n; дыры среди них, свободные строки класса -s по модулю 2d
  for(int s=0;s<M;s++){ int N=min(n[s],H/M+1); if(N<1)continue; int h=0,g=0,la=0; for(int j=1;j<N;j++)h+=!F[M*j]; for(int p=1;M*p-s<=H&&p<N;p++){g+=F[M*p-s];la+=ra(M*p-s);} for(int i=0;i<N;i++)la+=r0(s+M*i); z("7а: n <= 1+h+g+2*потери",N,1+h+g+2*la); z("  порча: 1*потери",N,1+h+g+la); z("  порча: без h",N,1+g+2*la); z("  порча: без g",N,1+h+2*la); z("7а: потери хвоста и его строк <= всех",la,L0+La); }
  // 7г (*)
  for(int kap=0;kap<M;kap++){ int x=n[kap]; if(kap+M*x>W)continue; for(int s=0;s<M;s++){ int t=((kap-s)%M+M)%M; int cnt=0,h=0; for(int p=1;M*p-t<=H;p++){ int st=M*p-t+kap+M*x,i=(st-s)/M; if(i>=n[s])break; int sum=st+M*p-t,r=sum%M,q=sum/M; if(q>=n[r])break; int y=M*p-t; if(t%d==0)h+=!F[y]; else { // сколько клеток (t+2di, 2d(i+p)) с суммой на хвосте t
            int kl=0,dy=0; for(int i2=0;2*i2+p<n[t]&&M*(i2+p)<=H;i2++){kl++;dy+=!F[M*(i2+p)];} if(kl-dy>L0){z("7г п.1: разность занята",!V[O+y],0);} if(!V[O+y])continue; } cnt++; }
     if(cnt){ z("7г (*): p <= потери",cnt,L0+La+h); z("  порча (*): без столбца a",cnt,L0+h); z("  порча (*): без строки c",cnt,La+h);} } }
 }
 printf("накрытий %lld\n",nn); for(auto&[s,a]:Z)printf("%-45s случаев %10lld нарушений %9lld равенств %9lld\n",s.c_str(),a[0],a[1],a[2]); }

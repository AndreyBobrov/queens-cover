// К posle-promezhutka.md, теорема 12: внутренние куски через середины и счёт хвостов, с настоящими потерями. ./trojka зерно секунды
// Случайные накрытия прямоугольника [0,W]x[0,H]; строки f и f+d свободны. Строки «порча» должны давать нарушения.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;} map<string,array<ll,3>> Z; void z(const char*s,ll l,ll r){auto&a=Z[s];a[0]++;a[1]+=l>r;a[2]+=l==r;}
int main(int c,char**v){ G.seed(atoi(v[1])); double T=atof(v[2]); auto t0=chrono::steady_clock::now(); ll nn=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T){ nn++; int W=rnd(5,60),H=rnd(5,60),O=W; vector<char>E(W+1),F(H+1),U(W+H+1),V(W+H+1); int vid=rnd(0,3),dd=rnd(1,3),g1=rnd(1,H),g2=rnd(0,25); double pe=.2+.8*ur(),pf=.3+.7*ur(),sh=ur()<.5?0:ur()*.1;
  for(int x=0;x<=W;x++)E[x]=vid==3?(x<W/3||x>2*W/3):ur()<pe; for(int y=0;y<=H;y++)F[y]=(y>=g1&&y<g1+g2)?0:vid==1?(y%dd==0||ur()<.2):ur()<pf; E[0]=E[W]=F[0]=F[H]=1;
  int x0=rnd(0,W),m=rnd(0,2),pr=rnd(1,6); vector<pair<int,int>>kl; for(int y=0;y<=H;y++)if(F[y])for(int x=0;x<=W;x++)if(E[x])kl.push_back({x,y}); if(rnd(0,1))shuffle(kl.begin(),kl.end(),G);
  for(auto[x,y]:kl){ if(U[x+y]||V[y-x+O])continue; bool su=m==0?ur()<.5:m==1?x>x0:((x-y+600)/pr)%2; if(ur()<sh)su=!su; if(su)U[x+y]=1;else V[y-x+O]=1; }
  auto u=[&](int s){return s>=0&&s<=W+H&&U[s];}; auto w=[&](int q){return q>=-W&&q<=H&&V[q+O];}; auto ls=[&](int y,int x){return (int)u(x+y)+w(y-x)-E[x];};
  int La=0,Lb=0; for(int y=0;y<=H;y++){La+=u(y)+w(y)-F[y];Lb+=u(W+y)+w(y-W)-F[y];}
  for(int d=1;d<=3;d++)for(int f=0;f+d<=H;f++){ if(!F[f]||!F[f+d])continue; int M=2*d,Lf=0,Lg=0,nE=0; for(int x=0;x<=W;x++){Lf+=ls(f,x);Lg+=ls(f+d,x);nE+=E[x];}
    // ro по строкам решётки; за краем строки свободными не считаем
    int P=1,Q=1,cc=0; bool ok=true; for(int N=1;;N++){ int y=f+(N+1)*d; if(y>H){ok=false;break;} cc+=F[y]; if(cc>Lf+Lg)break; if(!cc){ok=false;break;} if(N*Q>P*cc){P=N;Q=cc;} } bool spl=true; for(int j=0;j<=2*(Lf+Lg)+3;j++)spl&=f+j*d<=H&&F[f+j*d]; if(spl){P=Q=1;} else if(ok&&P<2*Q){P=2;Q=1;} if(!ok&&!spl)continue;
    int hv=0,obr=1; for(int s=0;s<M&&s<=W;s++){ int K=0,L=0; for(int x=s;x<=W;x+=M)L+=ls(f,x); for(int x=s+d>=M?s-d:s+d;x<=W;x+=M)L+=ls(f+d,x);
      int a=s; while(a<=W&&w(f-a)){hv++;obr&=a<f;a+=M;} for(int x=a;x<=W;x+=M)K+=w(f-x); int b=W-(W-s)%M; while(b>=0&&u(f+b)){hv++;obr&=W-b<f;b-=M;} for(int x=b;x>=0;x-=M)K+=u(f+x);
      z(spl?"класс: внутренних <= ro(L+L')+2, ro=1":"класс: внутренних <= ro(L+L')+2, ro>=2",K*Q,P*L+2*Q); z("  порча: +1 вместо +2",K*Q,P*L+Q); int L0=0; for(int x=s;x<=W;x+=M)L0+=ls(f,x); z("  порча: без потерь строки f+d",K*Q,P*L0+2*Q); }
    z("всего: |E| <= хвосты+(ro-1)L+ro*L'+4d",nE*Q,hv*Q+(P-Q)*Lf+P*Lg+4*d*Q);
    if(obr&&f>0){ int i=0,al=0,be=0; for(int y=0;y<f;y++)i+=F[y]; for(int y=1;y<f;y++){al+=u(y);be+=w(y-W);} z("хвосты <= 2i-s+потери столбцов a и b",hv,2*i-al-be+La+Lb); z("  порча: 2i-s",hv,2*i-al-be); } } }
 printf("накрытий %lld\n",nn); for(auto&[s,a]:Z)printf("%-45s случаев %10lld нарушений %8lld равенств %8lld\n",s.c_str(),a[0],a[1],a[2]); }

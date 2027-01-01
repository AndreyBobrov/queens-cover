// К kraj-bez-progressij.md: теоремы 4, 5, 8, хвосты из 6в и лемма К при q = 2 на случайных накрытиях (первая программа). Запуск: ./ugol3 зерно секунды. Строки «порча» должны давать нарушения
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; struct St{ll n=0,v=0,e=0;}; map<string,St> Z; void z(const string&s,double l,double r){auto&a=Z[s];a.n++;a.v+=l>r+1e-9;a.e+=fabs(l-r)<1e-9;}
int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;}
int main(int c,char**v){ G.seed(atoi(v[1])); double T0=atof(v[2]); auto t0=chrono::steady_clock::now(); ll nn=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ nn++;
  { // прямоугольник W>H
   int H=rnd(3,16),W=H+rnd(1,24); vector<char>E(W+1),F(H+1); double pe=ur(),pf=ur(); int vid=rnd(0,2); for(int x=0;x<=W;x++)E[x]=vid==0?ur()<pe:vid==1?(x<3||x>W-3||(x>=W-H&&x<=H))&&ur()<.8:(x>H?ur()<.7:ur()<.1); for(int y=0;y<=H;y++)F[y]=ur()<(vid?0.9:pf); E[0]=E[W]=F[0]=F[H]=1;
   set<int>U,V; vector<pair<int,int>>k; for(int x=0;x<=W;x++)if(E[x])for(int y=0;y<=H;y++)if(F[y])k.push_back({x,y}); if(rnd(0,1))shuffle(k.begin(),k.end(),G); int m=rnd(0,2); for(auto[x,y]:k)if(!U.count(x+y)&&!V.count(y-x)){ bool s=m==0?ur()<.5:m==1?(x<W/2)==(y>H/2):(x<W/2)==(y<H/2); if(s)U.insert(x+y);else V.insert(y-x);}
   int nF=count(F.begin(),F.end(),1),D=W-H,n0=(int)U.size()+(int)V.size()-2*nF; int mimo=0; for(int s:U)mimo+=!(s<=H||s>=W); for(int q:V)mimo+=!(q>=0||q<=H-W);
   z("4а. мимо столбцов a и b <= |U|+|V|-2|F|",mimo,n0); z("   порча: -1",mimo,n0-1);
   for(int x=H+1;x<=W;x++)if(E[x]){ if(x<D)z("4б. между H и W-H: |F| <= мимо",nF,n0); else {int dF=H+1-nF; z("4в. 2(W-x)-H-1 <= дыры F+мимо",2*(W-x)-H-1,dF+n0); z("   порча: без дыр",2*(W-x)-H-1,n0);} }
   int s=0; for(int x=0;x<D;x++)s+=E[x]; z("5. столбцов ближе W-H к краю <= 2мимо+2",s,2*n0+2); z("   порча: мимо+1",s,n0+1);
  }
  { // хвосты и класс по модулю 2
   int w=rnd(4,40),h=rnd(4,40); vector<char>E(w+1),F(h+1); int x0=rnd(0,w),y0=rnd(0,h),d1=rnd(1,4),d2=rnd(1,3); double q=ur()*.3; for(int x=0;x<=w;x++)E[x]=(x%(x<x0?d1:d2)==0)?ur()>q:ur()<q/2; for(int y=0;y<=h;y++)F[y]=(y%(y<y0?d1:d2)==0)?ur()>q:ur()<q/2; E[0]=E[w]=F[0]=F[h]=1;
   set<int>U,V; double s=ur(); int c0=rnd(0,w); int m=rnd(0,2); for(int y=0;y<=h;y++)if(F[y])for(int x=0;x<=w;x++)if(E[x]&&!U.count(x+y)&&!V.count(y-x)){bool z1=m==0?ur()<s:m==1?x>c0:(x+y)%d1==0; if(z1)U.insert(x+y);else V.insert(y-x);} if(ur()<.5)V.insert(rnd(-w,h));
   int La=0; for(int y=0;y<=h;y++)La+=U.count(y)+V.count(y)-F[y];
   for(int f=0;f<h;f++)if(F[f])for(int sg=0;sg<2;sg++){ int n=0; while(sg+2*n<=w&&V.count(f-sg-2*n))n++; int t=0,nn=0; bool pr=n>0&&f-sg-2*(n-1)<=0; for(int i=0;i<n;i++)if(f-sg-2*i>0){nn++;t+=F[f-sg-2*i];} z("6в. хвост: мест с отступом > 0 <= свободных строк ниже + потери столбца a",nn,t+La); z("   порча: без потерь",nn,t);
      int Lf=0; for(int x=0;x<=w;x++)Lf+=U.count(x+f)+V.count(f-x)-E[x]; int e=0,ff=0,u=0,v1=0,q1=0,am=-1,bm=0,tm=0; for(int x=sg;x<=w;x+=2)if(E[x]){e++;if(am<0)am=x;bm=x;} for(int y=f;y<=h;y+=2)if(F[y]){ff++;tm=y;} for(int z1:U)u+=((z1-f-sg)%2==0); for(int z1:V)v1+=((z1-f+sg)%2==0); for(int x=sg;x<=w;x+=2)q1+=V.count(f-x); if(e<2||ff<2)continue; int g=u+v1+2-e-ff;
      double pr2=(bm-am<=tm-f)?(v1+g+1)/2.0:(v1+e-ff+2*g)/2.0; z("К, q=2: разностей одной чётности на строке <= половина+потери",q1,pr2+Lf); z("   порча: без потерь строки",q1,pr2-1); }
  }
  { // теорема 8 по модулю l
   int d=rnd(1,4),L=rnd(6,60),l=d*L; int vid=rnd(0,3); vector<char>A(l),B(l),P(l),D(l); int e=rnd(0,d-1); double pA=ur()<.4?0:ur()*.12,pB=ur()<.5?0:ur()*.08;
   for(int i=0;i<l;i++){ bool q=i%d==0||(vid==3&&i%d==e); A[i]=q&&ur()>=pA; B[i]=q&&ur()>=pB; if(ur()<.002)A[i]=1; if(ur()<.002)B[i]=1; } A[0]=B[0]=1; int N=count(A.begin(),A.end(),1),nB=count(B.begin(),B.end(),1); if(nB<N||N<2)continue;
   int sm=vid==2; for(int i=rnd(0,3);i>0;i--)(sm?D:P)[rnd(0,l-1)]=1; if(vid==3&&e)for(int i=e;i<l;i+=d)P[i]=1;
   for(int y=0;y<l;y++)if(B[y])for(int x=0;x<l;x++)if(A[x]){ int s=(x+y)%l,q=(x-y+l)%l; if(P[s]||D[q])continue; bool b=ur()<.002; if(b!=(bool)sm)P[s]=1;else D[q]=1; }
   int p=count(P.begin(),P.end(),1),q=count(D.begin(),D.end(),1); int eps=p+q-N; z("8а. |P|+|D| >= N",N,p+q); double mn=min(p,q); if(!(4*mn<=N&&(N+eps-mn)*(N+eps-mn)<1.5*N*(N-2*mn)))continue;
   vector<char>Hh(l); int hL=0; for(int i=0;i<l;i++)if(B[i])for(int j=0;j<l;j++)if(B[j])Hh[(i-j+l)%l]=1; for(char a:Hh)hL+=a; bool g=l%hL==0; int dd=g?l/hL:1; for(int i=0;i<l;i++)g&=(i%dd==0)==(bool)Hh[i]; z("8б. B-B подгруппа",!g,0); bool in=1; for(int i=0;i<l;i++)in&=!(A[i]&&!Hh[i]); z("8в. A в подгруппе",!in,0);
   auto&X=p<=q?D:P; bool pol=1; for(int i=0;i<l;i++)if(Hh[i])pol&=(bool)X[i]; z(p<=q?"8г. разности дают всю подгруппу":"8г. суммы дают всю подгруппу",!pol,0); z("8д. меньших линий <= eps-дыры A",mn,eps-(hL-N)); z("   порча: -1",mn,eps-(hL-N)-1);
  } }
 printf("накрытий %lld\n",nn); for(auto&[q,s]:Z)printf("%-50s случаев %10lld нарушений %8lld равенств %8lld\n",q.c_str(),s.n,s.v,s.e); }

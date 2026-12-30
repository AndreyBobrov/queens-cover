// Леммы H и 20' в настоящих величинах (рецензент). запуск: ./h зерно секунд наибольшее_k
// Независимая проверка леммы H по шагам, в НАСТОЯЩИХ величинах, на произвольных накрытиях (любой g). N0=2k/d, k любое с W<=4k.
#include <bits/stdc++.h>
using namespace std;
mt19937 rn; int U(int a){return rn()%a;}
struct T{double n=0,bad=0,mx=-1e9;}; map<string,T> st; int pr=0;
const int O=400; int SS[2*O],DD[2*O],AA[2*O],BB[2*O];
vector<int>A,B;
void dump(){printf(" A:");for(int x:A)printf(" %d",x);printf(" B:");for(int x:B)printf(" %d",x);printf(" S:");for(int i=0;i<2*O;i++)if(SS[i])printf(" %d",i-O);printf(" D:");for(int i=0;i<2*O;i++)if(DD[i])printf(" %d",i-O);puts("");}
void le(const char*nm,double a,double b,bool x=false){auto&t=st[nm];t.n++;t.mx=max(t.mx,a-b);if(a>b+1e-9){t.bad++;if(!x&&pr++<6){printf("НАРУШЕНИЕ %s %g > %g",nm,a,b);dump();}}}
vector<vector<double>> C(5,vector<double>(400));
int md(int x,int d){return((x%d)+d)%d;}
double pos(double x){return x>0?x:0;}
// возвращает точную сумму по классам (шаг 1) и проверяет шаги
struct Res{double T;vector<double> per;vector<int> la;};
Res step(int p,int d,int k,bool full){
  int fp=B[p],a1=A[0],a2=A.back(); double N0=2.0*k/d; auto G=[&](int x){return SS[x+fp+d+O]-DD[fp-x+O];}; auto r=[&](int x){return SS[x+fp+O]+DD[fp-x+O]-AA[x+O];};
  auto mid=[&](int x){return x>a1+k&&x<a2-k;};
  vector<int> nA(d),nBf(d),nB(d),nS(d),nD(d),mn(d,1e9),mx(d,-1e9),la(d);
  for(int x:A){int m=md(x,d);nA[m]++;mn[m]=min(mn[m],x);mx[m]=max(mx[m],x);} for(int y:B){nBf[md(y,d)]++;if(y>=fp)nB[md(y,d)]++;} for(int i=0;i<2*O;i++){nS[md(i-O,d)]+=SS[i];nD[md(i-O,d)]+=DD[i];}
  for(int x=a1;x<=a2;x++)la[md(x,d)]+=r(x);
  double X=0,Y=0,ZS=0,ZD=0,al=0,Gt=0; for(int i=0;i<d;i++){if(nA[i]){X+=pos(N0-nA[i]);al=max(al,nA[i]-N0);}Y+=pos(N0-nB[i]);ZS+=pos(nS[i]-N0);ZD+=pos(nD[i]-N0);}
  for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(nA[i]&&nBf[j]){double g=nS[md(i+j,d)]+nD[md(j-i,d)]+2-nA[i]-nBf[j];le("факт 2: g_ij>=0",0,g);Gt+=g;}
  vector<int> be,alf; double ovm=0,ovp=0; vector<double> per(d); double UbS=0,UaS=0,Dbe=0,Sal=0; vector<int> Im,Ip; int cnt2=0; double lam2=0;
  for(int i=0;i<d;i++){ vector<int>Xs;for(int x=a1;x<=a2;x++)if(md(x,d)==i)Xs.push_back(x); if(Xs.empty())continue; int m=Xs.size(); int nm=0,npl=0,inM=0; for(int x:Xs)if(mid(x)){inM++;nm+=G(x)==-1;npl+=G(x-d)==1;}
    if(la[i]>=2){le("класс в середине <= N0+1",inM,N0+1);per[i]=inM;cnt2++;lam2+=la[i];continue;}
    int z=-1;for(int j=0;j<m;j++)if(r(Xs[j]))z=j;
    int P=0;while(P<m&&G(Xs[P])==-1&&r(Xs[P])==0)P++; int Q=0;while(Q<m&&G(Xs[m-1-Q]-d)==1&&r(Xs[m-1-Q])==0)Q++;
    int allm=0,allp=0;for(int x:Xs){allm+=G(x)==-1;allp+=G(x-d)==1;}
    int exm=0,exp_=0;for(int j=0;j<P;j++)exm+=Xs[j]>a1+k;for(int j=0;j<Q;j++)exp_+=Xs[m-1-j]<a2-k;
    le("место в краю >= N0/2-1",N0/2-1,[&]{int c=0;for(int x:Xs)c+=x<=a1+k;return c;}());
    if(la[i]==0){le("шаг1: чистый класс: минусы только начальный чистый участок",allm,P);le("шаг1: чистый класс: плюсы только конечный",allp,Q);ovm+=exm;ovp+=exp_;if(exm)Im.push_back(i);if(exp_)Ip.push_back(i);per[i]=exm+exp_;continue;}
    int gz=G(Xs[z]),gp=G(Xs[z]-d); bool typeA; if(gp==1&&gz==0){typeA=true;st["  вид: упала с +1 на 0"].n++;} else if(gp==0&&gz==-1){typeA=false;st["  вид: упала с 0 на -1"].n++;} else {st["  вид: не упала"].n++; if(gz<gp){puts("падение больше 1");dump();exit(1);} int j=0;while(j<m&&G(Xs[j])==-1)j++; typeA=!(z<j); st[typeA?"  вид: не упала, альфа":"  вид: не упала, бета"].n++;}
    if(typeA){le("шаг1 альфа: минусы это чистый начальный участок",allm,P);ovm+=exm;if(exm)Im.push_back(i);alf.push_back(i);per[i]=exm+allp;}
    else{le("шаг1 бета: плюсы это чистый конечный участок",allp,Q);ovp+=exp_;if(exp_)Ip.push_back(i);be.push_back(i);per[i]=exp_+allm;}
  }
  auto half=[&](vector<int>v,bool beta){ // v классы; beta: минусы
    vector<pair<int,int>> o; double sU=0,dp=0; for(int i:v){int UU=0;for(int x=a1;x<=a2;x++)if(md(x,d)==i)UU+=beta?G(x)==-1:G(x-d)==1; if(!nA[i]){le("A_i пусто: U<=1",UU,1);continue;} o.push_back({beta?mn[i]:-mx[i],i}); sU+=UU-N0/2; int l=beta?md(fp-i,d):md(fp+i,d); dp+=pos((beta?nD[l]:nS[l])-N0);
      for(int q=0;q<d;q++)if(nA[q]&&(beta?mn[q]<=mn[i]:mx[q]>=mx[i])){int j=beta?md(q+l,d):md(l-q,d); double Dl=beta?nD[l]:nS[l], Sl=beta?nS[md(q+j,d)]:nD[md(j-q,d)]; double u=nA[q]-N0,vv=nB[j]-N0; if(nB[j]){double g=Sl+Dl+2-nA[q]-nB[j]; double L5=(Dl+pos(nA[q]-nB[j]))/2+g+.5; le(nA[q]==1||nB[j]==1?"шаг3: лемма 5, есть одноэлементный":"шаг3: U<=1+лемма 5",UU,1+L5); le("X шаг3 без 1",UU,L5,true);} else st["  пустой B'_j в (1)"].n++;
        le("(1)",UU-N0/2,3.5+1.5*pos(Dl-N0)+pos(Sl-N0)+pos(-u)+1.5*pos(-vv)); }}
    int n=o.size(); if(!n)return 0.0; sort(o.begin(),o.end()); double WW=(beta?ZS:ZD)+1.5*Y; double f=1e18;for(int j=1;j<=4;j++)f=min(f,C[j][n]*X+j*WW); le("шаг4: сумма U-N0/2 с f(n), настоящие величины",sU,3.5*n+f+1.5*dp); if(n>=4)le("шаг4 при n>=4",sU,3.5*n+f+1.5*dp); le("X шаг4 без u-части",sU,3.5*n+(beta?ZS:ZD)+1.5*Y+1.5*dp,true); return dp; };
  double dbe=half(be,true),dal=half(alf,false);
  if(N0>1.5){ for(int s=0;s<2;s++){ auto&I=s?Ip:Im; double ov=s?ovp:ovm,Z=s?ZS:ZD,Zo=s?ZD:ZS,dd=s?dal:dbe; for(double L:{1.5,2.,3.,6.,10.})for(double b:{.15,.3,.5,1.}){double ka=L/(L-1); double q0=Y/(N0-1); double V1=L*Y*(.5+(al+1.5)/(N0-1)),V2=4.5*b*d+1.5*Z+ka*Zo+ka*(X+1.5*Y);auto V3=[&](double q){return(2.5+al/2)*q+ka*Gt/q+Z/2+ka*Y/2+ka*p;}; double m0=max({V1,V2,V3(b*d),V3(d)}),m1=max({V1+1.5*Z,V2,V3(b*d)+Z,V3(d)+Z}); le("лемма 17' с альфа/бета, настоящие величины",ov,m0); le("шаг5: перелив + D-часть",ov+1.5*dd,m1);
        // по ветвям
        double q=I.size(); if(q>0){ if(q<=L*q0)le("ветвь 1",ov,V1); else if(q<=b*d)le("ветвь 2",ov,V2); else le("ветвь 3",ov,V3(q)); } } } }
  double T=0;for(double x:per)T+=x; int z0=0,z1=0,z2=0; for(int x=a1+k+1;x<a2-k;x++){z0+=G(x)==-1||G(x-d)==1;z1+=G(x)!=0;z2+=G(x-d)!=0;} int n1=0;for(int i=0;i<d;i++)n1+=la[i]<=1; le("шаг6 без сдвига",z0,T);le("шаг6 G(x)",z1,T+n1);le("шаг6 G(x-d)",z2,T+n1);le("X шаг6 без d",max(z1,z2),T,true);
  return {T,per,la}; }
int main(int c,char**v){rn.seed(atoi(v[1]));double sek=atof(v[2]);int NM=atoi(v[3]);
 for(int n=0;n<400;n++)C[1][n]=n;for(int j=2;j<5;j++)for(int n=0;n<400;n++){C[j][n]=C[j-1][n];for(int m=1;m<n;m++)C[j][n]=min(C[j][n],C[j-1][m]+(double)(n-m)/m);}
 for(int j=1;j<5;j++)for(int n=1;n<400;n++)if(C[j][n]<C[j][n-1]-1e-12)puts("c_j не монотонна");
 auto t0=clock();long nn=0; while((clock()-t0)/1e6<sek){
  int W=8+U(NM); memset(SS,0,sizeof SS);memset(DD,0,sizeof DD);memset(AA,0,sizeof AA);memset(BB,0,sizeof BB);A.clear();B.clear();
  int fam=U(5); auto mk=[&](vector<int>&V,int fam,int W,int sh){ int per=1+U(6),mask=1+U((1<<per)-1); int gapl=U(W),gapr=gapl+U(W/2+1); int pd=60+U(41); for(int i=0;i<=W;i++){bool in; if(fam==0)in=true; else if(fam==1)in=i<gapl||i>gapr; else if(fam==2)in=mask>>(i%per)&1; else if(fam==3)in=U(100)<pd; else in=(i<gapl||i>gapr)||(mask>>(i%per)&1); if(U(40)==0)in=!in; if(in)V.push_back(i+sh);} };
  mk(A,fam,W,-W/2);mk(B,U(3)?fam:U(5),W+U(5)-2,-W/2); if(U(3)==0){B=A;} if(A.size()<2||B.size()<4)continue; for(int x:A)AA[x+O]=1;for(int y:B)BB[y+O]=1;
  // накрытие: у низа слева разности, справа суммы и т.п. со случайной границей
  int mode=U(5); vector<pair<int,int>> cells; for(int x:A)for(int y:B)cells.push_back({x,y}); shuffle(cells.begin(),cells.end(),rn); if(mode==3)sort(cells.begin(),cells.end(),[](auto a,auto b){return max(abs(a.first),abs(a.second))>max(abs(b.first),abs(b.second));}); int bias=20+U(61);
  double r1=W*(0.3+U(100)/100.0); if(mode==4){ for(int i=-2*W;i<=2*W;i++){ if(abs(i)<=r1/1.0*0.5+W*0.25)SS[i+O]=1; if(abs(i)<=r1*0.5+W*0.25)DD[i+O]=1; } }
  for(auto[x,y]:cells)if(!SS[x+y+O]&&!DD[y-x+O]){ bool s; if(mode==0)s=U(100)<bias; else if(mode==1)s=(abs(x+y)<abs(y-x)); else if(mode==2)s=(x>0)==(y<0)?U(100)<85:U(100)<15; else s=abs(x+y)<abs(y-x)?U(100)<90:U(100)<10; if(s)SS[x+y+O]=1;else DD[y-x+O]=1;}
  // убрать лишние
  {vector<int> cs(2*O),cd(2*O); // линия нужна, если есть клетка только на ней
   vector<int> L; for(int i=0;i<2*O;i++){if(SS[i])L.push_back(i);if(DD[i])L.push_back(i+10000);} shuffle(L.begin(),L.end(),rn); for(int l:L){bool need=false; if(l<10000){for(int x:A){int y=l-O-x; if(abs(y)<O&&BB[y+O]&&!DD[y-x+O]){need=true;break;}} if(!need&&U(10))SS[l]=0;} else {for(int x:A){int y=l-10000-O+x; if(abs(y)<O&&BB[y+O]&&!SS[x+y+O]){need=true;break;}} if(!need&&U(10))DD[l-10000]=0;}}}
  int ex=U(3)?0:U(4); for(int e=0;e<ex;e++){int q=U(4*W)-2*W; if(U(2))SS[q+O]=1;else DD[q+O]=1;}
  nn++; int a1=A[0],a2=A.back(),w=a2-a1; if(w<4)continue;
  for(int p=0;p<(int)B.size()-2&&p<6;p++)for(int d=1;d<=min(9,W/2);d++)if(BB[B[p]+d+O]&&B[p]+d<B.back()){ int k=(w+3)/4+U(max(1,w/4)); step(p,d,k,true);}
  // лемма 20': прямо по классам
  for(int p=0;p<(int)B.size()-3&&p<4;p++){int fp=B[p]; int k=(w+3)/4+U(max(1,w/6)); int mA=0;for(int x:A)mA+=x>a1+k&&x<a2-k; int R=0;for(int x=a1;x<=a2;x++)R+=SS[x+fp+O]+DD[fp-x+O]-AA[x+O];
   for(int d1=1;d1<=6;d1++)for(int d2=d1;d2<=8;d2++){int d3=d1+d2; if(!BB[fp+d1+O]||!BB[fp+d2+O]||!BB[fp+d3+O]||fp+d3>=B.back()||d3>k)continue; auto r1=step(p,d1,k,false),r3=step(p,d3,k,false);
    if(d1==d2){double s=0;double N0=2.0*k/d1;for(int i=0;i<d1;i++){if(r1.la[i]>=2)s+=N0+1;else s+=r1.per[i]+r3.per[i]+r3.per[i+d1]+2+2*r1.la[i];} le("20' п.1 (по классам) +3R",mA,s+3*R); double s2=0;for(int i=0;i<d1;i++){if(r1.la[i]>=2)s2+=N0+1;else s2+=r1.per[i]+2+2*r1.la[i];} le("X 20' п.1 без 2d",mA,s2+3*R,true);}
    {auto r2=step(p,d2,k,false);double N0=2.0*k/d2;double dob=0,s2=0;for(int i=0;i<d2;i++){if(r2.la[i]>=2)s2+=N0+2.0*d3/d2;else{s2+=r2.per[i];if(r2.la[i])dob+=3;}} le("20' п.2 (по классам)",mA,r1.T+s2+r3.T+2*d3+3*R+dob); le("X 20' п.2 без d2",mA,r1.T+r3.T+3*R,true);
     // отдельно: число y в M-d3 с G=-1 и z в M+d3 с G(z-d2)=1
     int cn=0;for(int x=a1+k+1;x<a2-k;x++){int y=x-d3,z=x+d3; auto G=[&](int x){return SS[x+fp+d2+O]-DD[fp-x+O];}; cn+=(G(y)==-1)+(G(z-d2)==1);} le("20' п.2: только d2 со сдвигом",cn,s2+2*d3+dob); le("X 20' п.2: только d2 без 2d3",cn,s2+dob,true);} } }
 }
 printf("накрытий %ld\n",nn);for(auto&t:st)printf("  %-70s %12.0f наруш %8.0f  наиб. (факт-граница) %g\n",t.first.c_str(),t.second.n,t.second.bad,t.second.mx);}

// К ugol-poteri.md, раздел 7: шаги 1-4 теоремы 3 на почти точных накрытиях с запасом g <= GM. Запуск: ./test3 зерно секунды GM [файлы списков]
// Основа: два сплошных куска столбцов и строк (запас 0), дальше случайные ходы: убрать свободную линию, убрать лишнюю диагональ, добавить свободную линию с нужными диагоналями.
// Сплошной угол (a,c) с размахом J проверяется по определению; все оценки записаны для любого g (в тексте g = 4).
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;}
map<string,array<ll,3>> Z; void z(const string&s,bool pl,bool rav=false){auto&a=Z[s];a[0]++;a[1]+=pl;a[2]+=rav;}
int W,H; vector<char>E,F,U,V; // U[x+y], V[y-x+W]
int zap(){ return accumulate(U.begin(),U.end(),0)+accumulate(V.begin(),V.end(),0)+2-accumulate(E.begin(),E.end(),0)-accumulate(F.begin(),F.end(),0); }
int nuzhna(bool su,int i){ // сколько клеток держится только на этой прямой
  int c=0; for(int x=0;x<=W;x++){ int y=su?i-x:i-W+x; if(y<0||y>H||!E[x]||!F[y])continue; if(su?!V[y-x+W]:!U[x+y])c++; } return c; }
bool u(int s){return s>=0&&s<=W+H&&U[s];} bool v(int d){return d>=-W&&d<=H&&V[d+W];}
// лучшее I и R1 для свободных линий X (столбцы или строки), размах RZ, запас g, сколько прямых другого вида на линии: kol(j0)
ll vsego_vn=0;
double Icena(const vector<char>&D,int RZ,int g,int j0){ int i0=0,h1=0; for(int i=0;i<j0;i++)i0+=!D[i]; for(int i=j0;i<=RZ;i++)h1+=D[i]; int l=4*g+2+4*i0-2*h1; if(l<0)return -1; double ro=1; int c=0; for(int N=1;j0+N+1<=RZ;N++){c+=!D[j0+N+1]; if(c>l)return ro*l+1; ro=max(ro,(double)N/c);} return 1e9; }
void proverka(int g){
  int J=-1; while(J+1<=min(W,H)&&v(J+1)&&v(-J-1))J++; if(J<4)return; J=min(J,min(W,H)/2-1); if(J<4)return; if(rnd(0,1))J=rnd(4,J);
  vector<char>DS(J+20),DT(J+20); int s=0,tt=0; for(int i=0;i<=J;i++){DS[i]=!E[i];DT[i]=!F[i];s+=DS[i];tt+=DT[i];} z("дыр s+u <= 2g",s+tt>2*g,s+tt==2*g);
  double I1=1e9,I2=1e9; for(int j=0;j+2<=J;j++){ if(!DS[j]&&!DS[j+1]&&!DS[j+2])I1=min(I1,Icena(DS,J,g,j)); if(!DT[j]&&!DT[j+1]&&!DT[j+2])I2=min(I2,Icena(DT,J,g,j)); } bool est=I1<1e8&&I2<1e8; bool est1=I1<1e8; 
  // прямые подсчёты: куски K_pi и лишние
  int la[2],ka[2]; for(int p=0;p<2;p++){int q=p; while(v(q+2))q+=2; la[p]=q; q=p; while(v(q-2))q-=2; ka[p]=q;} int li=0,liVerh=0; for(int d=-W;d<=H;d++)if(v(d)){int p=((d%2)+2)%2; if(d<ka[p]||d>la[p]){li++; if(d>la[p])liVerh++;}}
  string m=g==0?"":""; if(est){ z("шаг 1: лишних разностей <= I+I'",li>I1+I2,li==(int)(I1+I2)); z("  порча: лишних <= 1",li>1);} if(est1)z("шаг 1/4: лишних выше куска <= I",liVerh>I1+1e-9);
  // шаг 2: число сумм чётности pi
  for(int p=0;p<2;p++){ int A=0,B=0,li1=0; for(int x=0;x<=W;x++)if(x%2==p&&x>-ka[p])A+=E[x]; for(int y=0;y<=H;y++)if(((y-W-p)%2==0)&&y-W<ka[p])B+=F[y]; int nU=0; for(int q=0;q<=W+H;q++)if(q%2==p)nU+=U[q]; for(int d=-W;d<ka[p];d++)if((d-p)%2==0)li1+=v(d); z("шаг 2: |U_pi| >= низ+право-1-2*лишних",nU<A+B-1-2*li1,nU==A+B-1-2*li1); z("  порча: шаг 2 без -1",nU<A+B-2*li1); }
  // шаг 3: для каждой тройки e: самый длинный верхний ряд сумм, дыры строк у верха до R1 не больше B = 4g+2+3q-2s-2u
  if(s+tt<=2*g){ int q=0; while(2*q+1<=J&&DS[2*q+1])q++; int r=2*q+1; if(r<=J)for(int e=0;e+2<=J;e++){ if(DS[e]||DS[e+1]||DS[e+2])continue; int lu=0; for(int th=0;th<2;th++){ int n=0; while(H-th-2*n>=0&&u(e+H-th-2*n))n++; if(n==0)continue; int R1=2*n-2-e; lu=max(lu,R1);} if(lu<1)continue; lu=min(lu,H-J-1); int dy=0; for(int y=0;y<=lu;y++)dy+=!F[H-y]; int B=4*g+2+3*q-2*s-2*tt; z("шаг 3: дыр у верха до R1 <= B",dy>B,dy==B); z("  порча: B-2",dy>B-2); z("  порча: B с q вместо 3q, без +2",dy>4*g+q-2*s-2*tt);
      // шаг 4 для угла (a,t): сумма с отступом j не занята -> разностей выше K на клетках не меньше числа свободных клеток
      int Zz=min(H-la[0],H-la[1]); double I=Icena(DS,J,g,e); if(I<1e8&&Zz>2)for(int j=-6;j<=6;j++){ if(u(H-j))continue; int kl=0; for(int i=max(0,-j);2*i+j<Zz;i++)if(i<=W&&i+j<=H)kl+=E[i]&&F[H-i-j]; z("шаг 4: свободных клеток выше кусков <= I",kl>I+1e-9,kl==(int)I); z("  порча: шаг 4, не больше 0",kl>0);} } }
  // шаг 1 на самой линии: внутренние места сумм и разностей на столбце e
  for(int e=0;e+2<=J;e++){ double I=Icena(DS,J,g,e); if(DS[e]||DS[e+1]||DS[e+2]||I>1e8)continue; int vr=0,vs=0; for(int y=2;y<=H;y++)if(v(y-e)){int q=y; while(q>=0&&v(q-e))q-=2; if(q>=0)vr++;} for(int y=0;y<=H-2;y++)if(u(y+e)){int q=y; while(q<=H&&u(q+e))q+=2; if(q<=H)vs++;} z("шаг 1: внутренних разностей на e <= ro*l+1",vr>I+1e-9,fabs(vr-I)<1); z("шаг 1: внутренних сумм на e <= ro*l+1",vs>I+1e-9,fabs(vs-I)<1); z("  порча: внутренних <= (I-1)/4",max(vr,vs)>(I-1)/4+1e-9); vsego_vn+=vr+vs; }
}
int main(int ac,char**av){ G.seed(atoi(av[1])); double T0=atof(av[2]); int GM=atoi(av[3]); auto t0=chrono::steady_clock::now(); ll nn=0;
 for(int f=4;f<ac;f++){ ifstream in(av[f]); string l; while(getline(in,l)&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ if(l.find('?')!=string::npos)continue; stringstream ss(l); string q,A,B,D,S; ss>>q>>A>>B>>D>>S; int n=A.size(),a=A.find('.'),b=A.rfind('.'),c=B.find('.'),t=B.rfind('.');
   for(int fx=0;fx<2;fx++)for(int fy=0;fy<2;fy++)for(int os=0;os<2;os++){ W=b-a;H=t-c; E.assign(W+1,0);F.assign(H+1,0);U.assign(W+H+1,0);V.assign(W+H+1,0); int g=2; for(int x=a;x<=b;x++)if(A[x]=='.'){E[fx?b-x:x-a]=1;g--;} for(int y=c;y<=t;y++)if(B[y]=='.'){F[fy?t-y:y-c]=1;g--;}
    auto pr=[&](bool su,int s){ g++; if(su){ if(s<a+c||s>b+t)return; int x=a,y=s-a; if(y>t){x+=y-t;y=t;} int X=fx?b-x:x-a,Y=fy?t-y:y-c; if(fx^fy)V[Y-X+W]=1; else U[X+Y]=1; } else { if(s<c-b||s>t-a)return; int x=a,y=s+a; if(y<c){x+=c-y;y=c;} int X=fx?b-x:x-a,Y=fy?t-y:y-c; if(fx^fy)U[X+Y]=1; else V[Y-X+W]=1; } };
    for(int i=0;i<(int)S.size();i++)if(S[i]=='#')pr(1,i); for(int i=0;i<(int)D.size();i++)if(D[i]=='#')pr(0,n-1-i); if(os){swap(E,F);reverse(V.begin(),V.end());swap(W,H);} for(int x=0;x<=W;x++)if(E[x])for(int y=0;y<=H;y++)if(F[y]&&!U[x+y]&&!V[y-x+W])abort(); nn++; proverka(g); } } }
 while(ac<5&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ int k=rnd(12,90); int pr=rnd(0,3)?rnd(0,6):rnd(0,k); W=H=2*k-1+pr; E.assign(W+1,0);F.assign(H+1,0);U.assign(W+H+1,0);V.assign(W+H+1,0); for(int i=0;i<k;i++)E[i]=E[W-i]=F[i]=F[H-i]=1; for(int i=-(k-1);i<k;i++){U[W+i]=1;V[i+W]=1;} if(zap()!=(pr?0:0)&&pr)abort();
  int hod=rnd(0,60); int gmax=rnd(0,GM); int sh=rnd(4,40); for(int q=0;q<hod;q++){ int t=rnd(0,5); int g=zap(); auto poz=[&](int R){int r=rnd(0,sh); return rnd(0,4)?(rnd(0,1)?min(r,R-1):max(1,R-r)):rnd(1,R-1);};
    if(t<=1){ if(g>=gmax)continue; bool st=rnd(0,1); auto&X=st?E:F; int R=st?W:H,x=poz(R); if(x>0&&x<R)X[x]=0; }
    else if(t<=3){ vector<pair<int,int>>c; for(int i=0;i<=W+H;i++){if(U[i]&&!nuzhna(1,i))c.push_back({1,i}); if(V[i]&&!nuzhna(0,i))c.push_back({0,i});} if(!c.empty()){auto p=c[G()%c.size()]; (p.first?U:V)[p.second]=0;} }
    else if(t==4){ bool st=rnd(0,1); auto&X=st?E:F; int R=st?W:H,x=poz(R); if(x<=0||x>=R||X[x])continue; vector<pair<int,int>>d; X[x]=1; for(int i=0;i<=(st?H:W);i++){ int a=st?x:i,b=st?i:x; if(E[a]&&F[b]&&!U[a+b]&&!V[b-a+W]){ int s=rnd(0,1); (s?U:V)[s?a+b:b-a+W]=1; d.push_back({s,s?a+b:b-a+W}); } } if(zap()>gmax){ for(auto p:d)(p.first?U:V)[p.second]=0; X[x]=0; } }
    else if(g<gmax){ int i=rnd(0,W+H); (rnd(0,1)?U:V)[i]=1; } }
  // отражения, чтобы не все углы были одинаковы
  if(rnd(0,1)){ reverse(E.begin(),E.end()); vector<char>A(W+H+1),B(W+H+1); for(int s=0;s<=W+H;s++){A[W+H-s]=0;} for(int s=0;s<=W+H;s++){ /* x->W-x: сумма s -> разность s-W; разность d -> сумма d+W */ B[s]=U[s]; A[s]=V[s]; } U=A; V=B; }
  if(rnd(0,1)){ swap(E,F); reverse(V.begin(),V.end()); swap(W,H);} 
  for(int x=0;x<=W;x++)if(E[x])for(int y=0;y<=H;y++)if(F[y]&&!U[x+y]&&!V[y-x+W])abort(); nn++; int g=zap(); if(g<0||g>GM)abort();
  proverka(g);
 }
 printf("накрытий %lld\n",nn); for(auto&[s,a]:Z)printf("%-56s случаев %9lld нарушений %9lld равенств %8lld\n",s.c_str(),a[0],a[1],a[2]); }

// Сверка запретов: теоремы Д и Е набраны заново по plotnye-nachala.md и ryadom-dve.md, программы взяты как есть (zapret_u.inc вырезан из razbor_u.cpp, nachala.h + pary.h подключены).
#include <bits/stdc++.h>
using namespace std;
#include "zapret_u.inc"
#include "nachala.h"
// теорема Д: при l потерях и данном k запрещены ли все сразу
bool teorD(long k,int l,const set<int>&S){ if(k<587||l>3)return false; auto e=[&](int x){return S.count(x)>0;}; if(!e(0))return false;
  static const int b[][2]={{1,2},{1,3},{2,3},{1,4},{2,4},{3,4},{1,5},{4,5},{3,6}}; for(auto&p:b)if(e(p[0])&&e(p[1]))return true;
  if(e(2)&&e(5)&&k>=(l<=2?587:607))return true; if(e(3)&&e(5)&&k>=(l<=2?632:720))return true; if(e(2)&&e(6)&&k>=(l<=2?591:615))return true;
  for(int a=1;a<=9;a++)for(int c=a+1;c<=9;c++)for(int d=c+1;d<=9;d++)if(!(a==2&&c==7&&d==9)&&e(a)&&e(c)&&e(d))return true;
  return e(2)&&e(6)&&e(10)||e(2)&&e(9)&&e(10)||e(3)&&e(9)&&e(10); }
// теорема Е: первые три свободные ровно 0,a,b
bool teorE(long k,bool c33,int a,int b){ if(k<587)return false; if(a==1&&b>=2&&b<=189)return true; static const int p[][2]={{2,5},{2,7},{3,5},{5,6},{6,7},{7,8},{8,9},{9,10}}; for(auto&x:p)if(x[0]==a&&x[1]==b)return true; return c33&&k>=592&&a==5&&b==7; }
int main(){ long vsego=0,lishn[3]={0},nedo[3]={0},zak=0; for(long k:{587L,591L,592L,600L,607L,615L,631L,632L,700L,719L,720L,2000L})for(int c33=0;c33<2;c33++){ K=k; LL=c33?3:2; SG=c33?3:4;
   auto proba=[&](const vector<int>&t,const vector<int>&nm){ Ur u; u.n=t.size(); set<int> S(t.begin(),t.end()); for(int i=0;i<u.n;i++){u.t[i]=t[i];u.num[i]=nm[i];} bool pravda=teorD(k,LL,S); if(!pravda&&u.n>=3&&nm[2]==2&&nm[1]==1&&t[0]==0)pravda=teorE(k,c33,t[1],t[2]);
     bool r[3]={zapret(u),nachalo(k,LL,u.t,u.n)||pervyeTri(k,LL,SG,u.t,u.num,u.n),nachaloProv(k,LL,u.t,u.n)||pervyeProv(k,LL,SG,u.t,u.num,u.n)}; vsego++; zak+=pravda; for(int j=0;j<3;j++){ if(r[j]&&!pravda){ if(lishn[j]++<5){printf("ЛИШНИЙ запрет %d k=%ld l=%d:",j,k,LL);for(int i=0;i<u.n;i++)printf(" %d/%d",t[i],nm[i]);puts("");} } if(!r[j]&&pravda){ if(nedo[j]++<5&&k==700){printf("не использует %d k=%ld l=%d:",j,k,LL);for(int i=0;i<u.n;i++)printf(" %d/%d",t[i],nm[i]);puts("");} } } };
   for(int m=0;m<1<<11;m++){ vector<int> t{0}; for(int i=0;i<11;i++)if(m>>i&1)t.push_back(i+1); for(int v=0;v<4;v++){ vector<int> nm; for(size_t i=0;i<t.size();i++)nm.push_back(i==0?0:(int)i+(v==1?i>=2:v==2?1:v==3?i>=3:0)); proba(t,nm); } }
   for(int a=1;a<=200;a++)for(int b=a+1;b<=201;b++)for(int v=0;v<3;v++){ proba({0,a,b},{0,1+(v==2),2+(v>=1)}); proba({0,a,b,b+7},{0,1+(v==2),2+(v>=1),4}); } }
 // скопление: первая программа обязана молчать
 SKOP=true; K=700; long sk=0; for(int a=1;a<12;a++)for(int b=a+1;b<30;b++){ Ur u;u.n=3;u.t[0]=0;u.t[1]=a;u.t[2]=b;u.num[0]=0;u.num[1]=1;u.num[2]=2; sk+=zapret(u);} 
 // списки при k=700 словами текста, раздел 6
 printf("проверок %ld, по теоремам закрыто %ld; лишних: razbor_u %ld, nachala.h %ld, вторая запись %ld; не использованы: %ld %ld %ld; в скоплении первая закрыла %ld\n",vsego,zak,lishn[0],lishn[1],lishn[2],nedo[0],nedo[1],nedo[2],sk); }

// Вторая программа разбора случаев porog160.md (порог 160 001, k = 40 000). Написана по тексту черновика, первую программу автор не видел.
// g++ -O3 -march=native -std=c++17 -o razbor2 razbor2.cpp
// ./razbor2 skop l sigma c m A B [H=1000] [UROV=1]    скопления: первая строка с ровно m строками ниже стоит на [A,B]; B = -1: до бесконечности
//                                                     (тогда два прохода: до высоты k и дальше, где вместо sigma стоит 8)
// ./razbor2 osn l sigma c UROV chast chastey nach [m A B]...   основной разбор; тройки m A B: скопления, которые считаются закрытыми.
//                                                     Задачи: открытые наборы из UROV строк, берутся номера i = chast (mod chastey), i >= nach
// ./razbor2 test секунд зерно                         испытание лемм и кода на случайных S, D; PORCHA=1,2,3: испорченные варианты
// Окружение: SROK секунд (55), K, PRYZH=0 обход только по следующей строке (буквально раздел 5), PERIOD=0 без периодов, BMAX вершин на задачу, ZAD печать тяжёлых задач
// Код возврата 0 только если всё закрыто.
/* Прыжок (в черновике его нет). Набор задан строками с ВЕРХНИМИ оценками номеров. Вместо «следующей строки» берём первую строку с отступом >= G,
   G > t_last: она есть, строк между ними не больше G-t_last-1, поэтому номер не больше num_last+G-t_last. Все оценки (R_p и Z_pq) по номерам
   не убывают, так что подставлять верхние оценки номеров можно. G = t_last+1 это обычный шаг. */
// ---- часть 1: постоянные и оценка пары строк ----
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint16_t u16;
const int BESK=65535;            // "бесконечность" в шестнадцатибитных таблицах
const int NM=80;                 // наибольшее число номеров строк
long K=40000; int LL=0,SG=0; double CC=0; int THR=0,HH=1700,LIM=0;
double MRt[400];
void gotov_M(){ // M(R) из леммы H
  static double c[5][400];
  for(int m=0;m<400;m++)c[1][m]=m;
  for(int j=2;j<5;j++)for(int m=0;m<400;m++){double b=c[j-1][m];for(int t=1;t<m;t++)b=min(b,c[j-1][t]+double(m-t)/t);c[j][m]=b;}
  double pred=0;
  for(int R=0;R<400;R++){double w=0;for(int a=0;a<=R;a++){int b=R-a;double z=1e300;
      for(int i=(a?1:0);i<=(a?4:0);i++)for(int j=(b?1:0);j<=(b?4:0);j++)z=min(z,max((c[i][a]+c[j][b])/2,1.5*(i+j)));w=max(w,z);}
    pred=max(pred,w);MRt[R]=pred;} // берём неубывающую оболочку
}
double C0_BOOT = 0.0; int ELEM_PSI = 1;
double Psi0(int d){ // перелив без слагаемого 1,5p
  double A=2+2.0/d,B=2+4.0/d,C=B+2*A-2,w=0;
  if(ELEM_PSI){
    for(int q=1;q<=d;q++){
      double P=1+(d-q)*B;
      double val=(q<d)?(1.5*P+min(P,C*q)+2.5*(d-q)*A+(3.5+A/2-2.0/d)*q):(2.5*P+(3.5+A/2-2.0/d)*q);
      w=max(w,val);
    }
    return w;
  }
  for(int q=1;q<=d;q++){double P=1+(d-q)*B;for(double v:{0.0,min(P,C*q),P})w=max(w,1.5*P+v+2.5*(d-q)*(A-max(0.0,v-C*q)/d)+(4.5+A/2)*q);}
  return w;}
double F_boot(int R,int d,int p){
  double kap=4+10.0/d, Fold=MRt[R]*(2.0*d+p+2)+3*kap*R+3*R;
  const bool bez=!(getenv("STARYE")&&atoi(getenv("STARYE"))); // цена ровно по лемме 11; STARYE=1: ещё и две прежние оценки (для сравнения)
  if(!bez&&(C0_BOOT<=0.0||C0_BOOT>=0.999))return Fold; if(bez)Fold=1e300;
  long s0=(C0_BOOT<=0.0||C0_BOOT>=0.999)?1:max(1L,(long)floor(((1.0-C0_BOOT)*K-1.0)*d/(double)(K+d)));
  double A=2+2.0/d,B=2+4.0/d; int g2=(d%2==0)?2:1;
  double wX=R/(2.0*s0), wY=1.5*min<double>(R,2*s0)/s0, wS=min(1.0,g2*R/(double)s0), wSwD=min(2.0,g2*R/(double)s0);
  double Mb=max({wX,wY,wS});
  double b1=Mb*(2.0*d+p+2)+3.0*kap*R+R;
  double b2=wX*(d*A)+wY*(d*A+p)+wSwD*(d*B+1.0)+R;
  return min({Fold,b1,b2});
}
vector<double> PS;
int Rn(int p,int sg){return p?2*p+sg:LL;}
double Zdal(int q,int sg,double d){return (2.0*q+sg)*(2.0*K/d+1);}        // первая оценка, любое расстояние
double Zt(int p,int q,int d,int sg,int sq=-1){ // sg: для потерь строки p, sq: для потерь строки q и сторон (8, если строка q может стоять выше k-1)
  if(sq<0)sq=sg; double z=Zdal(q,sq,d); if(d>LIM)return z;
  int R=Rn(p,sg); double N0=2.0*K/d,A=2+2.0/d,h=min(N0/2+A+2,N0+1),E=2.0*q+sq-R;
  double ps=PS[d]+1.5*p,F=F_boot(R,d,p);
  static const bool bez3=!(getenv("STARYE")&&atoi(getenv("STARYE")));
  return min({z,E*h+R*(N0+1),bez3?1e18:R*(N0+1)+2*ps+d,R*(double)K/d+2*ps+d+F});}
u16 vverh(double x){return x>=65000?BESK:(u16)ceil(x*(1+1e-12)+1e-7);}
const int TD=2048; // длина строк таблиц
u16 (*ZT)[NM][TD],(*ZV)[NM][TD]; // ZV[p][q][d]: наибольшее по всем расстояниям >= d, включая луч и дальние строки
void gotov_Z(){
  LIM=(int)(107*(4*K+1)/10000); PS.assign(LIM+1,0); for(int d=1;d<=LIM;d++)PS[d]=Psi0(d);
  if(!ZT){ZT=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*NM*NM*TD);ZV=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*NM*NM*TD);}
  for(int p=0;p<NM;p++)for(int q=p+1;q<NM;q++){auto z=ZT[p][q],s=ZV[p][q];z[0]=BESK;for(int d=1;d<TD;d++)z[d]=vverh(Zt(p,q,d,SG));
    // хвост: верхняя строка может стоять и выше k-1, поэтому для неё берём sigma = 8 на всём хвосте (при sq = 8 оценка не меньше, чем при sq = sigma)
    u16 m=TD<=LIM?BESK:vverh(Zdal(q,8,TD));
    for(int d=TD-1;d>=1;d--){m=max(m,vverh(Zt(p,q,d,SG,8)));s[d]=max(m,z[d]);} s[0]=BESK;}
}
// ---- часть 2: поиск противоречия ----
// Факты: f=0,f=1,g=0,g=1,c=0,c=1 с кодами 0..5 (c: столбец свободен). Клетка (X,i): c(X)=f(X-t_i)+g(X+t_i).
const int PO=8192,PD=2*PO;               // места от -PO до PO
struct Kl{int X,i;};
struct Poisk{long zap=0,otkaz=0;} st_p;
double SHIR=1.0;                         // ширина окна поиска в долях верхнего отступа
// Прямой вывод и вывод с предположением: если из f(y)=z следует противоречие, то f(y)=1-z.
struct Dv{
  static const int F=0,G=PD,C=2*PD; // номера переменных: вид+место+PO
  vector<int8_t> val; vector<int> p1,p2; vector<int8_t> ri; vector<int> prich; // prich>=0: причина из списка sp
  struct Sl{vector<Kl> k;vector<int> b;int v=0;int z=0;bool nuzh=false;}; vector<Sl> sp; // вывод с предположением: клетки и опорные факты
  vector<int> tr; const int*t; int n,lo,hi; Kl kf; int cf[3],ncf; long rab=0,predel=0; vector<uint32_t> met; uint32_t em=0;
  Dv():val(3*PD,-1),p1(3*PD),p2(3*PD),ri(3*PD),prich(3*PD,-1),met(3*PD,0){}
  void chisto(){for(int v:tr){val[v]=-1;prich[v]=-1;}tr.clear();sp.clear();}
  bool pol(int v,int z,int i,int a,int b){ if(val[v]>=0)return true; val[v]=z;ri[v]=i;p1[v]=a;p2[v]=b;tr.push_back(v);return true;}
  bool kletka(int X,int i){ if(X<lo||X>hi)return true; int c=C+X+PO,f=F+X-t[i]+PO,g=G+X+t[i]+PO; int vc=val[c],vf=val[f],vg=val[g]; rab++;
    if(vf==1){ if(vg==1){kf={X,i};cf[0]=f;cf[1]=g;ncf=2;return false;} if(vc==0){kf={X,i};cf[0]=f;cf[1]=c;ncf=2;return false;} if(vg<0)pol(g,0,i,f,-1); if(vc<0)pol(c,1,i,f,-1); return true;}
    if(vg==1){ if(vc==0){kf={X,i};cf[0]=g;cf[1]=c;ncf=2;return false;} if(vf<0)pol(f,0,i,g,-1); if(vc<0)pol(c,1,i,g,-1); return true;}
    if(vc==0){ if(vf<0)pol(f,0,i,c,-1); if(vg<0)pol(g,0,i,c,-1); return true;}
    if(vc==1){ if(vf==0){ if(vg==0){kf={X,i};cf[0]=c;cf[1]=f;cf[2]=g;ncf=3;return false;} pol(g,1,i,c,f);} else if(vg==0)pol(f,1,i,c,g); return true;}
    if(vf==0&&vg==0)pol(c,0,i,f,g); return true;}
  bool vyvod(size_t q){ for(;q<tr.size();q++){int v=tr[q]; if(v>=C){int X=v-C-PO;for(int i=0;i<n;i++)if(!kletka(X,i))return false;} else if(v>=G){int z=v-G-PO;for(int i=0;i<n;i++)if(!kletka(z-t[i],i))return false;} else {int y=v-PO;for(int i=0;i<n;i++)if(!kletka(y+t[i],i))return false;}} return true;}
  Kl kl(int v){int i=ri[v];int x=v>=C?v-C-PO:v>=G?v-G-PO-t[i]:v-PO+t[i];return {x,i};}
  // собрать клетки от фактов st до фактов с меткой времени < gran (они идут в b); gran=0: до самых начальных
  void sobrat(vector<int> st,const vector<int>&vr,int gran,Sl&o){ em++; while(!st.empty()){int v=st.back();st.pop_back();if(met[v]==em)continue;met[v]=em; if(vr[v]<gran){o.b.push_back(v);continue;}
      if(prich[v]>=0){sp[prich[v]].nuzh=true;for(auto&x:sp[prich[v]].k)o.k.push_back(x);for(int b:sp[prich[v]].b)st.push_back(b);continue;} if(ri[v]<0)continue; o.k.push_back(kl(v));if(p1[v]>=0)st.push_back(p1[v]);if(p2[v]>=0)st.push_back(p2[v]);}}
  vector<int> vr=vector<int>(3*PD,0);
  void vremya(size_t a){for(size_t i=a;i<tr.size();i++)vr[tr[i]]=i;}
  // true: найдено противоречие, клетки в o
  bool iskat(const int*t_,int n_,const vector<pair<int,int>>&nf,int lo_,int hi_,int probMax,vector<Kl>&otv,int&vid,vector<pair<int,int>>&lem){
    lem.clear();    t=t_;n=n_;lo=lo_;hi=hi_;chisto();otv.clear(); vid=0;
    auto konec=[&](){Sl o;vremya(0);o.k.push_back(kf);sobrat(vector<int>(cf,cf+ncf),vr,0,o); sort(o.k.begin(),o.k.end(),[](const Kl&a,const Kl&b){return a.X!=b.X?a.X<b.X:a.i<b.i;});for(auto&x:o.k)if(otv.empty()||otv.back().X!=x.X||otv.back().i!=x.i)otv.push_back(x);for(auto&x:sp)if(x.nuzh)lem.push_back({(x.v>=G?2:0)+x.z,x.v-(x.v>=G?G:F)-PO});chisto();return true;};
    for(auto&x:nf){int v=(x.first<2?F:x.first<4?G:C)+x.second+PO; pol(v,x.first&1,-1,-1,-1);}
    if(!vyvod(0))return konec(); if(!probMax){chisto();return false;}
    vid=1; int prob=0; bool ch=true; size_t osn=tr.size(); vremya(0);
    while(ch){ch=false; for(size_t w=0;w<tr.size()&&prob<probMax;w++){int v=tr[w]; if(v<C||val[v]!=1)continue; int X=v-C-PO; // свободный столбец: в каждой его клетке либо f, либо g
        for(int i=0;i<n;i++){int f=F+X-t[i]+PO,g=G+X+t[i]+PO; if(X<lo||X>hi||val[f]>=0||val[g]>=0)continue;
          for(int z=1;z>=0;z--){ if(val[f]>=0)break; prob++; osn=tr.size(); val[f]=z;ri[f]=-1;p1[f]=p2[f]=-1;tr.push_back(f); bool ok=vyvod(osn);
            if(ok){for(size_t j=osn;j<tr.size();j++)val[tr[j]]=-1;tr.resize(osn);continue;}
            Sl o; vremya(osn); vr[f]=osn; o.k.push_back(kf); sobrat(vector<int>(cf,cf+ncf),vr,osn,o); // f само без причины
            for(size_t j=osn;j<tr.size();j++)val[tr[j]]=-1;tr.resize(osn); o.v=f;o.z=1-z; sp.push_back(o); val[f]=1-z;ri[f]=-1;prich[f]=sp.size()-1;tr.push_back(f); ch=true;
            if(!vyvod(osn))return konec(); vremya(osn);} } } if(prob>=probMax)break; }
    chisto();return false;}
};
// Проверка вывода отдельным кодом: только клетки k. Каждое промежуточное утверждение lem по порядку: из обратного следует противоречие.
struct Prov{ vector<int> id; vector<uint32_t> ep; uint32_t e=0; vector<array<int,3>> kl; vector<vector<int>> gde; vector<int8_t> v; vector<int> sled; int m=0;
  Prov():id(3*PD),ep(3*PD,0){}
  int nom(int w,int x){int q=w*PD+x+PO;if(ep[q]!=e){ep[q]=e;id[q]=m++;if((int)gde.size()<m)gde.resize(m);gde[m-1].clear();}return id[q];}
  bool stav(int a,int z){if(v[a]>=0)return v[a]==z;v[a]=z;sled.push_back(a);return true;}
  bool goni(size_t q){ static const int S[3][3]={{0,0,0},{1,1,0},{1,0,1}}; // столбец, разность, сумма
    for(;q<sled.size();q++)for(int j:gde[sled[q]]){auto&a=kl[j];int b[3]={0,0,0};for(auto&s:S)if((v[a[0]]<0||v[a[0]]==s[0])&&(v[a[1]]<0||v[a[1]]==s[1])&&(v[a[2]]<0||v[a[2]]==s[2]))for(int i=0;i<3;i++)b[i]|=1<<s[i];
      if(!b[0])return false;for(int i=0;i<3;i++)if(b[i]!=3&&!stav(a[i],b[i]>>1))return false;} return true;}
  bool verno(const vector<Kl>&k,const int*t,const vector<pair<int,int>>&nf,const vector<pair<int,int>>&lem){
    e++;m=0;kl.clear();sled.clear(); for(auto&x:k){array<int,3> a{nom(2,x.X),nom(0,x.X-t[x.i]),nom(1,x.X+t[x.i])};for(int q:a)gde[q].push_back(kl.size());kl.push_back(a);}
    for(auto&x:nf)nom(x.first/2,x.second); for(auto&x:lem)nom(x.first/2,x.second); v.assign(m,-1);
    for(auto&x:nf)if(!stav(nom(x.first/2,x.second),x.first&1))return true; if(!goni(0))return true;
    for(auto&x:lem){int a=nom(x.first/2,x.second);size_t q=sled.size(); if(v[a]>=0){if(v[a]!=(x.first&1))return true;continue;} stav(a,1-(x.first&1)); if(goni(q))return false; for(size_t i=q;i<sled.size();i++)v[sled[i]]=-1;sled.resize(q); stav(a,x.first&1); if(!goni(q))return true;}
    return false;}
};
// ---- часть 3: набор строк, переносы, закрытие ----
struct Ur{
  int n=0; int t[NM],R[NM],num[NM];         // num: верхняя оценка номера строки; строки набора (в скоплении отсчёт от первой строки скопления)
  vector<pair<int,int>> ist;                 // источники: (sigma, верхняя оценка N_sigma)
  const u16*W=nullptr,*MW=nullptr; vector<u16> svoyo,svoyoM; // W[v+VV]: N_{sigma+v}(I) <= N_sigma(I+v)+W[v] при запасе MW[v+VV]; nullptr: шагов нет
  vector<pair<int,int>> ml;                  // (m,r): все отступы по модулю m лежат в {0,r}
  bool mvse=false;                           // пока строк меньше трёх, список модулей не строим
  vector<pair<int,int>> neud;                // пары, для которых цепочки нет даже при широком поиске
};
bool SKOP=false; int BAZA=0;                 // в скоплении строка j имеет номер BAZA+j
u16 Z0[NM][TD],Z0V[NM][TD];                  // скопление: цена пары (строка 0, строка j) при сдвиге c, и для всех сдвигов >= c
int VV=3400; const int ZAP=64;
struct Tab{int m;long A,B;}; vector<Tab> TABL; // закрытые скопления (принимаются как условие)
long vershin=0,kandid=0,medl=0,zak_per=0,zak_cep=0,obnov=0; int glub=0; int hudsh=0; vector<long> poUr(NM,0);
long nezakr=0; vector<string> primery; bool obryv=false; double SROK=55; chrono::steady_clock::time_point T0;
bool TIHO=false; int PORCHA=0; long provereno=0,otkOkno=0; int maxU=0;
double sek(){return chrono::duration<double>(chrono::steady_clock::now()-T0).count();}
string nabor(const Ur&u){string s="{";for(int i=0;i<u.n;i++)s+=(i?",":"")+to_string(u.t[i]);return s+"}";}
void neZakryt(const Ur&u,const string&p){nezakr++;if(primery.size()<12)primery.push_back(nabor(u)+": "+p);}
pair<int,int> NsumM(const Ur&u,int s){
  int b=BESK,bm=BESK;
  for(auto&x:u.ist){int v=s-x.first;int w=v==0?0:(u.W&&abs(v)<=VV?u.W[v+VV]:BESK);
    if(w<BESK){int c=x.second+w,m=v==0?0:u.MW[v+VV];if(c<b||(c==b&&m<bm)){b=c;bm=m;}}}
  return {b,bm};}
int Nsum(const Ur&u,int s){return NsumM(u,s).first;}
void svoya(Ur&u){ if(!u.svoyo.empty()&&u.W==u.svoyo.data())return;
  vector<u16> w(2*VV+1,BESK),mw(2*VV+1,BESK);
  if(u.W){copy(u.W,u.W+2*VV+1,w.begin());copy(u.MW,u.MW+2*VV+1,mw.begin());}else {w[VV]=0;mw[VV]=0;}
  u.svoyo.swap(w);u.svoyoM.swap(mw);u.W=u.svoyo.data();u.MW=u.svoyoM.data();}
int XMAX=8000; // клетки цепочек не дальше этого от x
/* Окно (правило 1, цепочки разностей из porog160.md, лемма 4(3)-(4)).
   Инвариант: для всякого v с W[v+VV] < BESK и любого отрезка I внутри [XMAX+m, 4k-XMAX-m] (где m = MW[v+VV])
   верно N_{sigma+v}(I) <= N_sigma(I+v) + W[v+VV], причём m >= |v|.
   Источники (строка 2*t_a или цепочка) верны на любом I внутри [XMAX, 4k-XMAX] (т.к. t_a <= HH <= XMAX и клетки в [-XMAX, XMAX]).
   Шаг (d, cena, me): перенос (me = MW источника N_{a+b}) или период (me = 0) даёт N_{sigma+d}(I) <= N_sigma(I+d)+cena на I внутри [XMAX+me, 4k-XMAX-me].
   Композиция шага d и пути v': на I сначала шаг d (нужно me), потом путь v' на I+d (нужно m'+|d|), итог nm = max(m'+|d|, me).
   Для леммы 3 на [k, 3k] отрезок I_0 = [k-t_p, 3k-t_p] лежит в [k-HH, 3k], поэтому достаточно m <= UMAX <= k-1-HH-XMAX. */
int UMAX=30000;
bool shag(Ur&u,int d,int cena,int me){ // добавить шаг d с ценой cena и запасом окна me
  if(cena>THR||abs(d)>VV||d==0)return false;
  int md=max(abs(d),me); if(md>UMAX){otkOkno++;return false;}
  if(u.W&&u.W[d+VV]<=cena&&u.MW[d+VV]<=md)return false;
  svoya(u); u16*w=u.svoyo.data(),*mw=u.svoyoM.data(); int M=2*VV+1; bool ch=false;
  if(d>0){for(int i=d;i<M;i++){if(w[i-d]>=BESK)continue;int z=w[i-d]+cena;if(z>THR)continue;int nm=max((int)mw[i-d]+d,me);if(nm>UMAX){otkOkno++;continue;}
      if(z<w[i]||(z==w[i]&&nm<mw[i])){w[i]=(u16)z;mw[i]=(u16)nm;if(nm>maxU)maxU=nm;ch=true;}}}
  else {int e=-d;for(int i=M-1-e;i>=0;i--){if(w[i+e]>=BESK)continue;int z=w[i+e]+cena;if(z>THR)continue;int nm=max((int)mw[i+e]+e,me);if(nm>UMAX){otkOkno++;continue;}
      if(z<w[i]||(z==w[i]&&nm<mw[i])){w[i]=(u16)z;mw[i]=(u16)nm;if(nm>maxU)maxU=nm;ch=true;}}}
  return ch;}
// Переносы из леммы 4(3) до неподвижной точки; true: какая-нибудь пара закрыла набор
bool perenos(Ur&u){ obnov++;
  bool ch=true; int kr=0;
  while(ch&&kr<12){ch=false;kr++;
    for(int b=1;b<u.n;b++)for(int a=0;a<b;a++){auto [N,me]=NsumM(u,u.t[a]+u.t[b]);if(N>=BESK)continue;
      if(2*N+ZT[u.num[a]][u.num[b]][u.t[b]-u.t[a]]<=THR)return true;
      int s=u.t[b]-u.t[a],E=u.R[a]+N; if(PORCHA==1)E=N; // порча: забыта потеря R_a
      bool x=shag(u,-s,E,me); x|=shag(u,s,PORCHA==2?E:E+s,me); if(x)ch=true;}}
  return false;}
vector<vector<int>> DEL;
void modul(const Ur&p,Ur&c){ // список модулей для набора с новой строкой
  int h=c.t[c.n-1]; c.ml.clear(); c.mvse=false;
  if(c.n<3){return;}
  if(c.n==3){ set<int> s; for(int x:{c.t[1],c.t[2],c.t[2]-c.t[1]})for(int m:DEL[x])s.insert(m);
    for(int m:s){int r=0;bool o=true;for(int i=1;i<3;i++){int y=c.t[i]%m;if(y){if(!r)r=y;else if(r!=y)o=false;}}if(o)c.ml.push_back({m,r});} return;}
  for(auto x:p.ml){int y=h%x.first;if(y==0)c.ml.push_back(x);else if(x.second==0)c.ml.push_back({x.first,y});else if(y==x.second)c.ml.push_back(x);}
}
bool mozhet(const Ur&u,int a,int b){if(u.n<3)return false;int d=u.t[b]-u.t[a];if(d&1){bool chet=false;for(auto&m:u.ml)if(m.first==2)chet=true;if(chet)return false;}for(auto&m:u.ml)if(d%m.first)return false;return true;}
// Dijkstra cheapest direct chain (adapted from vyvod.h), always verified by Prov!
struct Dij {
  int B; vector<int> dist, pa, pb, pc, met; vector<char> got; int mk = 0;
  int id(int typ, int zn, int x) const { return ((typ * 2 + zn) * (2 * B + 1)) + x + B; }
  int run(const int* t, int n, const int* R, const vector<pair<int,int>>& nf, int lim, int lo, int hi, vector<Kl>& out) {
    int maxt = t[n - 1];
    B = max(abs(lo), abs(hi)) + maxt + 2;
    if (B > 2500) return -1;
    int M = 6 * (2 * B + 1);
    dist.assign(M, lim); got.assign(M, 0); pa.assign(M, -1); pb.assign(M, -1); pc.assign(M, -1);
    if ((int)met.size() < M) met.assign(M, 0), mk = 0;
    priority_queue<pair<int,int>, vector<pair<int,int>>, greater<pair<int,int>>> pq;
    auto put = [&](int f, int c, int a, int b, int cl) {
      if (!got[f] && c < dist[f] && c < lim) { dist[f] = c; pa[f] = a; pb[f] = b; pc[f] = cl; pq.push({c, f}); }
    };
    for (auto& x : nf) {
      int typ = x.first / 2, zn = x.first & 1, pos = x.second;
      if (abs(pos) > B) return -1;
      put(id(typ, zn, pos), 0, -1, -1, -1);
    }
    int best = lim; bool found = false; vector<Kl> best_kl; int tries = 0;
    while (!pq.empty()) {
      auto [c, f] = pq.top(); pq.pop();
      if (got[f] || c > dist[f]) continue;
      if (c >= best) break;
      got[f] = 1;
      int span = 2 * B + 1, typ = f / (2 * span), zn = (f / span) & 1, x = f % span - B;
      int op = id(typ, 1 - zn, x);
      if (got[op]) {
        mk++; vector<int> stk{f, op}; vector<pair<int,int>> cl;
        while (!stk.empty()) {
          int u = stk.back(); stk.pop_back();
          if (met[u] == mk) continue; met[u] = mk;
          if (pc[u] >= 0) {
            cl.push_back({pc[u] / 128 - B, pc[u] % 128});
            if (pa[u] >= 0) stk.push_back(pa[u]);
            if (pb[u] >= 0) stk.push_back(pb[u]);
          }
        }
        sort(cl.begin(), cl.end()); cl.erase(unique(cl.begin(), cl.end()), cl.end());
        int sumR = 0; for (auto& q : cl) sumR += R[q.second];
        if (sumR < best) {
          best = sumR; found = true;
          best_kl.clear(); for (auto& q : cl) best_kl.push_back({q.first, q.second});
        }
        if (++tries >= 8) break;
        continue;
      }
      for (int i = 0; i < n; i++) {
        int y = t[i], X = (typ == 0) ? x + y : (typ == 1 ? x - y : x);
        if (X < lo || X > hi || X - y < -B || X + y > B) continue;
        int cl = (X + B) * 128 + i;
        int F0 = id(0,0,X-y), F1 = id(0,1,X-y), G0 = id(1,0,X+y), G1 = id(1,1,X+y), S0 = id(2,0,X), S1 = id(2,1,X);
        int r = R[i];
        auto dva = [&](int a, int b, int to) { if (got[a] && got[b]) put(to, max(dist[a], dist[b]) + r, a, b, cl); };
        if (f == F1) { put(S1, c + r, f, -1, cl); put(G0, c + r, f, -1, cl); }
        if (f == G1) { put(S1, c + r, f, -1, cl); put(F0, c + r, f, -1, cl); }
        if (f == S0) { put(F0, c + r, f, -1, cl); put(G0, c + r, f, -1, cl); }
        dva(F0, G0, S0); dva(S1, F0, G1); dva(S1, G0, F1);
      }
    }
    if (!found) return -1;
    out = best_kl;
    return best;
  }
} dij;
int DIJ_THR = 150; long dij_helped = 0, dij_saved = 0;
Dv dvi; Prov prov; int PROB=1000,POPYT=4,HOR=63; long c_kl=0;
int vyvesti(Ur&u,const vector<pair<int,int>>&nf){ // цена вывода противоречия из nf или -1
  static vector<Kl> k, kd; static vector<pair<int,int>> lem, nolem; int vid,si=nf[1].second,W=SHIR*u.t[u.n-1];
  int lo=max(min(0,si)-W,-XMAX),hi=min(max(0,si)+W,XMAX); st_p.zap++;
  if(!dvi.iskat(u.t,u.n,nf,lo,hi,PROB,k,vid,lem)){st_p.otkaz++;return -1;}
  if(!prov.verno(k,u.t,nf,lem)){printf("ОШИБКА: вывод не прошёл проверку, набор %s\n",nabor(u).c_str());exit(9);} provereno++; c_kl+=k.size();
  int c=0;for(auto&x:k)c+=u.R[x.i];
  if(DIJ_THR>0 && c>DIJ_THR && u.n<128){
    int cd=dij.run(u.t,u.n,u.R,nf,c,lo,hi,kd);
    if(cd>=0 && cd<c){
      if(!prov.verno(kd,u.t,nf,nolem)){printf("ОШИБКА: Dij вывод не прошёл проверку!\n");exit(9);}
      dij_helped++; dij_saved+=(c-cd); c=cd;
    }
  }
  if(PORCHA==4)c/=4;return c;}
int cepochka(Ur&u,int a,int b){return vyvesti(u,{{1,0},{3,u.t[a]+u.t[b]}});}
bool zakryt(const Ur&par,Ur&u){ // медленная проверка набора u (новая строка последняя); тройки и пары с N родителя уже проверены
  medl++; int n=u.n; u.ist=par.ist; u.W=par.W; u.MW=par.MW; u.ist.push_back({2*u.t[n-1],u.R[n-1]});
  if(perenos(u)){zak_per++;return true;}
  modul(par,u);
  struct P{int a,b,z;}; static thread_local vector<P> v; v.clear(); vector<P> w;
  for(int b=1;b<n;b++)for(int a=0;a<b;a++){ if(!mozhet(u,a,b))continue; int z=ZT[u.num[a]][u.num[b]][u.t[b]-u.t[a]]; int N=Nsum(u,u.t[a]+u.t[b]); if(N<=3*u.R[a])continue; v.push_back({a,b,z});}
  sort(v.begin(),v.end(),[](const P&x,const P&y){return x.z<y.z;}); vector<P> vv=v;
  bool nov=false; int pop=0;
  for(auto&x:vv){ if(x.z+20>THR||++pop>POPYT)break; int f=cepochka(u,x.a,x.b); if(f<0)continue; if(x.z+2*f<=THR){zak_cep++;return true;} u.ist.push_back({u.t[x.a]+u.t[x.b],f});nov=true;}
  if(nov&&perenos(u)){zak_per++;return true;}
  for(auto&x:vv){ if(x.z+20<=THR)continue; int si=u.t[x.a]+u.t[x.b]; int N=Nsum(u,si); if(N<200)continue; int f=cepochka(u,x.a,x.b); if(f<0||f>=N)continue; u.ist.push_back({si,f}); if(perenos(u)){zak_per++;return true;}}
  return false;}
int MPR=8,DALN=45,DAL2=70; bool PRYZH=true,PERIOD=true; long prygnul=0,periodov=0;
// Для открытого набора: источники от цепочек коротких пар и периоды (лемма 4(4)); true: набор закрылся
bool obogatit(Ur&u){ if(u.n<3||!PERIOD)return false; int n=u.n; bool nov=false; int pop=0; struct P{int a,b,d;}; vector<P> v;
  for(int b=1;b<n;b++)for(int a=0;a<b;a++)if(mozhet(u,a,b)){int N=Nsum(u,u.t[a]+u.t[b]);if(N>8*u.R[n-1])v.push_back({a,b,u.t[b]-u.t[a]});}
  sort(v.begin(),v.end(),[](const P&x,const P&y){return x.d<y.d;});
  for(auto&x:v){ if(++pop>3)break; int f=cepochka(u,x.a,x.b); if(f<0||f>THR)continue; u.ist.push_back({u.t[x.a]+u.t[x.b],f});nov=true;}
  if(nov&&perenos(u))return true;
  long L=1; for(auto&m:u.ml){L=lcm(L,(long)m.first);if(L>300)return false;}
  bool ch=false; for(int zn:{1,-1})for(int j=1;j<=3;j++){int d=zn*(int)L*j; if(abs(d)>VV)break; if(u.W&&u.W[VV+d]<=3*u.R[n-1])break; int f=vyvesti(u,{{1,0},{0,d}}); if(f<0||f>THR)continue;
      if(PORCHA==3)f/=4; if(shag(u,d,f,0)){ch=true;periodov++;} break;}
  return ch&&perenos(u);}
// ---- часть 4: обход ----
int UROV=-1; long nomer=0,NACH=0,chast=0,chastey=1,vzyato=0,pervNe=-1; // деление работы: вершины с UROV строками
// строка на высоте h (или на любой высоте >= h, если luch) с номером из [m1,m2] попадает в закрытые скопления
bool vTabl(int m1,int m2,int h,bool luch=false){ if(SKOP||TABL.empty())return false; for(int m=m1;m<=m2;m++){
    long p=h;bool o=false; for(bool ch=true;ch&&!o;){ch=false;for(auto&x:TABL)if(x.m==m&&x.A<=p&&(x.B<0||x.B>=p)){if(!luch||x.B<0){o=true;break;}p=x.B+1;ch=true;}} // луч можно покрыть несколькими промежутками подряд
    if(!o)return false;}return true;}
// Цена (лучшая тройка с двумя известными строками или строкой 0, сразу для всех h >= g) для строки с номером не больше num
int luchCena(const Ur&u,int num,int g){ int n=u.n,w=INT_MAX; for(int q=0;q<n;q++){int zv=ZV[u.num[q]][num][g-u.t[q]]; if(zv>=THR)continue; if(SKOP)w=min(w,LL+(int)Z0[u.num[q]][u.t[q]]+(int)Z0V[num][g]+zv);
    for(int p=0;p<q;p++)w=min(w,u.R[p]+(int)ZT[u.num[p]][u.num[q]][u.t[q]-u.t[p]]+(int)ZV[u.num[p]][num][g-u.t[p]]+zv);} return w;}
// B[h-lo]: лучшая цена троек и пар с известными N, если на высоте h стоит строка с номером не больше num; h из [lo,KH]
void ceny(const Ur&u,int num,int lo,int KH,u16*B){
  int n=u.n,last=u.t[n-1],Nh=max(0,KH-lo+1); const __m256i ff=_mm256_set1_epi16(-1); for(int i=0;i<Nh;i+=16)_mm256_store_si256((__m256i*)(B+i),ff);
  auto troika=[&](int c,const u16*x,const u16*y){ if(c>THR)return; __m256i cc=_mm256_set1_epi16((short)c); for(int i=0;i<Nh;i+=16){__m256i s=_mm256_adds_epu16(_mm256_adds_epu16(cc,_mm256_loadu_si256((const __m256i*)(x+i))),_mm256_loadu_si256((const __m256i*)(y+i)));_mm256_store_si256((__m256i*)(B+i),_mm256_min_epu16(_mm256_load_si256((__m256i*)(B+i)),s));}};
  for(int q=0;q<n;q++){ const u16*zq=ZT[u.num[q]][num]; if(SKOP)troika(LL+Z0[u.num[q]][u.t[q]],Z0[num]+lo,zq+lo-u.t[q]);
    for(int p=0;p<q;p++)troika(u.R[p]+ZT[u.num[p]][u.num[q]][u.t[q]-u.t[p]],ZT[u.num[p]][num]+lo-u.t[p],zq+lo-u.t[q]);}
  int Rn_=::Rn(num,SG);
  if(u.W){ alignas(64) static u16 N[2*TD+256]; int Nn=KH+last+1; for(int i=0;i<=Nn+16;i+=16)_mm256_store_si256((__m256i*)(N+i),ff);
    for(auto&x:u.ist){ if(x.second>THR)continue; __m256i cc=_mm256_set1_epi16((short)x.second); int i0=max(0,x.first-VV),i1=min(Nn,x.first+VV); const u16*w=u.W+VV-x.first; int i=i0; for(;i+16<=i1+1;i+=16){__m256i s=_mm256_adds_epu16(cc,_mm256_loadu_si256((const __m256i*)(w+i)));_mm256_storeu_si256((__m256i*)(N+i),_mm256_min_epu16(_mm256_loadu_si256((__m256i*)(N+i)),s));} for(;i<=i1;i++)N[i]=min<int>(N[i],min(BESK,x.second+w[i]));}
    for(int p=0;p<n;p++){ const u16*z=ZT[u.num[p]][num]+lo-u.t[p]; const u16*nn=N+lo+u.t[p]; for(int i=0;i<Nh;i+=16){__m256i y=_mm256_loadu_si256((const __m256i*)(nn+i));__m256i s=_mm256_adds_epu16(_mm256_loadu_si256((const __m256i*)(z+i)),_mm256_adds_epu16(y,y));_mm256_store_si256((__m256i*)(B+i),_mm256_min_epu16(_mm256_load_si256((__m256i*)(B+i)),s));}
      for(int i=0;i<Nh;i++){int v=lo+i-u.t[p]; if(v>VV)break; int w=u.W[VV-v]; if(w<BESK){int s=2*(Rn_+w)+z[i]; if(s<B[i])B[i]=s;}}} // источник 2h с ценой R и перенос вниз
  } else for(auto&x:u.ist)for(int p=0;p<n;p++){int h=x.first-u.t[p];if(h>=lo&&h<=KH){int s=2*x.second+ZT[u.num[p]][num][h-u.t[p]];if(s<B[h-lo])B[h-lo]=s;}}
  kandid+=Nh;}
void rebenok(const Ur&u,int h,int num,Ur&c){int n=u.n;c.n=n+1;memcpy(c.t,u.t,n*sizeof(int));memcpy(c.R,u.R,n*sizeof(int));memcpy(c.num,u.num,n*sizeof(int));c.t[n]=h;c.R[n]=::Rn(num,SG);c.num[n]=num;c.svoyo.clear();c.svoyoM.clear();c.W=nullptr;c.MW=nullptr;}
/* Общий шаг ветвления. Q = {y > t_last: y >= G или y = r (mod q)}. Во всяком полном наборе есть строка из Q (строк не меньше 2k, а выше G лежат все места).
   Пусть h первая такая строка. Строки между t_last и h стоят на местах y вне Q. Идём по местам снизу и держим num, верхнюю оценку номера следующей строки:
   если на месте y вне Q строка с номером не больше num уже закрывает набор (тройкой, парой, цепочкой с известными строками, таблицей), то дальше
   считаем y пустым; иначе num растёт на 1. SCHET=0: num растёт на каждом месте вне Q. Значит, номер h не больше num в момент y = h.
   Q = всё: обычный шаг по следующей строке; q = 0: прыжок. Незакрытые h идут в out. false: бросили (их стало limit или h > hmax) либо луч не закрыт (luch=false). */
bool SCHET=true;
struct Pam{vector<int> zak,otk;int last=0; Pam(int l):zak(200,-1),otk(200,INT_MAX),last(l){}}; // наибольший num, при котором место закрыто, и наименьший, при котором нет
bool mesto(const Ur&u,int y,int num,const u16 cena,Pam&pm){ // закрыто ли место y при номере не больше num
  if(cena<=THR){if(cena>hudsh)hudsh=cena;return true;} if(vTabl(u.n,num,y))return true;
  int i=y-pm.last; if(i<200){if(num<=pm.zak[i])return true;if(num>=pm.otk[i])return false;}
  static Ur x; rebenok(u,y,num,x); bool z=zakryt(u,x); if(i<200){if(z)pm.zak[i]=max(pm.zak[i],num);else pm.otk[i]=min(pm.otk[i],num);} return z;}
typedef vector<pair<int,int>> Mesta; // (высота, верхняя оценка номера)
// Свидетели (SVID=число): случайные полные наборы строк. На каждом шаге ветвления проверяем, что подходящий к u набор не потерян: он содержит закрытое место,
// или строку на закрытом луче, или его первая строка из Q попала в out, и всюду настоящий номер не больше оценки. PORCHA=5: num не растёт.
vector<vector<int>> svid; long svPodosh=0,svPlokh=0,svShag=0;
void svideteli(int m){ mt19937 r(777); for(int i=0;i<m;i++){vector<int> t{0};int v=r()%5,q=2+r()%5,a=r()%q;int h=0;while(h<2100){int d=1; if(v==0)d=1+r()%2;else if(v==1)d=1+r()%6;else if(v==2)d=1+r()%40;else if(v==3)d=r()%6?1+r()%3:1+r()%60; h+=d; if(v==4)while(h%q!=0&&h%q!=a)h++; t.push_back(h);}svid.push_back(t);}}
void svProverka(const Ur&u,int q,int r,int G,const Mesta&out,const vector<int>&zak,int yl,int numl){ // zak[y-last-1]: num, при котором место закрыто, 0: не закрыто
  int last=u.t[u.n-1]; svShag++; for(auto&t:svid){bool o=true;int j=0;for(int i=0;i<u.n&&o;i++){while(j<(int)t.size()&&t[j]<u.t[i])j++;o=j<(int)t.size()&&t[j]==u.t[i]&&BAZA+j<=u.num[i];}if(!o)continue; svPodosh++; bool ok=false;
    for(j++;j<(int)t.size();j++){int y=t[j],nn=BAZA+j; if(y>=yl){ok=nn<=numl;break;} int z=zak[y-last-1]; if(z){ok=nn<=z;break;} if(y>=G||(q&&y%q==r)){for(auto&x:out)if(x.first==y)ok=nn<=x.second;break;}}
    if(!ok&&svPlokh++<3)printf("  СВИДЕТЕЛЬ ПОТЕРЯН: набор %s, Q: G=%d %d mod %d\n",nabor(u).c_str(),G,r,q);}}
bool vybor(const Ur&u,int q,int r,int G,Mesta&out,size_t limit,bool&luch,int hmax,Pam&pm){
  int n=u.n,last=u.t[n-1],num=u.num[n-1]+1; out.clear(); luch=true; if(n>=NM-1){luch=false;return false;}
  if(num<NM&&luchCena(u,num,HH+1)>THR&&!vTabl(n,num,HH+1,true)){luch=false;if(limit!=SIZE_MAX)return false;} // луч не закроется ни при каком y: для проб это сразу отказ
  alignas(64) static u16 B[TD+64]; int Bn=-1,Bl=0,Bh=-1; static vector<int> zk; zk.clear(); auto da=[&](int y){if(!svid.empty())svProverka(u,q,r,G,out,zk,y,num);return true;};
  for(int y=last+1;;y++){ if(!svid.empty())zk.push_back(0); if(num>=NM){luch=false;return false;}
    if((y-last)%8==1||y==G||y>HH){ // луч: первая строка не ниже y есть, и её номер не больше num
     int w=luchCena(u,num,y); if(w<=THR){hudsh=max(hudsh,w);return da(y);} if(vTabl(n,num,y,true))return da(y);}
    if(y>HH){luch=false;return false;}
    if(Bn!=num||y>Bh){Bn=num;Bl=y;Bh=min(HH,y+63);ceny(u,num,Bl,Bh,B);}
    bool vQ=y>=G||(q&&y%q==r); if(!vQ){if(!SCHET||!mesto(u,y,num,B[y-Bl],pm)){if(PORCHA!=5)num++;}else if(!svid.empty())zk.back()=num;continue;}
    if(mesto(u,y,num,B[y-Bl],pm)){if(!svid.empty())zk.back()=num;continue;} if(out.size()+1>=limit||y>hmax)return false; out.push_back({y,num}); }}
// Закрыть набор u, разобрав не больше bud вершин. true: закрыт. false: не хватило bud (или времени) либо набор не закрывается.
long prob_n=0,upor=0; bool tupik=false; // tupik: встретился набор, у которого не закрыт луч h > HH и другие ветвления не помогли
int NVAR=2; int PORR[NM]; // PORR[p]: с какого расстояния пара (p,q) закрывает набор, если N мало (400: никогда); только для выбора ветвления
bool KLASS=true; double KAP=2; // KAP: сколько вершин в среднем разрешено на один незакрытый набор пробного ветвления
bool reshit(Ur&u,long&bud,bool pr=false){ // pr: мы внутри пробы, далёкие незакрытые места считаем неудачей пробы
  if(obryv||--bud<0)return false;
  vershin++; poUr[u.n]++; glub=max(glub,u.n); if((vershin&7)==0&&sek()>SROK){obryv=true;return false;}
  if(obogatit(u)){zak_per++;return true;}
  int n=u.n,last=u.t[n-1]; Pam pm(last); Mesta v,w; bool luch,l1; bool pol=vybor(u,0,0,last+1,v,SIZE_MAX,l1,pr?last+DAL2:INT_MAX,pm); if(!pol&&l1)return false; if(l1&&v.empty())return true;
  auto razobrat=[&](const Mesta&m,long&b,bool p){for(auto&x:m){Ur c;rebenok(u,x.first,x.second,c);if(zakryt(u,c))continue;if(!reshit(c,b,p))return false;}return true;};
  if(PRYZH&&vybor(u,0,0,INT_MAX,w,1,luch,INT_MAX,pm)&&luch){upor++;return true;} // до упора: Q пусто, ждём, пока закроется луч
  if(PRYZH){ int verh=v.empty()?last:v.back().first,hm=verh+DALN; size_t vs=l1?v.size():SIZE_MAX; vector<Mesta> va; size_t luchshe=vs;
    auto prob=[&](int q,int r,int G,size_t lim){ if(!vybor(u,q,r,G,w,lim,luch,hm,pm)||!luch)return false; va.push_back(w);return true;};
    // прыжки: G сразу над незакрытым местом, сверху вниз
    int pop=0; for(int i=(int)v.size()-1;i>=0||pop==0;i--){int G=i>=0?v[i].first+1:last+2; if(luchshe<=1||++pop>MPR)break; if(prob(0,0,G,luchshe)){luchshe=va.back().size();if(!luchshe){prygnul++;return true;}} if(i<0)break;}
    // классы по модулю 2, 3, 4: первая строка класса r, остальные места ниже G только увеличивают номер
    if(KLASS)for(int q=2;q<=4;q++)for(int r=0;r<q;r++){int c=0,G=last+2;for(auto&y:v){if(y.first%q==r)c++;else G=max(G,y.first+1);} if(!c||c==(int)v.size())continue; if(prob(q,r,G,l1?2*vs+10:vs)&&va.back().empty()){prygnul++;return true;}}
    auto vesa=[&](const Mesta&a){long c=0;for(auto&y:a)c+=PORR[y.second];return c;}; stable_sort(va.begin(),va.end(),[&](const Mesta&a,const Mesta&b){return vesa(a)<vesa(b);}); if((int)va.size()>NVAR)va.resize(NVAR);
    for(auto&x:va){ prob_n++; long b=min<long>(bud/2,(long)(KAP*x.size())+3),b0=b; bool ok=razobrat(x,b,true); bud-=b0-max(b,0L); if(ok){prygnul++;return true;} if(obryv||bud<=0)return false; } }
  if(!l1){tupik=true;return false;}
  return razobrat(v,bud,pr);}
// Верхний обход: обычное ветвление до UROV строк, дальше reshit с удвоением запаса; набор, который не поддался, дробим по следующей строке.
long BMAX=1<<20,ZAP1=1024,ONLY3=-1,nom3=0; // ZAP1: запас вершин на кусок промежутка, после которого кусок делится
bool vershina(Ur&u){
  if(ONLY3>=0&&u.n==3&&UROV>3){ long j=nom3++; if(j!=ONLY3)return true; printf("ONLY3=%ld: вход в %s\n",ONLY3,nabor(u).c_str()); }
  if(u.n<UROV){ vershin++; poUr[u.n]++; if(obogatit(u))return true; Mesta v; bool l1; Pam pm(u.t[u.n-1]); vybor(u,0,0,u.t[u.n-1]+1,v,SIZE_MAX,l1,INT_MAX,pm); if(!l1)neZakryt(u,"не закрыто h > "+to_string(HH)+" (номер строки "+to_string(u.num[u.n-1]+1)+")"); bool ok=l1; for(auto&x:v){Ur c;rebenok(u,x.first,x.second,c);if(!zakryt(u,c))ok&=vershina(c);} return ok; }
  long i=nomer++; if(i<NACH||i%chastey!=chast)return true; if(obryv||sek()>SROK){obryv=true;if(pervNe<0)pervNe=i;return false;} vzyato++;
  long v0=vershin; double t0=sek(); bool ok=false; tupik=false;
  KAP=2; for(long B=64;B<=BMAX;B*=4,KAP*=2){Ur c=u;if(c.svoyo.size()){c.W=c.svoyo.data();c.MW=c.svoyoM.data();}long b=B;if((ok=reshit(c,b))||obryv)break; }
  if(getenv("ZAD")&&(vershin-v0>atol(getenv("ZAD"))||!ok))printf("  задача %ld %s: %s, вершин %ld, %.2f с\n",i,nabor(u).c_str(),ok?"закрыта":"НЕТ",vershin-v0,sek()-t0);
  if(!ok){if(obryv){if(pervNe<0)pervNe=i;}else neZakryt(u,string("не хватило запаса вершин")+(tupik?"; встречался незакрытый луч h > "+to_string(HH):""));}
  return ok;}
void podgotov(){ gotov_M(); gotov_Z(); THR=(int)floor(CC*K-1e-6); if(THR>60000){printf("порог не помещается\n");exit(2);} for(int p=0;p<NM;p++){PORR[p]=400;for(int d=1;d<400;d++)if(ZT[p][min(p+15,NM-1)][d]+100<=THR){PORR[p]=d;break;}} XMAX=min(8000,3*HH+1);UMAX=min<long>(30000,K-1-HH-XMAX); if(UMAX<0){printf("окно не помещается\n");exit(2);} DEL.assign(TD*2,{});for(int m=2;m<TD*2;m++)for(int x=m;x<TD*2;x+=m)DEL[x].push_back(m); VV=2*HH; if(getenv("VV"))VV=atoi(getenv("VV"));if(getenv("PRYZH"))PRYZH=atoi(getenv("PRYZH"));if(getenv("ZAP1"))ZAP1=atol(getenv("ZAP1"));if(getenv("NVAR"))NVAR=atoi(getenv("NVAR"));if(getenv("KLASS"))KLASS=atoi(getenv("KLASS"));if(getenv("SCHET"))SCHET=atoi(getenv("SCHET"));if(getenv("PERIOD"))PERIOD=atoi(getenv("PERIOD"));if(getenv("MPR"))MPR=atoi(getenv("MPR"));if(getenv("DALN"))DALN=atoi(getenv("DALN"));if(getenv("DAL2"))DAL2=atoi(getenv("DAL2"));if(getenv("BMAX"))BMAX=atol(getenv("BMAX"));if(getenv("HOR"))HOR=atoi(getenv("HOR"));if(getenv("PROB"))PROB=atoi(getenv("PROB"));if(getenv("ONLY3"))ONLY3=atol(getenv("ONLY3")); }
void sbros(){vershin=kandid=medl=zak_per=zak_cep=obnov=0;glub=hudsh=0;fill(poUr.begin(),poUr.end(),0);nezakr=0;primery.clear();nomer=vzyato=nom3=0;pervNe=-1;prygnul=periodov=prob_n=upor=0;st_p=Poisk();provereno=otkOkno=0;maxU=0;}
int itog(const string&nm){ double s=sek(); bool ok=!obryv&&!nezakr; printf("НАСТРОЙКИ: k=%ld, l=%d, sigma=%d, c=%.4f, c0=%.4f, H=%d, z=%d, u до %d, DIJ=%d, часть %ld из %ld, порча %d\n",(long)K,LL,SG,CC,C0_BOOT,HH,XMAX,UMAX,DIJ_THR,chast,chastey,PORCHA);
  printf("%s: %s; вершин %ld, проверено h %ld, медленных %ld (переносом %ld, цепочкой %ld), поисков %ld (без успеха %ld), закрыто до упора %ld, других удачных ветвлений %ld, периодов %ld, глубина %d строк, худшая цена троек %.5f, %.1f с, %.0f вершин/с\n",nm.c_str(),ok?(vzyato<nomer?"ЗАКРЫТА ТОЛЬКО ВЗЯТАЯ ЧАСТЬ ЗАДАЧ":"ЗАКРЫТО"):obryv?"ОБОРВАНО ПО ВРЕМЕНИ, НЕ ДОКАЗАНО":"НЕ ЗАКРЫТО",vershin,kandid,medl,zak_per,zak_cep,st_p.zap,st_p.otkaz,upor,prygnul,periodov,glub,hudsh/(double)K,s,vershin/s);
  printf("  вершин по числу строк:");for(int i=1;i<NM;i++)if(poUr[i])printf(" %d:%ld",i,poUr[i]);puts("");
  if(!svid.empty())printf("  свидетели: шагов ветвления %ld, проверок %ld, потеряно %ld\n",svShag,svPodosh,svPlokh);
  printf("  выводов проверено %ld, наибольшее u %d, шагов отброшено из-за окна %ld\n",provereno,maxU,otkOkno);
  if(nezakr){printf("  НЕЗАКРЫТЫХ наборов %ld, примеры:\n",nezakr);for(auto&x:primery)printf("    %s\n",x.c_str());}
  return ok?0:1;}
// ---- часть 5: проверка лемм на настоящих S, D, A ----
// Прямая бесконечная, S и D конечны; R_i, N_sigma, m_A считаются прямо. A: любые столбцы, накрытые на всех строках набора.
struct Mir{ int L; vector<char> f,g,a; int n; int t[NM]; vector<int> R; static const int O=3000;
  int F(int y)const{y+=O;return y>=0&&y<(int)f.size()?f[y]:0;} int G(int y)const{y+=O;return y>=0&&y<(int)g.size()?g[y]:0;} int A(int y)const{y+=O;return y>=0&&y<(int)a.size()?a[y]:0;}
  long N(int s)const{long c=0;for(int x=-O;x<L+O;x++)c+=F(x)&&G(x+s);return c;}
  void schet(mt19937&r,int vybros){ a.assign(L+2*O,0);for(int X=-O;X<L+O;X++){bool o=true;for(int i=0;i<n&&o;i++)o=F(X-t[i])||G(X+t[i]);a[X+O]=o&&(vybros==0||(int)(r()%1000)>=vybros);}
    R.assign(n,0);for(int i=0;i<n;i++)for(int X=-O;X<L+O;X++)R[i]+=F(X-t[i])+G(X+t[i])-A(X);}
};
void sluchMir(Mir&w,mt19937&r){ bool mal=r()%2; w.L=mal?8+r()%30:200+r()%800; w.f.assign(w.L+2*Mir::O,0);w.g=w.f; int x=0; // куски со своим узором: все f, все g, узор по модулю m, шум
  while(x<w.L){int d=mal?3+r()%30:20+r()%300,v=r()%6,m=2+r()%6,sd=r()%m,sd2=r()%m;for(int j=x;j<min(w.L,x+d);j++){int p=0,q=0;if(v==0)p=1;else if(v==1)q=1;else if(v<=4){p=(j%m==sd);q=(j%m==sd2);if(v==4){p=!p;}}else{p=r()%2;q=r()%2;}w.f[j+Mir::O]=p;w.g[j+Mir::O]=q;}x+=d;}
  int sh=r()%4?r()%6:0;for(int i=0;i<sh;i++){int j=r()%w.L+Mir::O;if(r()&1)w.f[j]^=1;else w.g[j]^=1;}}
int test(int sekund,int zerno){ T0=chrono::steady_clock::now(); mt19937 r(zerno); K=40000; LL=4;SG=4;CC=0.6; podgotov(); VV=400; const int BOLSH=50000; THR=BOLSH;
  // цены пар делаем бесконечными, чтобы набор никогда не закрывался и были посчитаны все N
  for(int p=0;p<NM;p++)for(int q=0;q<NM;q++)for(int d=0;d<TD;d++)ZT[p][q][d]=BESK; HH=200;
  long mirov=0,srav=0,nar=0,konech=0,l3=0,l3n=0,l3p1=0,l3p2=0; vector<double> tes;
  while(sek()<sekund){ Mir w; sluchMir(w,r); Ur u; u.n=3+r()%4; set<int> s{0}; int mx=6+r()%30; while((int)s.size()<u.n)s.insert(1+r()%mx); int i=0;for(int x:s){u.t[i]=x;u.num[i]=i;i++;}
    w.n=u.n;copy(u.t,u.t+u.n,w.t);w.schet(r,r()%3?0:r()%30); long mA=0;for(char c:w.a)mA+=c; if(mA<2)continue; for(int i=0;i<u.n;i++)u.R[i]=w.R[i];
    mirov++; Ur par; par.n=1;par.t[0]=0;par.R[0]=u.R[0];par.num[0]=0;par.ist={{0,u.R[0]}}; for(int j=1;j<u.n;j++){Ur c;c.n=j+1;memcpy(c.t,u.t,sizeof c.t);memcpy(c.R,u.R,sizeof c.R);memcpy(c.num,u.num,sizeof c.num); if(zakryt(par,c)){printf("закрылся?\n");return 1;} obogatit(c); if(c.W&&c.svoyo.empty())svoya(c); par=c; if(par.svoyo.size()){par.W=par.svoyo.data();par.MW=par.svoyoM.data();} else {par.W=nullptr;par.MW=nullptr;}}
    for(int q=0;q<=2*u.t[u.n-1]+40;q++){int b=Nsum(par,q);if(b>=BESK)continue; konech++; long N=w.N(q); srav++; if(N>b){ if(nar<3)printf("  нарушение: набор %s sigma=%d N=%ld оценка %d\n",nabor(u).c_str(),q,N,b); nar++;} if(N==b&&N>0)tes.push_back(1);}
    // лемма 3 с настоящими N и числом мест G != 0
    for(int q=1;q<u.n;q++)for(int p=0;p<q;p++){long z=0;for(int X=-Mir::O;X<w.L+Mir::O;X++)if(w.A(X))z+=w.G(X+u.t[q])!=w.F(X-u.t[p]);long N=w.N(u.t[p]+u.t[q]);l3++;l3n+=mA>2*N+z;l3p1+=mA>N+z;l3p2+=mA>2*N;}}
  printf("порча %d: накрытий %ld, сравнений N с оценкой программы %ld (равенств %zu), нарушений %ld; лемма 3 (без R_p): пар %ld, нарушений %ld, без множителя 2: %ld, без Z: %ld\n",PORCHA,mirov,srav,tes.size(),nar,l3,l3n,l3p1,l3p2);
  // направленный поиск: меняем S и D по одной точке, стараясь поднять N_sigma выше оценки программы (и m_A выше цены пары без R_p и с R_p)
  { long shagov=0; int luch=-BESK,l3a=-BESK,l3b=-BESK; long vyshe=0; double t0=sek();
    while(sek()<t0+sekund){ Mir w; int L=6+r()%14; w.L=L; w.f.assign(L+2*Mir::O,0);w.g=w.f; Ur b;b.n=3+r()%2;set<int> st{0};int mx=2+r()%6;while((int)st.size()<b.n)st.insert(1+r()%(mx+b.n));int i=0;for(int x:st){b.t[i]=x;b.num[i]=i;i++;} w.n=b.n;copy(b.t,b.t+b.n,w.t);
      bool rez3=r()%3==0; int pr=-BESK; for(int j=0;j<L;j++){w.f[j+Mir::O]=r()&1;w.g[j+Mir::O]=r()&1;}
      for(int it=0;it<400;it++){ int k=1+r()%2,mesta[2];bool ff[2];for(int q=0;q<k;q++){mesta[q]=r()%L+Mir::O;ff[q]=r()&1;auto&z=ff[q]?w.f[mesta[q]]:w.g[mesta[q]];z^=1;}
        // короткий счёт: всё лежит в [-40, L+40]
        w.a.assign(L+2*Mir::O,0);w.R.assign(w.n,0);int mA=0;for(int X=-40;X<L+40;X++){bool o=true;for(int i=0;i<w.n&&o;i++)o=w.F(X-w.t[i])||w.G(X+w.t[i]);w.a[X+Mir::O]=o;mA+=o;for(int i=0;i<w.n;i++)w.R[i]+=w.F(X-w.t[i])+w.G(X+w.t[i])-o;}
        auto Nk=[&](int q){int c=0;for(int x=0;x<L;x++)c+=w.F(x)&&w.G(x+q);return c;}; int z=-BESK; shagov++;
        if(rez3){for(int q=1;q<w.n;q++)for(int p=0;p<q;p++){int e=0;for(int X=-40;X<L+40;X++)if(w.A(X))e+=w.G(X+w.t[q])!=w.F(X-w.t[p]);int d=mA-2*Nk(w.t[p]+w.t[q])-e;if(mA<3)continue;z=max(z,d);l3b=max(l3b,d);l3a=max(l3a,mA-Nk(w.t[p]+w.t[q])-e);}}
        else { for(int i=0;i<w.n;i++)b.R[i]=w.R[i]; Ur par; par.n=1;par.t[0]=0;par.R[0]=b.R[0];par.num[0]=0;par.ist={{0,b.R[0]}}; for(int j=1;j<b.n;j++){Ur c;c.n=j+1;memcpy(c.t,b.t,sizeof c.t);memcpy(c.R,b.R,sizeof c.R);memcpy(c.num,b.num,sizeof c.num);zakryt(par,c);obogatit(c);if(c.W&&c.svoyo.empty())svoya(c);par=c;if(par.svoyo.size()){par.W=par.svoyo.data();par.MW=par.svoyoM.data();}else {par.W=nullptr;par.MW=nullptr;}}
          for(int q=-6;q<=L;q++){int o=Nsum(par,q);if(o<BESK){bool ist=false;for(auto&y:par.ist)ist|=y.first==q;int N=Nk(q);if(N>0&&!ist)z=max(z,N-o);if(N>o)vyshe++;}} if(z>luch)luch=z; }
        if(z>=pr)pr=z;else for(int q=0;q<k;q++){auto&y=ff[q]?w.f[mesta[q]]:w.g[mesta[q]];y^=1;} } }
    printf("направленный поиск: шагов %ld; наибольшее N - оценка = %d (кроме прямых источников; превышений вообще %ld); лемма 3: наибольшее m_A - цена = %d, без множителя 2 = %d\n",shagov,luch,vyshe,l3b,l3a); if(luch>0||vyshe||l3b>0)nar++; }
  // цепочки по отдельности: выбрасываем по одной клетке и строим накрытие, где на остальных потерь нет
  VV=2*HH; long cep=0,kletok=0,poym=0,neud=0,pr=0,prl=0; PORCHA=0;
  for(int it=0;it<3000;it++){ Ur u;u.n=4+r()%4;set<int> s{0};while((int)s.size()<u.n)s.insert(1+r()%40);int i=0;for(int x:s){u.t[i]=x;u.R[i]=5+i;i++;}
    int a=r()%u.n,b=r()%u.n;if(a>=b)continue; bool per=r()%2; int d=u.t[a]+u.t[b]; vector<pair<int,int>> nf{{1,0},{per?0:3,per?2*(u.t[b]-u.t[a]):d}},lem; vector<Kl> k;int vid; bool lozh=!per&&it%3==0; if(lozh)nf.push_back({5,u.t[a]}); // ложный вариант: столбец t_a заранее свободен
    if(!dvi.iskat(u.t,u.n,nf,-200,400,1000,k,vid,lem))continue; if(!prov.verno(k,u.t,nf,lem)){printf("вывод неверен\n");return 1;}
    if(lozh)nf.pop_back();
    // точное сокращение: клетка нужна, если без неё есть модель
    auto model=[&](const vector<Kl>&k,map<pair<int,int>,int>&m){map<pair<int,int>,int> id;vector<pair<int,int>> im;auto I=[&](int w,int x){auto q=id.find({w,x});if(q!=id.end())return q->second;int z=im.size();im.push_back({w,x});return id[{w,x}]=z;};vector<array<int,3>> e;for(auto&x:k)e.push_back({I(2,x.X),I(0,x.X-u.t[x.i]),I(1,x.X+u.t[x.i])});vector<int> v(id.size()+4,-1);for(auto&x:nf){int z=I(x.first/2,x.second);v[z]=x.first&1;}
      static const int S[3][3]={{0,0,0},{1,1,0},{1,0,1}};long sh=0;function<int(vector<int>&)> f=[&](vector<int>&v)->int{if(++sh>3000)return -1;bool ch=true;while(ch){ch=false;for(auto&a:e){int m[3]={-1,-1,-1};bool any=false;for(auto&s:S){bool o=true;for(int j=0;j<3;j++)if(v[a[j]]>=0&&v[a[j]]!=s[j])o=false;if(!o)continue;for(int j=0;j<3;j++)m[j]=!any?s[j]:(m[j]==s[j]?m[j]:2);any=true;}if(!any)return 0;for(int j=0;j<3;j++)if(v[a[j]]<0&&m[j]<2){v[a[j]]=m[j];ch=true;}}}
          for(auto&a:e)if(v[a[1]]<0){for(int z=0;z<2;z++){auto w=v;w[a[1]]=z;int q=f(w);if(q){if(q>0)v=w;return q;}}return 0;}return 1;};
      int q=f(v);if(q==1)for(size_t i=0;i<im.size();i++)if(v[i]>=0)m[im[i]]=v[i];return q;};
    auto nakr=[&](const vector<Kl>&k,map<pair<int,int>,int> m){ // достроить до S, D, A; true: набор клеток k без потерь при x=0 и A накрыт на всех строках
      vector<int> cc;for(auto&x:m)if(x.first.first==2&&x.second)cc.push_back(x.first.second);for(int X:cc)for(int i=0;i<u.n;i++){auto F=make_pair(0,X-u.t[i]),G=make_pair(1,X+u.t[i]);if((m.count(F)&&m[F])||(m.count(G)&&m[G]))continue;if(!m.count(F))m[F]=1;else if(!m.count(G))m[G]=1;else return false;}
      auto V=[&](int w,int x){auto q=m.find({w,x});return q==m.end()?0:q->second;};for(auto&x:k)if(V(0,x.X-u.t[x.i])+V(1,x.X+u.t[x.i])!=V(2,x.X))return false;for(auto&x:nf)if(V(x.first/2,x.second)!=(x.first&1))return false;return true;};
    map<pair<int,int>,int> m; if(lozh){pr++;if(model(k,m)==1&&nakr(k,m))prl++;continue;}
    bool dolgo=false;for(size_t i=0;i<k.size();){auto z=k;z.erase(z.begin()+i);m.clear();int q=model(z,m);if(q<0){dolgo=true;break;}if(q==0)k=z;else i++;} if(dolgo)continue; m.clear();if(model(k,m)!=0){printf("ОШИБКА: верная цепочка имеет модель\n");return 1;}
    cep++;for(size_t i=0;i<k.size();i++){auto z=k;z.erase(z.begin()+i);m.clear();kletok++;if(model(z,m)==1&&nakr(z,m))poym++;else neud++;}}
  printf("цепочки и периоды: %ld, полный перебор модели не нашёл ни у одной; порч (выброшена клетка) %ld, поймано настоящим накрытием %ld, не удалось достроить %ld; ложное «столбец свободен заранее»: %ld цепочек, опровергнуто %ld\n",cep,kletok,poym,neud,pr,prl);
  return nar||l3n?1:0;}
// Перенос (лемма 4(3)) на отрезке [0,W]: потери считаются только на нём, за краями f и g любые. Окно I такое, что все клетки внутри.
void testPerenos(long raz,int zerno){ mt19937 r(zerno); long n1=0,b1=0,b1p=0,b1q=0,n2=0,b2=0,b2p=0,b2s=0,ts1=0,ts2=0,tz1=0;
  for(long it=0;it<raz;it++){ int W=8+r()%20,n=2+r()%2,t[3]={0,0,0};for(int i=1;i<n;i++)t[i]=t[i-1]+1+r()%4; const int O=20; char f[80]={0},g[80]={0}; // место y хранится в y+O
    int v=r()%4,m=1+r()%4,sd=r()%m,sd2=r()%m; for(int y=0;y<W+2*O;y++){ if(v==0){f[y]=r()&1;g[y]=r()&1;}else{f[y]=v==1?(y%m==sd):v==2;g[y]=v==1?(y%m==sd2):v==3;} } int sh=r()%5;for(int j=0;j<sh;j++){int y=O-4+r()%(W+8);if(r()&1)f[y]^=1;else g[y]^=1;} if(r()%3==0){int y=r()%(W+2*O);for(int j=y;j<W+2*O;j++)g[j]=r()%8==0;} if(r()%3==0){int y=r()%(W+2*O);for(int j=0;j<y;j++)g[j]=0;}
    int R[3]={0,0,0};char a[40];for(int X=0;X<=W;X++){bool o=true;for(int i=0;i<n;i++)o&=f[X-t[i]+O]||g[X+t[i]+O];a[X]=o;for(int i=0;i<n;i++)R[i]+=f[X-t[i]+O]+g[X+t[i]+O]-o;}
    int q=1+r()%(n-1),p=r()%q,s=t[q]-t[p],si=(int)(r()%14)-3;
    auto Nn=[&](int sig,int x1,int x2){int c=0;for(int x=x1;x<=x2;x++){if(x+O<0||x+O>=W+2*O||x+sig+O<0||x+sig+O>=W+2*O)return -1;c+=f[x+O]&&g[x+sig+O];}return c;};
    int x1=r()%6-2,x2=x1+r()%W; int spq=t[p]+t[q];
    { int c1=x1+si-s-t[p],c2=x2+si-s-t[p]; if(c1>=0&&c2<=W){int A=Nn(si-s,x1,x2),B=Nn(si,x1,x2),C=Nn(spq,x1+si-s-spq,x2+si-s-spq);if(A>=0&&B>=0&&C>=0){n1++;b1+=A>B+R[p]+C;b1p+=A>B+C;b1q+=A>B+R[p];int D=Nn(spq,x1,x2),E=Nn(si,x1-s,x2-s),E2=Nn(si,x1+s,x2+s);if(D>=0)ts1+=A>B+R[p]+D;if(D>=0&&E>=0&&E2>=0)tz1+=A>max(E,E2)+R[p]+D;}} }
    { int c1=x1+si-t[p],c2=x2+si+s-t[p]; if(c1>=0&&c2<=W){int A=Nn(si+s,x1,x2),B=Nn(si,x1,x2),C=Nn(spq,x1+si-spq,x2+si+s-spq);if(A>=0&&B>=0&&C>=0){n2++;b2+=A>B+s+R[p]+C;b2p+=A>B+s+C;b2s+=A>B+R[p]+C;int D=Nn(spq,x1,x2);if(D>=0)ts2+=A>B+s+R[p]+D;}} } }
  printf("перенос вниз: случаев %ld, нарушений %ld; без R_p %ld, без N_{p+q} %ld\nперенос вверх: случаев %ld, нарушений %ld; без R_p %ld, без s %ld\n",n1,b1,b1p,b1q,n2,b2,b2p,b2s); printf("  если N_{p+q} брать на том же отрезке x: вниз нарушений %ld, вверх %ld; если ещё и N_sigma на отрезке, сдвинутом на s: %ld\n",ts1,ts2,tz1);
  if(b1||b2)printf("ОШИБКА: лемма о переносе нарушена\n");}
// Учёт окна в самом коде: f и g за краями любые, потери считаются только на [x1-U,x2+U], N только по x из [x1,x2]. Если нужный запас не больше U, оценка обязана быть верна.
int testOkno(int sekund,int zerno){ mt19937 r(zerno); T0=chrono::steady_clock::now(); K=40000;LL=4;SG=4;CC=0.6;podgotov();VV=400;THR=50000;for(int p=0;p<NM;p++)for(int q=0;q<NM;q++)for(int d=0;d<TD;d++)ZT[p][q][d]=BESK; HH=200;
  long pr=0,nar=0,vne=0,vnar=0,per=0; const int O=1200; vector<char> f(2*O),g(2*O);
  while(sek()<sekund){ int m=2+r()%5; bool sl=r()%2; // внутри узор по модулю m (два класса) с редким шумом, снаружи другой узор или шум
    Ur u;u.n=3+r()%3;set<int> st{0};int a=1+r()%(m-1);while((int)st.size()<u.n){int h=1+r()%24;if(sl||h%m==0||h%m==a)st.insert(h);}int i=0;for(int x:st){u.t[i]=x;u.num[i]=i;i++;} int T=u.t[u.n-1];
    int x1=0,x2=20+r()%200,U=r()%4?r()%700:r()%60,c0=r()%m,vid=r()%3; int kr=r()%80; // узор: f на классе c0, g на классе c0+a: клетки без потерь
    for(int y=-O;y<O;y++){bool vn=y>=x1-kr&&y<=x2+kr;int z=((y-c0)%m+m)%m;char F,G;if(vn){F=vid==0?z==0:vid==1;G=vid==0?z==a:0;}else{int w=r()%3;F=w==0;G=w==1;if(r()%5==0)F=G=1;}if(vn&&r()%60==0)F^=1;if(vn&&r()%60==0)G^=1;f[y+O]=F;g[y+O]=G;}
    int l=x1-U,h=x2+U; bool pl=false; for(i=0;i<u.n;i++)u.R[i]=0; for(int X=l;X<=h;X++){bool o=true;for(i=0;i<u.n;i++)o&=f[X-u.t[i]+O]||g[X+u.t[i]+O];for(i=0;i<u.n;i++)u.R[i]+=f[X-u.t[i]+O]+g[X+u.t[i]+O]-o;} (void)pl;
    int svX=XMAX; XMAX=max(3*T+2,2*T+20);
    long p0=periodov;
    Ur par;par.n=1;par.t[0]=0;par.R[0]=u.R[0];par.num[0]=0;par.ist={{0,u.R[0]}};for(int j=1;j<u.n;j++){Ur c;c.n=j+1;memcpy(c.t,u.t,sizeof c.t);memcpy(c.R,u.R,sizeof c.R);memcpy(c.num,u.num,sizeof c.num);zakryt(par,c);obogatit(c);if(c.W&&c.svoyo.empty())svoya(c);par=c;if(par.svoyo.size()){par.W=par.svoyo.data();par.MW=par.svoyoM.data();}else {par.W=nullptr;par.MW=nullptr;}}
    if(periodov>p0)per++; int S=2*T+20; for(int q=0;q<=S;q++){auto [b,m]=NsumM(par,q);if(b>=BESK)continue;double nuzh=m+XMAX;int N=0;for(int x=x1;x<=x2;x++)N+=f[x+O]&&g[x+q+O]; if(nuzh<=U){pr++;if(N>b){if(nar++<3)printf("  нарушение окна: %s sigma=%d N=%d оценка %d, запас %.0f из %d\n",nabor(u).c_str(),q,N,b,nuzh,U);}}else{vne++;vnar+=N>b;}} XMAX=svX;}
  printf("окно: проверок с достаточным запасом %ld (накрытий с периодами %ld), нарушений %ld; без достаточного запаса сравнений %ld, нарушений %ld\n",pr,per,nar,vne,vnar);return nar?1:0;}
void testZ(){ // оценка пары не убывает по обоим номерам (нужно для прыжка)
  long c=0,b=0; gotov_M(); for(int sg:{4,5,6,8})for(int l:{0,1,2,3,4}){LL=l;SG=sg;gotov_Z();for(int p=0;p<NM;p++)for(int q=p+1;q<NM;q++)for(int d=1;d<=LIM+50;d++){double z=Zt(p,q,d,sg);if(q+1<NM){c++;b+=z>Zt(p,q+1,d,sg)+1e-9;}if(p>0&&p+1<q){c++;b+=z>Zt(p+1,q,d,sg)+1e-9;}}}
  printf("Z не убывает по номерам: сравнений %ld, нарушений %ld\n",c,b);}
int main(int c,char**v){ string r=v[1]; T0=chrono::steady_clock::now(); 
  if(getenv("SROK"))SROK=atof(getenv("SROK")); if(getenv("SHIR"))SHIR=atof(getenv("SHIR")); if(getenv("K"))K=atol(getenv("K"));
  if(getenv("C0"))C0_BOOT=atof(getenv("C0")); if(getenv("ELEM"))ELEM_PSI=atoi(getenv("ELEM")); if(getenv("DIJ"))DIJ_THR=atoi(getenv("DIJ"));
  if(getenv("PORCHA"))PORCHA=atoi(getenv("PORCHA"));if(getenv("SVID"))svideteli(atoi(getenv("SVID")));
  if(r=="test"){if(!PORCHA){testZ();testPerenos(20000000,atoi(v[3]));}int o=testOkno(atoi(v[2]),atoi(v[3]));LIM=0;HH=1700;return test(atoi(v[2]),atoi(v[3]))|o;}
  if(r=="skop"){ // skop l sigma c m A B [H]
    LL=atoi(v[2]);SG=atoi(v[3]);CC=atof(v[4]);BAZA=atoi(v[5]);long A=atol(v[6]),B=atol(v[7]);HH=c>8?atoi(v[8]):1000;SKOP=true;podgotov();
    int kod=0; const long INFV=1L<<40;
    auto tablicy=[&](long A1,long Bb){ // Z0[q][s]: наибольшая цена пары (строка 0, строка q) по всем расстояниям из [A1+s,Bb+s]; Z0V: по всем >= A1+s
      for(int q=BAZA;q<NM;q++){ const u16*z=ZT[0][q]; int w=Bb-A1>TD?TD:(int)(Bb-A1); vector<int> o(2*TD+8); int l=0,p=0,dal=(int)min<long>(A1,TD)-1;
        for(int s=0;s<TD;s++){ int m; if(A1+s>=TD)m=vverh(Zdal(q,SG,A1+s)); else if(Bb+s>=TD)m=ZV[0][q][A1+s];
          else {int hi=(int)(Bb+s);for(int d=max(dal+1,(int)A1+s);d<=hi;d++){while(p>l&&z[o[p-1]]<=z[d])p--;o[p++]=d;dal=d;}while(o[l]<A1+s)l++;m=z[o[l]];(void)w;}
          Z0[q][s]=m;Z0V[q][s]=A1+s<TD?ZV[0][q][A1+s]:vverh(max(Zdal(q,SG,A1+s),Zdal(q,8,max(A1+s,K-1))));}}};
    // закрыть все h из [A1,Bb]; если малым запасом не вышло, делим промежуток
    long kuskov=0,dokuda=0; vector<pair<double,string>> tyazh;
    function<bool(long,long)> razdel=[&](long a,long b){ if(obryv||sek()>SROK){obryv=true;return false;}
      tablicy(a,b); bool mozhno=b<INFV&&b-a>=3; long v0=vershin;double t0=sek(); bool ok=false; KAP=2;
      for(long B=64,Bm=!mozhno?BMAX:b>2*a?64:ZAP1;B<=Bm;B*=4,KAP*=2){Ur u;u.n=1;u.t[0]=0;u.num[0]=BAZA;u.R[0]=Rn(BAZA,SG);u.ist={{0,u.R[0]}};long x=B;if((ok=reshit(u,x))||obryv)break;}
      if(ok){kuskov++;dokuda=b;tyazh.push_back({sek()-t0,"["+to_string(a)+","+(b>=INFV?"inf":to_string(b))+"]: вершин "+to_string(vershin-v0)});return true;}
      if(obryv)return false; if(!mozhno){char x[200];snprintf(x,200,"h из [%ld,%ld]: не хватило %ld вершин",a,b,BMAX);nezakr++;primery.push_back(x);return false;}
      long c=max(a+1,min(b-1,(long)sqrt((double)a*(double)b))); bool x=razdel(a,c); return razdel(c+1,b)&&x;};
    auto prohod=[&](long A1,long Bb,const string&nm){ kuskov=0;tyazh.clear();dokuda=A1-1; razdel(A1,Bb); if(obryv)printf("  закрыто подряд до h = %ld, продолжать с A = %ld\n",nezakr?A1-1:dokuda,nezakr?A1:dokuda+1);
      kod|=itog(nm); sort(tyazh.rbegin(),tyazh.rend());printf("  кусков %ld; самые долгие:",kuskov);for(size_t i=0;i<tyazh.size()&&i<3;i++)printf(" %s, %.2f с;",tyazh[i].second.c_str(),tyazh[i].first);puts("");};
    char nm[200]; const long GR=K-1100; // выше GR строки скопления могут попасть выше k-1: там sigma = 8 (при k = 40 000 это 38 900)
    if(B>GR){printf("B больше %ld: для таких высот нужен проход с sigma = 8 (B = -1)\n",GR);return 2;} if(HH>1000){printf("в скоплениях H не больше 1000\n");return 2;}
    if(B>=0||A<GR){long B1=B>=0?B:GR;snprintf(nm,200,"(%d,%d) скопление m=%d [%ld,%ld]",LL,SG,BAZA,A,B1);prohod(A,B1,nm);}
    if(B<0){int s0=SG;SG=8;gotov_Z();snprintf(nm,200,"(%d,%d) скопление m=%d [%ld,inf), sigma=8",LL,s0,BAZA,max(A,GR));sbros();prohod(max(A,GR),INFV,nm);}
    return kod; }
  if(r=="osn"){ // osn l sigma c UROV chast chastey NACH таблица (m A B)...
    LL=atoi(v[2]);SG=atoi(v[3]);CC=atof(v[4]);UROV=atoi(v[5]);chast=atol(v[6]);chastey=atol(v[7]);NACH=atol(v[8]);if(getenv("HO"))HH=atoi(getenv("HO"));for(int i=9;i+2<c;i+=3)TABL.push_back({atoi(v[i]),atol(v[i+1]),atol(v[i+2])});podgotov(); if(TABL.size()){printf("УСЛОВИЕ: считаются закрытыми скопления (m, A, B):");for(auto&x:TABL)printf(" (%d, %ld, %s)",x.m,x.A,x.B<0?"inf":to_string(x.B).c_str());puts("");}
    Ur u;u.n=1;u.t[0]=0;u.num[0]=0;u.R[0]=LL;u.ist={{0,LL}}; vershina(u); printf("задач %ld, взято %ld, первая неоконченная %ld\n",nomer,vzyato,pervNe); return itog("основной"); }
}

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
#ifndef NMAX
#define NMAX 80
#endif
// УСКОРЕННАЯ КОПИЯ razbor80b.cpp (poisk16-usileniya/bystro, 01.01.2027). Новые правила, у каждого выключатель (1 по умолчанию, 0 выключить):
//   LA лемма А (R_p <= min(2p+sigma, l+2t_p)), LB лемма Б (бесплатные клетки), LV лемма В (C_P+C_Q), LP новая оценка пары.
//   Поиск: POPYT пар на набор, ET3 третий этап, LAM предел длины поиска, DK когда искать дешёвую цепочку, UZKO узкие таблицы переносов.
//   STAR=1: всё выключено, программа обязана повторить старую вершина в вершину. PROV2=1: каждое закрытие пересчитать отдельным кодом.
// ---- часть 1: постоянные и оценка пары строк ----
// razbor_l.cpp (recenzent4, 1.01.2027): mera/niz7/razbor_k.cpp, исправлены примечания и добавлена печать ключей (KLYUCHI), обход тот же. Ниже прежнее описание. razbor_j.cpp: леммы 8 и 9 о цене пары (ITOG8.md; LEM8, LEM9) поверх razbor_i.cpp. Тот был razbor_h.cpp + настоящее окно периода (WOKN) и лемма 2а о коротких кусках в КП-период и лемме 6 (KRR, KORR), несколько записей одного периода (PERV). База: mera/niz6/razbor_t.cpp (правило Р с правкой, запреты плотных начал) + лемма 6 с уточнением H и всеми парами сразу (UT6), korRyad под выключателем KORR (0), отказ при HO > k-1.
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std;
typedef uint16_t u16;
const int BESK=65535;            // "бесконечность" в шестнадцатибитных таблицах
const int NM=NMAX;                // наибольшее число номеров строк
long K=40000; int LL=0,SG=0; double CC=0; int THR=0,HH=1700,LIM=0,GAMV=107;
int PROBO=1000; long LIMO=0,LIMP=0; /* поиски без бюджета (источники и периоды): потолок предположений, фактов всего (0 нет) и фактов на одно предположение */ double PKO=0; /* период не ищем, если переносы уже дают его не дороже этой доли пользы */ int OKNO=1,LPQ=999; double LAP=50; /* выше этого номера новая оценка пары не считается, цена остаётся прежней, большей */ int LA=1,LB=1,LV=1,LP=1,ET3=0,POPYT=2,UZKO=1,PROV2=0,VEKT=1; double LAM=4,DK=4; bool SKOP=false; extern int PORCHA;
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
  static const bool bez=!(getenv("STARYE")&&atoi(getenv("STARYE"))); // цена ровно по лемме 11; STARYE=1: ещё и две прежние оценки (для сравнения)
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
// Лемма А: потери строки на высоте h над строкой 0 с оценкой номера num. В скоплении h не меньше высоты скопления, правило ничего не даёт.
int Rv(int num,int h,int sg){int r=Rn(num,sg);return LA&&!SKOP&&num?min(r,LL+2*h-(PORCHA==12)):r;} // порча 12: лемма А с лишней единицей
/* Новая оценка пары (para/ITOG.md, лемма), сверху без перебора. J = 2q+sigma', x потерь строки p (x <= R), e = J-x концов. Для каждого x берём меньшее из трёх:
   T0 все концы и потери через бюджет; T2 все концы местами (h за конец); T1 местами меньшая из двух сторон концов (в ней не больше e/2).
   Веса взяты наибольшие по распределению потерь и концов. Ответ: наибольшее по x. */
// Все три T растут по x: при x -> x+1 добавка не меньше Q0/2-3 (T0) и 4,5κ+2+Q0/2-h > 0 (T1, T2), веса не убывают. Значит, наибольшее при x = R; POLN=1 считает циклом (для сверки).
int POLN=0;
double novaya(int J,int R,int d,int p){
  double s0=(C0_BOOT<=0||C0_BOOT>=0.999)?1:max(1L,(long)floor(((1.0-C0_BOOT)*K-1.0)*d/(double)(K+d)));
  double al=2+2.0/d,N0=2.0*K/d,h=min(N0/2+al+2,N0+1),kap=4+10.0/d,BU=2.0*d+p+2,g2=d%2?1:2,w=0;
  for(int L=POLN?0:R;L<=R;L++){int e=J-L;double g=L?min(1.0,g2*L/s0):0,v=1.5*min<double>(L,2*s0)/s0,x=L/(2*s0),ob=L*N0/2+4.5*kap*L+2.0*L;
    double W0=max({2.5+g,1+x,3+v}),W1=max({2.5+g,.5+x,1.5+v}),W2=L?max({1.5+g,x,v}):0;
    double T0=e*(4.5*kap+5)+W0*BU,T2=e*h+W2*BU,T1=h<4.5*kap+5?1e18:(e/2)*h+(e-e/2)*(4.5*kap+5)+W1*BU;
    w=max(w,ob+min({T0,T1,T2}));}
  return w;}
const int KR=1; int SRED=getenv("SRED")?atoi(getenv("SRED")):1; double Mkl(int d); extern int NOVM; double Zdal(int q,int sg,double d){if(NOVM)return (SRED?q+sg/2.0:2.0*q+sg)*(4.0*K/d+1)+4+KR*(q+sg); return (2.0*q+sg)*(2.0*K/d+1);}        // первая оценка, любое расстояние
int NOVM=getenv("NOVM")?atoi(getenv("NOVM")):1; long MARG=0; // новая мера (ITOG5.md): считаем все разности крайней строки, а не столбцы середины
int ORT=getenv("ORT")?1:0; // только для проверки: размеры классов ортодоксальной расстановки (A и B одной чётности), чётный модуль d как d/2
double Mkl(int d){ if(ORT&&d%2==0)d/=2; double m=4.0*K/d+1; if(d<=LIM||3L*d*d+19<=K)m=min(m,2.0*K/d+2+2.0/d); if(3L*d*d+19<=K)m=min(m,d%2?K/(double)d+9.0*d+2-6.5/d:K/(double)d+6.5*d+7-14.0/d); return m; }
extern bool SKOP; int SGB=4,BAZ0=-1; /* sigma самой нижней строки скопления: она не выше середины высоты (лемма 7, ITOG7.md) */ long YS=0; int PROM=getenv("PROM")?atoi(getenv("PROM")):1; // YS: строки скопления стоят не ниже YS над крайней (лемма 3 ITOG6.md)
double ZtN(double N,int p,int d,int sg){ const double RR=SRED?0.5:1; double w=N*(ORT?Mkl(2*d):Mkl(d))+(LL<100?LL:0); if(d<=LIM){ const int R=p?2*p+sg:LL; w=min(w,N*((double)K/d+20+47.0/d)+(2.0*d+p+2)*max(3.0,(1.0+RR*R)/2)+LL+1); const double al=2+2.0/d,be=2+4.0/d; w=min(w,N*((double)K/d+2+2.0/d)+3.5*(d*be+1)+3*(d*al+p)+(1.0+RR*R)/2*d*al+LL+1); } return w; }
/* Лемма 4 ITOG6.md: сумма по N классам с минусом сразу. Один знак: f(N, x) = N(k/d+3,5+1/d)+2,5(1+(d-N)be)+1,5((d-N)al+p)+N(d-I)al/I, I = max(1, N-x), x грязных классов.
   Оба знака: наибольшее f(n1,x1)+f(n2,x2) при n1+n2 <= J, n1, n2 <= d, x1+x2 <= R. Возвращает половину. */
const int GAM7=getenv("GAM7")?atoi(getenv("GAM7")):390; /* лемма 7+ (ITOG6.md, раздел 12): размеры классов точные при d <= 0,039n, k >= 587; klassy/granica.cpp */ int LEM5=getenv("LEM5")?atoi(getenv("LEM5")):1; /* лемма 4, ITOG6.md: вес x вдвое меньше */ int LEM4=getenv("LEM4")?atoi(getenv("LEM4")):1; const int D4=400; vector<float> F4[NM][D4]; int F4R[NM][D4];
/* ЛЕММА 22 (ITOG8, раздел 4; в письмах «лемма 8»): минусов в N классах не больше N*k/d+1,5p+f6, I опор. xi = -(наибольшее x среди опор), 0 <= xi <= (d-I)al/I; на каждом кусочке по xi растущие слагаемые берём в правом конце, убывающие в левом. */
int LEM8=getenv("LEM8")?atoi(getenv("LEM8")):1;
double f6schet(int m,int N,int I){ const double al=2+2.0/m,be=2+4.0/m,se=m%2?1:4,M=m-I,verh=I<m?M*al/I:0; const int H=96; double w=-1e18; for(int h=0;h<H;h++){ const double a=verh*h/H,b=verh*(h+1)/H; double lo=-be,yh=al; if(M>0){ lo=max(lo,-2+(I*(a-al-be)-se)/M); yh=min(yh,2+(2+2*I*be-I*a)/M); } // lo: d, s в классах вне T; yh: y
    const double e1=max(0.0,min(yh-(2*lo+1)/2,0.5*yh+0.5*b+0.5)); const double W0=2.5*lo-1.5*yh,W1=(-b-2)+0.5*lo-0.5*yh; w=max(w,(I==1?N+1.0:2.0*N)+0.5*N*b+N*e1+2.5-(m-N)*max(W0,W1)); } return w; }
double f6(int m,int N,int I){ static vector<vector<float>> T(400); auto&t=T[m]; if(t.empty()){ t.assign((m+1)*(m+1),0); for(int n=1;n<=m;n++)for(int i=1;i<=n;i++)t[n*(m+1)+i]=(float)(f6schet(m,n,i)+1e-3); } return t[N*(m+1)+I]; }
double Z4(int p,int J,int d,int R){ J=min(J,2*d); auto&F=F4[p][d]; const double al=2+2.0/d,be=2+4.0/d;
  if(F.empty()||F4R[p][d]!=R){ F.assign((d+1)*(R+1),0); F4R[p][d]=R; for(int x=0;x<=R;x++){ double m=0; for(int N=1;N<=d;N++){ const int I=max(1,N-x); const double ob=2.5*(1+(d-N)*be)+1.5*((d-N)*al+p),op=(double)N*(d-I)*al/I; double z0=min(N*((double)K/d+3.5+1.0/d)+ob+op,LEM5?N*((double)K/d+1.5+al+be)+ob+op/2:1e18); if(LEM8)z0=min(z0,N*((double)K/d)+1.5*p+f6(d,N,I)); m=max(m,z0); F[N*(R+1)+x]=m; } } }
  double w=0; for(int a=max(0,J-d);a<=J/2;a++){ const int b=min(d,J-a); const float*fa=&F[a*(R+1)],*fb=&F[b*(R+1)]; float wf=0; for(int x=0;x<=R;x++)wf=max(wf,fa[x]+fb[R-x]); w=max(w,(double)wf); /* все распределения грязных */ } return w*(1+1e-6)/2+0.01; }
double Zt(int p,int q,int d,int sg,int sq=-1,int ub=0){ if(NOVM){ if(ORT&&d%2==0)d/=2; if(sq<0)sq=sg; const double N=-(PORCHA==21?0.5:0)+min<double>(SRED?q+sq/2.0:p?q+p+sq:q+sq,d); double w=ZtN(N,p,d,sg); const bool l4=LEM4&&d<D4&&d<=LIM&&!ORT; if(l4&&2*N<2*d)w=min(w,Z4(p,2*q+sq,d,p?2*p+sg:LL));
    if(PROM&&SRED&&p>0&&YS>=d){ const int sp=SKOP&&p==BAZ0?SGB:sg; const double N2=(2*p+sp+floor((2.0*p+sp)/(YS/d)))/2.0; if(N2<N){w=min(w,ZtN(N2,p,d,sp)+p+sp/2.0); if(l4&&N2<d)w=min(w,Z4(p,(int)(2*N2+0.01),d,2*p+sp)+p+sp/2.0);} } return w+KR*(q+sq); }
 // ub: на сколько лемма А уменьшила R_p
  // sg: для потерь строки p, sq: для потерь строки q и сторон (8, если строка q может стоять выше k-1)
  if(sq<0)sq=sg; double z=Zdal(q,sq,d); if(d>LIM)return z;
  int R=Rn(p,sg)-ub; double N0=2.0*K/d,A=2+2.0/d,h=min(N0/2+A+2,N0+1),E=2.0*q+sq-R;
  double ps=PS[d]+1.5*p,F=F_boot(R,d,p);
  static const bool bez3=!(getenv("STARYE")&&atoi(getenv("STARYE")));
  double st=min({z,E*h+R*(N0+1),bez3?1e18:R*(N0+1)+2*ps+d,R*(double)K/d+2*ps+d+F}); if(LP&&q<=LPQ)st=min(st,novaya(2*q+sq,R,d,p)); return PORCHA==11?st*0.99:st;} // порча 11: таблица цен занижена на 1%
u16 vverh(double x){return x>=65000?BESK:(u16)ceil(x*(1+1e-12)+1e-7);}
const int TD=2048; // длина строк таблиц
u16 (*ZT)[NM][TD],(*ZV)[NM][TD]; // ZV[p][q][d]: наибольшее по всем расстояниям >= d, включая луч и дальние строки
const int PA=8; u16 (*ZTA[9])[NM][TD],(*ZVA[9])[NM][TD]; // то же при R_p, уменьшенном леммой А на ub (только p < PA)
int ZMIN=0; // наименьшая цена пары: источник дороже ((THR-ZMIN)/(NOVM?1:2)) бесполезен
void gotov_Z(){
  { // лемма 7* (razmery/ITOG.md, раздел 3): граница размеров классов GAM десятитысячных n; законна, только если c0 (общая оценка из (4,4)) не больше табличной. Незаконную отклоняем.
    const double tc[]={.60,.61,.63,.66,.70,.76,.78,.84,2}; const int tg[]={165,163,158,151,142,131,128,122,107}; int i=0; double c0=C0_BOOT>0?C0_BOOT:1; while(c0>tc[i]+1e-9)i++;
    if(NOVM)GAMV=K>=3500?107:K>=2000?106:K>=1000?103:100; /* старая граница */ if(getenv("GAM"))GAMV=atoi(getenv("GAM")); if(GAMV>tg[i]){printf("граница %d незаконна при c0=%.4f: не больше %d\n",GAMV,C0_BOOT,tg[i]);exit(2);} LIM=(int)((long)GAMV*(4*K+1)/10000); if(NOVM&&K>=587&&!getenv("STGAM"))LIM=(int)((long)GAM7*(4*K+1)/10000); }
  PS.assign(LIM+1,0); for(int d=1;d<=LIM;d++)PS[d]=Psi0(d);
  if(!ZT){ZT=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*NM*NM*TD);ZV=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*NM*NM*TD);}
  for(int p=0;p<NM;p++)for(int q=p+1;q<NM;q++){auto z=ZT[p][q],s=ZV[p][q];z[0]=BESK;for(int d=1;d<TD;d++)z[d]=vverh(Zt(p,q,d,SG));
    // хвост: верхняя строка может стоять и выше k-1, поэтому для неё берём sigma = 8 на всём хвосте (при sq = 8 оценка не меньше, чем при sq = sigma)
    u16 m=TD<=LIM?BESK:vverh(Zdal(q,8,TD));
    for(int d=TD-1;d>=1;d--){m=max(m,vverh(Zt(p,q,d,SG,8)));s[d]=max(m,z[d]);} s[0]=BESK;}
  if(LA&&!SKOP)for(int ub=1;ub<=min(SG-LL,8);ub++){ if(!ZTA[ub]){ZTA[ub]=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*PA*NM*TD);ZVA[ub]=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*PA*NM*TD);}
    for(int p=1;p<PA;p++)for(int q=p+1;q<NM;q++){auto z=ZTA[ub][p][q],s=ZVA[ub][p][q];z[0]=s[0]=BESK;for(int d=1;d<TD;d++)z[d]=vverh(Zt(p,q,d,SG,-1,ub)); u16 m=TD<=LIM?BESK:vverh(Zdal(q,8,TD));
      for(int d=TD-1;d>=1;d--){m=max(m,vverh(Zt(p,q,d,SG,8,ub)));s[d]=max(m,z[d]);}}}
}
// ---- часть 2: поиск противоречия ----
// Факты: f=0,f=1,g=0,g=1,c=0,c=1 с кодами 0..5 (c: столбец свободен). Клетка (X,i): c(X)=f(X-t_i)+g(X+t_i).
const int PO=8192,PD=2*PO;               // места от -PO до PO
struct Kl{int X,i;int pl=1;}; // pl: клетка платная; бесплатная пользуется только неравенством «свободный столбец накрыт»
struct Poisk{long zap=0,otkaz=0;} st_p;
double SHIR=1.0;                         // ширина окна поиска в долях верхнего отступа
// Прямой вывод и вывод с предположением: если из f(y)=z следует противоречие, то f(y)=1-z.
struct Dv{
  static const int F=0,G=PD,C=2*PD; // номера переменных: вид+место+PO
  vector<int8_t> val,pla; int kfp=1; long lim=LONG_MAX; bool brosil=false; vector<int> och,besp; vector<int> p1,p2; vector<int8_t> ri; vector<int> prich; // prich>=0: причина из списка sp
  struct Sl{vector<Kl> k;vector<int> b;int v=0;int z=0;bool nuzh=false;}; vector<Sl> sp; // вывод с предположением: клетки и опорные факты
  vector<int> tr; const int*t; int n,lo,hi; Kl kf; int cf[3],ncf; long rab=0,predel=0; vector<uint32_t> met; uint32_t em=0;
  Dv():val(3*PD,-1),pla(3*PD,1),p1(3*PD),p2(3*PD),ri(3*PD),prich(3*PD,-1),met(3*PD,0){}
  void chisto(){for(int v:tr){val[v]=-1;prich[v]=-1;}tr.clear();sp.clear();och.clear();besp.clear();}
  bool pol(int v,int z,int i,int a,int b,int pl=1){ if(val[v]>=0)return true; val[v]=z;ri[v]=i;p1[v]=a;p2[v]=b;pla[v]=pl;tr.push_back(v);if(!pl)besp.push_back(v);else och.push_back(v);return true;}
  bool kletka(int X,int i){ if(X<lo||X>hi)return true; int c=C+X+PO,f=F+X-t[i]+PO,g=G+X+t[i]+PO; int vc=val[c],vf=val[f],vg=val[g]; rab++; const int fr=!LB; kfp=1;
    if(vf==1){ if(vg==1){kf={X,i};cf[0]=f;cf[1]=g;ncf=2;return false;} if(vc==0){kf={X,i};cf[0]=f;cf[1]=c;ncf=2;return false;} if(vg<0)pol(g,0,i,f,-1); if(vc<0)pol(c,1,i,f,-1); return true;}
    if(vg==1){ if(vc==0){kf={X,i};cf[0]=g;cf[1]=c;ncf=2;return false;} if(vf<0)pol(f,0,i,g,-1); if(vc<0)pol(c,1,i,g,-1); return true;}
    if(vc==0){ if(vf<0)pol(f,0,i,c,-1); if(vg<0)pol(g,0,i,c,-1); return true;}
    if(vc==1){ if(vf==0){ if(vg==0){kf={X,i,fr};cf[0]=c;cf[1]=f;cf[2]=g;ncf=3;return false;} pol(g,1,i,c,f,fr);} else if(vg==0)pol(f,1,i,c,g,fr); return true;}
    if(vf==0&&vg==0)pol(c,0,i,f,g,fr); return true;}
  bool odin(int v){ if(v>=C){int X=v-C-PO;for(int i=0;i<n;i++)if(!kletka(X,i))return false;} else if(v>=G){int z=v-G-PO;for(int i=0;i<n;i++)if(!kletka(z-t[i],i))return false;} else {int y=v-PO;for(int i=0;i<n;i++)if(!kletka(y+t[i],i))return false;} return true;}
  bool vyvod(size_t q){ if(LB||lim<LONG_MAX||LIMP>0){ och.assign(tr.begin()+q,tr.end());besp.clear(); size_t w=0; while(true){int v; if(!besp.empty()){v=besp.back();besp.pop_back();}else if(w<och.size())v=och[w++];else break; if((long)tr.size()>lim){brosil=true;return true;} if(!odin(v))return false;} return true;}
    for(;q<tr.size();q++){int v=tr[q]; if(v>=C){int X=v-C-PO;for(int i=0;i<n;i++)if(!kletka(X,i))return false;} else if(v>=G){int z=v-G-PO;for(int i=0;i<n;i++)if(!kletka(z-t[i],i))return false;} else {int y=v-PO;for(int i=0;i<n;i++)if(!kletka(y+t[i],i))return false;}} return true;}
  Kl kl(int v){int i=ri[v];int x=v>=C?v-C-PO:v>=G?v-G-PO-t[i]:v-PO+t[i];return {x,i,pla[v]};}
  // собрать клетки от фактов st до фактов с меткой времени < gran (они идут в b); gran=0: до самых начальных
  void sobrat(vector<int> st,const vector<int>&vr,int gran,Sl&o){ em++; while(!st.empty()){int v=st.back();st.pop_back();if(met[v]==em)continue;met[v]=em; if(vr[v]<gran){o.b.push_back(v);continue;}
      if(prich[v]>=0){sp[prich[v]].nuzh=true;for(auto&x:sp[prich[v]].k)o.k.push_back(x);for(int b:sp[prich[v]].b)st.push_back(b);continue;} if(ri[v]<0)continue; o.k.push_back(kl(v));if(p1[v]>=0)st.push_back(p1[v]);if(p2[v]>=0)st.push_back(p2[v]);}}
  vector<int> vr=vector<int>(3*PD,0);
  void vremya(size_t a){for(size_t i=a;i<tr.size();i++)vr[tr[i]]=i;}
  // true: найдено противоречие, клетки в o
  bool iskat(const int*t_,int n_,const vector<pair<int,int>>&nf,int lo_,int hi_,int probMax,vector<Kl>&otv,int&vid,vector<pair<int,int>>&lem){
    lem.clear();    t=t_;n=n_;lo=lo_;hi=hi_;chisto();otv.clear(); vid=0; brosil=false;
    auto konec=[&](){Sl o;vremya(0);o.k.push_back(kf);sobrat(vector<int>(cf,cf+ncf),vr,0,o); sort(o.k.begin(),o.k.end(),[](const Kl&a,const Kl&b){return a.X!=b.X?a.X<b.X:a.i<b.i;});for(auto&x:o.k)if(otv.empty()||otv.back().X!=x.X||otv.back().i!=x.i)otv.push_back(x);else otv.back().pl|=x.pl;for(auto&x:sp)if(x.nuzh)lem.push_back({(x.v>=G?2:0)+x.z,x.v-(x.v>=G?G:F)-PO});chisto();return true;};
    for(auto&x:nf){int v=(x.first<2?F:x.first<4?G:C)+x.second+PO; pol(v,x.first&1,-1,-1,-1);}
    if(!vyvod(0))return konec(); if(!probMax||brosil){chisto();return false;}
    vid=1; int prob=0; bool ch=true; size_t osn=tr.size(); vremya(0);
    while(ch){ch=false; for(size_t w=0;w<tr.size()&&prob<probMax;w++){int v=tr[w]; if(v<C||val[v]!=1)continue; int X=v-C-PO; // свободный столбец: в каждой его клетке либо f, либо g
        for(int i=0;i<n;i++){int f=F+X-t[i]+PO,g=G+X+t[i]+PO; if(X<lo||X>hi||val[f]>=0||val[g]>=0)continue;
          for(int z=1;z>=0;z--){ if(val[f]>=0)break; prob++; osn=tr.size(); val[f]=z;ri[f]=-1;p1[f]=p2[f]=-1;tr.push_back(f); const long lim0=lim; if(LIMP>0)lim=min(lim,(long)osn+LIMP); bool ok=vyvod(osn); lim=lim0;
            if(ok){for(size_t j=osn;j<tr.size();j++)val[tr[j]]=-1;tr.resize(osn);continue;}
            Sl o; vremya(osn); vr[f]=osn; o.k.push_back(kf); sobrat(vector<int>(cf,cf+ncf),vr,osn,o); // f само без причины
            for(size_t j=osn;j<tr.size();j++)val[tr[j]]=-1;tr.resize(osn); o.v=f;o.z=1-z; sp.push_back(o); val[f]=1-z;ri[f]=-1;prich[f]=sp.size()-1;tr.push_back(f); ch=true;
            if(!vyvod(osn))return konec(); vremya(osn);} } } if(prob>=probMax)break; }
    chisto();return false;}
};
// Проверка вывода отдельным кодом: только клетки k. Каждое промежуточное утверждение lem по порядку: из обратного следует противоречие.
struct Prov{ vector<int> id; vector<uint32_t> ep; uint32_t e=0; vector<array<int,4>> kl; vector<vector<int>> gde; vector<int8_t> v; vector<int> sled; int m=0;
  Prov():id(3*PD),ep(3*PD,0){}
  int nom(int w,int x){int q=w*PD+x+PO;if(ep[q]!=e){ep[q]=e;id[q]=m++;if((int)gde.size()<m)gde.resize(m);gde[m-1].clear();}return id[q];}
  bool stav(int a,int z){if(v[a]>=0)return v[a]==z;v[a]=z;sled.push_back(a);return true;}
  // цена вывода: потери R по разным платным клеткам; дубли и чужие пометки не прощаются
  int cena(const vector<Kl>&k,const int*R){map<pair<int,int>,int> m;for(auto&x:k){int&z=m[{x.i,x.X}];z=max(z,x.pl?1:0);}int c=0;for(auto&x:m)if(x.second)c+=R[x.first.first];return c;}
  bool goni(size_t q){ static const int S[7][3]={{0,0,0},{1,1,0},{1,0,1},{0,1,0},{0,0,1},{0,1,1},{1,1,1}}; // столбец, разность, сумма; первые три: потери нет; все семь: свободный столбец накрыт
    for(;q<sled.size();q++)for(int j:gde[sled[q]]){auto&a=kl[j];int b[3]={0,0,0};for(int y=0;y<(a[3]?3:7);y++)if(const int*s=S[y];(v[a[0]]<0||v[a[0]]==s[0])&&(v[a[1]]<0||v[a[1]]==s[1])&&(v[a[2]]<0||v[a[2]]==s[2]))for(int i=0;i<3;i++)b[i]|=1<<s[i];
      if(!b[0])return false;for(int i=0;i<3;i++)if(b[i]!=3&&!stav(a[i],b[i]>>1))return false;} return true;}
  bool verno(const vector<Kl>&k,const int*t,const vector<pair<int,int>>&nf,const vector<pair<int,int>>&lem){
    e++;m=0;kl.clear();sled.clear(); for(auto&x:k){array<int,4> a{nom(2,x.X),nom(0,x.X-t[x.i]),nom(1,x.X+t[x.i]),x.pl};for(int q=0;q<3;q++)gde[a[q]].push_back(kl.size());kl.push_back(a);}
    for(auto&x:nf)nom(x.first/2,x.second); for(auto&x:lem)nom(x.first/2,x.second); v.assign(m,-1);
    for(auto&x:nf)if(!stav(nom(x.first/2,x.second),x.first&1))return true; if(!goni(0))return true;
    for(auto&x:lem){int a=nom(x.first/2,x.second);size_t q=sled.size(); if(v[a]>=0){if(v[a]!=(x.first&1))return false; /* утверждение спорит с уже выведенным: не доказано */continue;} stav(a,1-(x.first&1)); if(goni(q))return false; for(size_t i=q;i<sled.size();i++)v[sled[i]]=-1;sled.resize(q); stav(a,x.first&1); if(!goni(q))return true;}
    return false;}
};
// Проверка списков леммы В. Столбец X свободен и без потерь на платных клетках; отсчёт от X. vid 1: f(X-t_a) = g(X+t_b) = 1; vid 2: оба нули.
// Во втором виде f(X-t_b) = g(X+t_a) = 1 выводится здесь же из бесплатных клеток (X,b), (X,a): поиск этому не верят.
bool provV(Prov&p,const vector<Kl>&k,const int*t,int a,int b,int vid,const vector<pair<int,int>>&lem,int sdv=0){
  int x0=vid==1?t[a]:t[b]; vector<Kl> q; for(auto x:k){x.X-=x0;q.push_back(x);} if(vid==2){q.push_back({0,a,0});q.push_back({0,b,0});}
  int z=vid==1?1:0; vector<pair<int,int>> f{{5,0},{0+z,-t[a]+sdv},{2+z,t[b]}},l; for(auto x:lem)l.push_back({x.first,x.second-x0}); return p.verno(q,t,f,l);}
// Самая дешёвая цепочка: обход фактов по возрастанию цены. Цена факта max(цены посылок)+R клетки (0 у бесплатной), это оценка снизу;
// у противоречия считается честная сумма по разным платным клеткам. Ответ не дороже lim или -1. Всё найденное потом проверяет Prov.
struct Dij2{ static const int M=6*PD; vector<int> dist,pa,pb; vector<Kl> kle; vector<uint32_t> ep,met; vector<char> got; uint32_t e=0,em=0; vector<vector<int>> ved; long popov=0;
  Dij2():dist(M),pa(M),pb(M),kle(M),ep(M,0),met(M,0),got(M){}
  static int id(int typ,int zn,int x){return (typ*2+zn)*PD+x+PO;}
  int run(const int*t,int n,const int*R,const vector<pair<int,int>>&nf,int lim,int lo,int hi,long popMax,vector<Kl>&out){
    e++; if((int)ved.size()<lim+1)ved.resize(lim+1); int verh=0,best=-1,popyt=0; long pop=0; const int fr=!LB;
    auto put=[&](int f,int c,int a,int b,int X,int i,int pl){ if(c>lim)return; if(ep[f]==e){if(got[f]||dist[f]<=c)return;}else{ep[f]=e;got[f]=0;} dist[f]=c;pa[f]=a;pb[f]=b;kle[f]={X,i,pl};ved[c].push_back(f);if(c>verh)verh=c;};
    auto est=[&](int f){return ep[f]==e&&got[f];};
    for(auto&x:nf)put(id(x.first/2,x.first&1,x.second),0,-1,-1,0,-1,0);
    for(int c=0;c<=lim&&c<=verh;c++){ if(best>=0&&c>=best)break; for(size_t w=0;w<ved[c].size();w++){ int f=ved[c][w]; if(got[f]||dist[f]!=c)continue; got[f]=1; if(++pop>popMax)goto konec;
        int kod=f/PD,typ=kod>>1,zn=kod&1,x=f%PD-PO,op=id(typ,1-zn,x);
        if(est(op)){ em++; static vector<int> st; static vector<Kl> cl; st={f,op};cl.clear(); while(!st.empty()){int y=st.back();st.pop_back();if(met[y]==em)continue;met[y]=em;if(kle[y].i>=0){cl.push_back(kle[y]);if(pa[y]>=0)st.push_back(pa[y]);if(pb[y]>=0)st.push_back(pb[y]);}}
          sort(cl.begin(),cl.end(),[](const Kl&a,const Kl&b){return a.X!=b.X?a.X<b.X:a.i!=b.i?a.i<b.i:a.pl>b.pl;}); int su=0;size_t j=0;for(auto&q:cl)if(!j||cl[j-1].X!=q.X||cl[j-1].i!=q.i){cl[j++]=q;if(q.pl)su+=R[q.i];} cl.resize(j);
          if(su<=lim&&(best<0||su<best)){best=su;out=cl;} if(++popyt>=12)goto konec; continue;}
        for(int i=0;i<n;i++){ int y=t[i],X=typ==0?x+y:typ==1?x-y:x; if(X<lo||X>hi)continue; int r=R[i]; int F0=id(0,0,X-y),F1=F0+PD,G0=id(1,0,X+y),G1=G0+PD,S0=id(2,0,X),S1=S0+PD;
          if(f==F1){put(S1,c+r,f,-1,X,i,1);put(G0,c+r,f,-1,X,i,1);} else if(f==G1){put(S1,c+r,f,-1,X,i,1);put(F0,c+r,f,-1,X,i,1);} else if(f==S0){put(F0,c+r,f,-1,X,i,1);put(G0,c+r,f,-1,X,i,1);}
          else { const int rb=fr?r:0; if(f==F0){if(est(G0))put(S0,c+rb,f,G0,X,i,fr);if(est(S1))put(G1,c+rb,f,S1,X,i,fr);} else if(f==G0){if(est(F0))put(S0,c+rb,f,F0,X,i,fr);if(est(S1))put(F1,c+rb,f,S1,X,i,fr);} else {if(est(F0))put(G1,c+rb,f,F0,X,i,fr);if(est(G0))put(F1,c+rb,f,G0,X,i,fr);} } } } }
    konec: for(int c=0;c<=verh;c++)ved[c].clear(); popov+=pop; return best;}
};
// ---- часть 3: набор строк, переносы, закрытие ----
int KLL=0,KLR=0;
struct Ist{int first=0,second=0,L=0,R=0;}; // источник N_first <= second; его клетки стоят от -L до R вокруг x (L может быть меньше нуля)
int GRR=40; long ULL=60; // поля: влево не дальше ULL, вправо не дальше (верхняя строка)+GRR
struct Ur{
  int n=0; int red[NM]={}; int t[NM],R[NM],num[NM];         // num: верхняя оценка номера строки; строки набора (в скоплении отсчёт от первой строки скопления)
  vector<Ist> ist;                 // источники: (sigma, верхняя оценка N_sigma)
  const u16*W=nullptr,*MW=nullptr,*MR=nullptr; vector<array<int,4>> pst; /* шаги периодов: d, цена, L, R */ vector<u16> svoyo,svoyoM,svoyoR; // W[v+VV]: N_{sigma+v}(I) <= N_sigma(I+v)+W[v] при запасе MW[v+VV]; nullptr: шагов нет
  vector<pair<int,int>> ml;                  // (m,r): все отступы по модулю m лежат в {0,r}
  vector<array<int,4>> per;                  // периоды (q, Ф, размах): мест x с f(x) = 1, f(x+q) = 0 (или f(x-q) = 0) не больше Ф, не считая размаха у краёв
  bool mvse=false;                           // пока строк меньше трёх, список модулей не строим
  vector<pair<int,int>> neud;                // пары, для которых цепочки нет даже при широком поиске
};
int BAZA=0;                 // в скоплении строка j имеет номер BAZA+j
u16 Z0[NM][TD],Z0V[NM][TD];                  // скопление: цена пары (строка 0, строка j) при сдвиге c, и для всех сдвигов >= c
int VV=3400; const int ZAP=64;
struct Tab{int m;long A,B;}; vector<Tab> TABL; // закрытые скопления (принимаются как условие)
long vershin=0,kandid=0,medl=0,zak_per=0,zak_cep=0,obnov=0; int glub=0; int hudsh=0; vector<long> poUr(NM,0);
long nezakr=0; vector<string> primery; bool obryv=false; double SROK=55; chrono::steady_clock::time_point T0;
bool TIHO=false; int PORCHA=0; long provereno=0,otkOkno=0; int maxU=0;
double sek(){return chrono::duration<double>(chrono::steady_clock::now()-T0).count();}
string nabor(const Ur&u){string s="{";for(int i=0;i<u.n;i++)s+=(i?",":"")+to_string(u.t[i]);return s+"}";}
void neZakryt(const Ur&u,const string&p){nezakr++;if(primery.size()<12)primery.push_back(nabor(u)+": "+p);}
// промежуток и редкие строки (лемма 3 ITOG6.md): таблица цен зависит ещё от высоты строки p над крайней; берём наибольшую ступень YR[g] <= высоты
const int YR[]={0,6,9,12,16,22,30,40,55,75,100,140,190,260,360,500,700}; const int NYR=sizeof(YR)/sizeof(int); u16 (*ZTY[NYR])[NM][TD],(*ZVY[NYR])[NM][TD];
inline int stup(long y){int g=NYR-1;while(YR[g]>y)g--;return g;}
void tablY(int g){ if(ZTY[g])return; const long s0=YS; YS=YR[g]; ZTY[g]=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*NM*NM*TD);ZVY[g]=(u16(*)[NM][TD])aligned_alloc(64,sizeof(u16)*NM*NM*TD);
  for(int p=0;p<NM;p++)for(int q=p+1;q<NM;q++){auto z=ZTY[g][p][q],s=ZVY[g][p][q];z[0]=BESK;for(int d=1;d<TD;d++)z[d]=vverh(Zt(p,q,d,SG)); u16 m=TD<=LIM?BESK:vverh(Zdal(q,8,TD)); for(int d=TD-1;d>=1;d--){m=max(m,vverh(Zt(p,q,d,SG,8)));s[d]=max(m,z[d]);} s[0]=BESK;} YS=s0; }
inline const u16* zt(const Ur&u,int a,int nq){if(NOVM&&PROM&&!SKOP){const int g=u.t[a]?stup(u.t[a]):0;tablY(g);return ZTY[g][u.num[a]][nq];} int r=u.red[a];return r?ZTA[r][u.num[a]][nq]:ZT[u.num[a]][nq];}
inline const u16* zv(const Ur&u,int a,int nq){if(NOVM&&PROM&&!SKOP){const int g=u.t[a]?stup(u.t[a]):0;tablY(g);return ZVY[g][u.num[a]][nq];} int r=u.red[a];return r?ZVA[r][u.num[a]][nq]:ZV[u.num[a]][nq];}
inline int VL(){return SKOP?0:1;} // место слева от x: в скоплении даром
struct NM3{int b,L,R,c;}; // b: оценка N, c: она же вместе с потерей краёв L+max(0, R-верх)
NM3 NsumM(const Ur&u,int s,int verh){ NM3 o{BESK,0,0,BESK};
  for(auto&x:u.ist){int v=s-x.first,w=v==0?0:(u.W&&abs(v)<=VV?u.W[v+VV]:BESK); if(w>=BESK||x.second+w>=o.c)continue; int L=max(0,x.L-v),R=max(0,x.R+v); if(v){L=max<int>(L,u.MW[v+VV]);R=max<int>(R,u.MR[v+VV]);} if(L>ULL||R>verh+GRR)continue; const int c=x.second+w+VL()*L+max(0,R-verh); if(c<o.c)o={x.second+w,L,R,c};}
  return o;}
int Nsum(const Ur&u,int s){return NsumM(u,s,u.t[u.n-1]).b;}
inline int kraiCep(const Ur&u,int b){return VL()*max(0,KLL)+max(0,KLR-u.t[u.n-1])+u.num[u.n-1]-u.num[b];} // края для цепочки пары (a,b), сверх q+sigma' из цены
void svoya(Ur&u){ if(!u.svoyo.empty()&&u.W==u.svoyo.data())return;
  vector<u16> w(2*VV+1,BESK),mw(2*VV+1,BESK),mr(2*VV+1,BESK);
  if(u.W){copy(u.W,u.W+2*VV+1,w.begin());copy(u.MW,u.MW+2*VV+1,mw.begin());copy(u.MR,u.MR+2*VV+1,mr.begin());}else {w[VV]=0;mw[VV]=0;mr[VV]=0;}
  u.svoyo.swap(w);u.svoyoM.swap(mw);u.svoyoR.swap(mr);u.W=u.svoyo.data();u.MW=u.svoyoM.data();u.MR=u.svoyoR.data();u.MR=u.svoyoR.data();}
int XMAX=8000; // клетки цепочек не дальше этого от x
/* Окно (правило 1, цепочки разностей из porog160.md, лемма 4(3)-(4)).
   Инвариант: для всякого v с W[v+VV] < BESK и любого отрезка I внутри [XMAX+m, 4k-XMAX-m] (где m = MW[v+VV])
   верно N_{sigma+v}(I) <= N_sigma(I+v) + W[v+VV], причём m >= |v|.
   Источники (строка 2*t_a или цепочка) верны на любом I внутри [XMAX, 4k-XMAX] (т.к. t_a <= HH <= XMAX и клетки в [-XMAX, XMAX]).
   Шаг (d, cena, me): перенос (me = MW источника N_{a+b}) или период (me = 0) даёт N_{sigma+d}(I) <= N_sigma(I+d)+cena на I внутри [XMAX+me, 4k-XMAX-me].
   Композиция шага d и пути v': на I сначала шаг d (нужно me), потом путь v' на I+d (нужно m'+|d|), итог nm = max(m'+|d|, me).
   Для леммы 3 на [k, 3k] отрезок I_0 = [k-t_p, 3k-t_p] лежит в [k-HH, 3k], поэтому достаточно m <= UMAX <= k-1-HH-XMAX. */
int UMAX=30000;
/* Поля по отдельности. W[v]: N_{sigma+v}(I) <= N_sigma(I+v)+W[v] для всех x из I, у которых x-MW[v] >= a1 и x+MR[v] <= a2. Шаг d: сначала его клетки (от -meL до meR), потом путь v-d на I+d. */
bool shag(Ur&u,int d,int cena,int meL,int meR){ const int TH=THR; if(cena>TH||abs(d)>VV||d==0||meL>ULL)return false; meL=max(meL,0);meR=max(meR,0);
  svoya(u); u16*w=u.svoyo.data(),*ml=u.svoyoM.data(),*mr=u.svoyoR.data(); const int M=2*VV+1; bool ch=false; const int UL=(int)min(ULL,30000L);
  auto odno=[&](int i,int j){ if(w[j]>=BESK)return; const int z=w[j]+cena; if(z>TH)return; const int a=max(meL,(int)ml[j]-d),b=max(meR,(int)mr[j]+d); if(a>UL||b>30000)return; if(z<w[i]||(z==w[i]&&a<=ml[i]&&b<=mr[i]&&(a<ml[i]||b<mr[i]))){w[i]=(u16)z;ml[i]=(u16)a;mr[i]=(u16)b;ch=true;} };
  if(VEKT&&abs(d)>=16){ const __m256i cc=_mm256_set1_epi16((short)cena),th=_mm256_set1_epi16((short)TH),dd=_mm256_set1_epi16((short)abs(d)),mL=_mm256_set1_epi16((short)meL),mR=_mm256_set1_epi16((short)meR),ul=_mm256_set1_epi16((short)UL);
    auto blok=[&](int i,int j){ auto rd=[](const u16*p){return _mm256_loadu_si256((const __m256i*)p);}; __m256i z=_mm256_adds_epu16(rd(w+j),cc),ok=_mm256_cmpeq_epi16(_mm256_min_epu16(z,th),z); if(_mm256_testz_si256(ok,ok))return;
      __m256i a=rd(ml+j),b=rd(mr+j); if(d>0){a=_mm256_subs_epu16(a,dd);b=_mm256_adds_epu16(b,dd);}else{a=_mm256_adds_epu16(a,dd);b=_mm256_subs_epu16(b,dd);} a=_mm256_max_epu16(a,mL);b=_mm256_max_epu16(b,mR); ok=_mm256_and_si256(ok,_mm256_cmpeq_epi16(_mm256_min_epu16(a,ul),a));
      __m256i w0=rd(w+i),a0=rd(ml+i),b0=rd(mr+i),le=_mm256_cmpeq_epi16(_mm256_min_epu16(z,w0),z),eq=_mm256_cmpeq_epi16(z,w0),la=_mm256_cmpeq_epi16(_mm256_min_epu16(a,a0),a),lb=_mm256_cmpeq_epi16(_mm256_min_epu16(b,b0),b),ea=_mm256_cmpeq_epi16(a,a0),eb=_mm256_cmpeq_epi16(b,b0);
      __m256i luchshe=_mm256_andnot_si256(_mm256_and_si256(ea,eb),_mm256_and_si256(la,lb)),l=_mm256_and_si256(ok,_mm256_or_si256(_mm256_andnot_si256(eq,le),_mm256_and_si256(eq,luchshe))); if(_mm256_testz_si256(l,l))return; ch=true;
      _mm256_storeu_si256((__m256i*)(w+i),_mm256_blendv_epi8(w0,z,l));_mm256_storeu_si256((__m256i*)(ml+i),_mm256_blendv_epi8(a0,a,l));_mm256_storeu_si256((__m256i*)(mr+i),_mm256_blendv_epi8(b0,b,l));};
    const int ad=abs(d); if(d>0){int i=d;for(;i+16<=M;i+=16)blok(i,i-d);for(;i<M;i++)odno(i,i-d);} else {int i=M-ad;for(;i>=16;i-=16)blok(i-16,i-16+ad);for(i--;i>=0;i--)odno(i,i+ad);} return ch; }
  if(d>0){for(int i=d;i<M;i++)odno(i,i-d);} else for(int i=M-1+d;i>=0;i--)odno(i,i-d); return ch;}
// Переносы из леммы 4(3) до неподвижной точки; true: какая-нибудь пара закрыла набор
bool perenos0(Ur&u);
long p4n=0,p4z=0; bool perenos(Ur&u){ if(!PROV2)return perenos0(u); // PROV2: тот же перенос прежним кодом, по одному месту и без отсечки; ответ обязан совпасть
  Ur v=u; if(u.svoyo.size()&&u.W==u.svoyo.data()){v.W=v.svoyo.data();v.MW=v.svoyoM.data();v.MR=v.svoyoR.data();} int a=VEKT,b=UZKO; VEKT=UZKO=0; bool y=perenos0(v); VEKT=a;UZKO=b; bool x=perenos0(u); p4n++;p4z+=x; if(x!=y){printf("ОШИБКА: перенос старым и новым кодом разошёлся (%d и %d), набор %s\n",y,x,nabor(u).c_str());exit(9);} return x;}
bool perenos0(Ur&u){ obnov++;
  bool ch=true; int kr=0;
  while(ch&&kr<12){ch=false;kr++;
    for(int b=1;b<u.n;b++)for(int a=0;a<b;a++){auto [N,nL,nR,nc]=NsumM(u,u.t[a]+u.t[b],u.t[u.n-1]);if(N>=BESK)continue;
      if(nc+u.num[u.n-1]-u.num[b]+zt(u,a,u.num[b])[u.t[b]-u.t[a]]<=THR)return true;
      int s=u.t[b]-u.t[a],E=u.R[a]+N; if(PORCHA==1)E=N; // порча: забыта потеря R_a
      const int kR=max(u.t[a],nR); bool x=shag(u,-s,E,nL,kR); x|=shag(u,s,PORCHA==2?E:E+s,nL,kR); if(x)ch=true;}
    for(auto&q:u.pst)ch|=shag(u,q[0],q[1],q[2],q[3]);}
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
Dv dvi; Prov prov; int PROB=1000,HOR=63; long c_kl=0;
Dij2 dij2; long d2n=0,d2ok=0,brosov=0,porch=0,porPojm=0; int PROBZ=0,ET2=1; long DPOP=2000,LIMF=400; mt19937 rpor(5); // LIMF: потолок фактов в поиске с бюджетом
/* Цена вывода противоречия из nf или -1. nf[0] = {1,0}, nf[1] задаёт окно. bud >= 0: нужна цена не больше bud, более дорогую искать не обязаны.
   vid: 0 обычная цепочка или период, 1 и 2 списки леммы В для пары a,b. */
// крайние клетки последнего вывода: от -KLL до KLR
int vyvesti(Ur&u,const vector<pair<int,int>>&nf,int bud=-1,int vid=0,int a=0,int b=0){
  static vector<Kl> k,kd; static vector<pair<int,int>> lem,nolem; int vp,si=nf[1].second,W=SHIR*u.t[u.n-1]; if(bud==0)return -1;
  int lo=(int)max<long>(min(0,si)-W,-min<long>(ULL,XMAX)),hi=min(min(max(0,si)+W,XMAX),u.t[u.n-1]+GRR); st_p.zap++; long sR=0;for(int i=0;i<u.n;i++)sR+=u.R[i]; double yach=bud<0?0:bud*(double)u.n/max(1L,sR);
  auto horosh=[&](const vector<Kl>&k,const vector<pair<int,int>>&lem){return vid?provV(prov,k,u.t,a,b,vid,lem):prov.verno(k,u.t,nf,lem);};
  auto portit=[&](vector<Kl> k,const vector<pair<int,int>>&lem){ if(k.empty())return; porch++; int j=rpor()%k.size(); // испорченный вывод обязан ловиться
    if(PORCHA==6){for(size_t q=0;q<k.size()&&!k[j].pl;q++)j=(j+1)%k.size();k[j].pl=0;} else if(PORCHA==8)k.erase(k.begin()+j); else if(PORCHA==9)k[j].X+=rpor()&1?1:-1;
    bool v=PORCHA==7?(vid?provV(prov,k,u.t,a,b,vid,lem,1):prov.verno(k,u.t,{nf[0],{nf[1].first,nf[1].second+1}},lem)):horosh(k,lem); porPojm+=!v;};
  dvi.lim=bud>=0&&LAM>0?min(LIMF,(long)(LAM*yach+LAP)):bud<0&&LIMO>0?LIMO:LONG_MAX; bool est=dvi.iskat(u.t,u.n,nf,lo,hi,bud<0?(LIMO>0?min(PROB,PROBO):PROB):PROBZ,k,vp,lem); int c=-1;
  if(est){ if(!horosh(k,lem)){printf("ОШИБКА: вывод не прошёл проверку, набор %s\n",nabor(u).c_str());exit(9);} provereno++; c_kl+=k.size(); c=prov.cena(k,u.R); auto kraja=[&](const vector<Kl>&k){KLL=-1000000;KLR=-1000000;for(auto&x:k){KLL=max(KLL,-x.X);KLR=max(KLR,x.X);}}; kraja(k); if(PORCHA>=6)portit(k,lem);}
  else {st_p.otkaz++; if(dvi.brosil)brosov++; return -1;}
  if(bud>0&&DK>0&&c>bud&&c<=DK*bud){ d2n++; int cd=dij2.run(u.t,u.n,u.R,nf,bud,lo,hi,DPOP,kd); if(cd>=0){ if(!horosh(kd,nolem)||prov.cena(kd,u.R)!=cd){printf("ОШИБКА: дешёвый вывод не прошёл проверку, набор %s\n",nabor(u).c_str());exit(9);} d2ok++; c=cd; KLL=-1000000;KLR=-1000000;for(auto&x:kd){KLL=max(KLL,-x.X);KLR=max(KLR,x.X);} if(PORCHA>=6)portit(kd,nolem);} }
  if(DIJ_THR>0&&bud<0&&c>DIJ_THR&&!LB){ int cd=dij.run(u.t,u.n,u.R,nf,c,lo,hi,kd); if(cd>=0&&cd<c){ for(auto&x:kd)x.pl=1; if(!horosh(kd,nolem)){printf("ОШИБКА: Dij вывод не прошёл проверку!\n");exit(9);} dij_helped++;dij_saved+=c-cd;c=cd; KLL=-1000000;KLR=-1000000;for(auto&x:kd){KLL=max(KLL,-x.X);KLR=max(KLR,x.X);}}}
  if(PORCHA==4)c/=4; if(PORCHA==10&&c>0)for(auto&x:k)if(x.pl){c=max(0,c-u.R[x.i]);break;} return c;}
int cepochka(Ur&u,int a,int b,int bud=-1){return vyvesti(u,{{1,0},{3,u.t[a]+u.t[b]}},bud);}
// Лемма В. Место x. Вид 1: x = X-t_a, столбец x+t_a свободен. Вид 2: x = X-t_b, столбец x+t_b свободен, f(x+t_b-t_a) = 0, g(x+2t_b) = 0.
int spisokP(Ur&u,int a,int b,int bud){return vyvesti(u,{{1,0},{3,u.t[a]+u.t[b]},{5,u.t[a]}},bud,1,a,b);}
int spisokQ(Ur&u,int a,int b,int bud){return vyvesti(u,{{1,0},{3,u.t[a]+u.t[b]},{5,u.t[b]},{0,u.t[b]-u.t[a]},{2,2*u.t[b]}},bud,2,a,b);}
/* ЛЕММА 23 (ITOG8, раздел 5; в письмах «лемма 9»): опора по строкам. Пара (a,b), d = t_b-t_a. J классов строк по модулю d, в которых есть известные свободные строки, I = их число; eta = -(наибольшее y среди них), 0 <= eta <= (d-I)al/I.
   Плохих мест не больше J'*k/d+h(N1)+h(N2)+C при N1+N2 = J'; C потери опорной строки и диагонали через боковые столбцы, не больше наибольшего R использованных строк. Цена половина. */
extern long KA,KB; int LEM9=getenv("LEM9")?atoi(getenv("LEM9")):1; long krZ9=0; const int I9=24;
const vector<float>& g9(int m,int I){ static vector<vector<float>> T(400*I9); auto&t=T[m*I9+I]; if(!t.empty())return t; t.assign(2*m+1,0); const double al=2+2.0/m,be=2+4.0/m,se=m%2?1:4,M=m-I,verh=I<m?M*al/I:0; const int H=I<m?64:1; vector<double> h(m+1);
  for(int c=0;c<H;c++){ const double a=verh*c/H,b=verh*(c+1)/H; double lo=-be,hi=al; if(M>0){ lo=max(lo,-2+(I*(a-al-be)-se)/M); hi=min(hi,2+(2+2*I*be-I*a)/M); } const double e1=max(0.0,-a-lo-0.5); h[0]=0; for(int N=1;N<=m;N++){ const double q=m-N,L=max({q*(2.5*lo-0.5*hi),q*(0.5*(-b-2)+1.5*lo),q*(-b-2+0.5*lo)-0.5*N*hi}); h[N]=2*N+N*e1+2.5+1.5*N*b-L; }
    for(int J=1;J<=2*m;J++){ double w=-1e18; for(int n1=max(0,J-m);2*n1<=J;n1++)w=max(w,h[n1]+h[J-n1]); t[J]=max<float>(t[J],(float)(w+1e-3)); } } return t; }
int zt9(const Ur&u,int a,int b,int z0){ const int d=u.t[b]-u.t[a]; if(!LEM9||d>LIM||d<2)return z0; const int p=u.num[a],q=u.num[b],sp=SKOP&&a==0?SGB:SG; const int J1=min(2*q+SG,2*d); int J2=2*d+1; double dob2=0; const long ys=SKOP?YS:u.t[a]; if(PROM&&p>0&&ys>=d){ J2=min<long>(2*d,2*p+sp+(2*p+sp)/(ys/d)); dob2=p+sp/2.0; }
  uint64_t m[2]={0,0}; int I=0; double w=1e18; int C=0; for(int c=0;c<u.n;c++){ if(c>a&&(SKOP?KB:0)+u.t[c]>K-1&&SG<8)break; const int r=u.t[c]%d; if(!(m[r>>6]>>(r&63)&1)){m[r>>6]|=1ull<<(r&63);I++;} C=max(C,u.R[c]); if(c<a)continue; const auto&g=g9(d,min({I,I9-1,d})); double x=J1*(double)K/d+g[J1]+C; w=min(w,x/2); if(J2<J1)w=min(w,(J2*(double)K/d+g[J2]+C)/2+dob2); } const int o=vverh(w+KR*(q+SG)); if(o<z0){krZ9++;return o;} return z0; }
double Znez(int l,int sg,int p,int q,int d,int R); double z9nez(const Ur&u,int a,int b); // цена пары отдельным кодом (ниже)
long p2n=0; void prov2(const Ur&u,int a,int b,int cena){ if(!PROV2)return; p2n++; const long s0_=YS;if(!SKOP)YS=u.t[a]; double z=min(Znez(LL,SG,u.num[a],u.num[b],u.t[b]-u.t[a],u.R[a]),z9nez(u,a,b)); YS=s0_; if(z+cena>(NOVM?THR+1e-6:CC*K+1e-6)){printf("ОШИБКА: закрытие не подтвердилось: %s пара %d %d, Z %.1f, цепочки %d\n",nabor(u).c_str(),a,b,z,cena);exit(9);}}
/* ПРАВИЛО KRAJ: у нарушителя не бывает таких свободных строк, поэтому набор закрыт при любом c.
   KRAJ=1: теоремы 6б, 6в (с дырами), 7г из recenzent3/kraj-bez-progressij.md, постоянные из текста (k >= 587).
   KRAJ=3: ещё лемма КП (промежуток под строкой), KRAJ=4: ещё лемма КП*; описаны ниже.
   KRAJ=2: ещё лемма КР (bystro/ITOG_KRAJ.md): f, f+d, f+2d и строки решётки f+jd, постоянные при данном k.
   Неизвестные строки считаются занятыми (дырами), номера и потери берутся верхние оценки: все условия в эту сторону монотонны. */
int BEZKR=getenv("BEZKR")?1:0; int BEZKP=getenv("BEZKP")?atoi(getenv("BEZKP")):0; int KRAJ=7,QMAX=0; long KA=0,KB=0; long krT=0,krL=0; map<array<int,2>,long> krR;
int KRP=getenv("KRP")?1:0;
bool kraiDyr(int H){ static map<int,bool> m; auto it=m.find(H); if(it!=m.end())return it->second; bool o=K>=587&&H>=0; for(int h0=0;h0<=H&&o;h0++)for(int h1=0;h0+h1<=H&&o;h1++)o=K-52-20.0*h0-2*((1.0+h1)*(18+8*h0)+1)-3*h0>=160; return m[H]=o;}
/* Лемма КР. Свободны f, f+d, f+2d и ещё строки f+jd; всего r номеров j >= 2, из них e чётных, ro наибольшая цена места короткого куска. Потери f и f+d не больше R1, R2, ниже f не больше i свободных.
   Запрещено, если 4e > R1 или 4r > R1+R2, хвосты хорошего класса накрывают первые 21+11(R1+R2) столбцов, и среди них не может быть занято так мало (kraiDyr). */
double mK(double q); int LEM6=getenv("LEM6")?atoi(getenv("LEM6")):1;
/* Лемма 5 (ITOG6.md): наибольшее число разностей строки (ниже i свободных, потерь не больше Rp) в N классах по модулю q. */
double Fsum(int N,double q,int i,double Rp){ if(N<=0)return 0; const double a=N*(mK(q)+1.5*i)+Rp; if(q>LIM||!LEM6||ORT)return a; const double al=2+2/q,be=2+4/q,ob=2.5*(1+(q-N)*be)+1.5*((q-N)*al+i),op=N*(q-1)*al; return min(a,min(N*(K/q+3.5+1/q)+op,N*(K/q+1.5+al+be)+op/2)+ob); }
int klN(double P,double q,int i,double Rp){ int N=1; while(N<=q&&Fsum(N,q,i,Rp)<P-1e-9)N++; return N; } // столько классов нужно, чтобы вместить P разностей
/* Кто платит за занятые столбцы у края (лемма 6): две известные строки, не сравнимые по модулю q. H их потери и непокрытые столбцы, sd насколько сдвинуть окно. */
bool plata(const Ur&u,int f,int q,double pokryto){ for(int b=1;b<u.n;b++)for(int a=0;a<b;a++){ if((u.t[b]-u.t[a])%q==0)continue; const int H=u.R[a]+u.R[b]+max(0,u.t[a]-f)+max(0,u.t[b]-f),sd=max(0,f-u.t[a]); if((H<=8||kraiDyr(H))&&pokryto>=21+11*H+sd+q)return true; } return false; }
/* ЛЕММА 6 С УТОЧНЕНИЯМИ (UT6=1). Плохие классы строки f одного знака: множество X остатков mod q. Каждая пара известных строк a < b, b-a не кратно q, у которой места хорошего класса накрывают первые 21+11H столбцов и H занятых там мало, требует двух плохих классов с разностью b-a.
   H = max(min(R_a,R_b), R_a+R_b-g) + max(0,s-1), s = (b-f)+; g потери, которые плохой кусок взял с самих строк a, b: e, если среди них f; r, если это f и f+d; иначе 0 (pervaya/ITOG_MERA3.md, раздел 3; рецензия bystro/ITOG_LEMMA6.md).
   Поэтому |X| не меньше наименьшего множества остатков, среди разностей которого есть все b-a. Для сумм так же, потери складываются: запрещено, если 2|X|e > R_f или 2|X|r > R_f+R_{f+d}. */
int UT6=getenv("UT6")?atoi(getenv("UT6")):1; long krL6=0; extern int PORCHA; double korRyad(const Ur&u,int B,int q,int Lg,double kol); int KRR=getenv("KRR")?atoi(getenv("KRR")):1; // KRR=1: короткие куски в леммах о крае по лемме 2а (ITOG7)
/* ОКНО ПЕРИОДА (ITOG8, раздел 2): per = {q, Ф, L, P}. Клетки вывода стоят от x-L до x+P, поэтому он верен для мест x крайней строки от a1+L до a2-P. Строка с отступом t видит те же места на t правее: выпадает L+t мест слева и (P-t)+ справа. WOKN=0: как раньше, по размаху. */
int WOKN=getenv("WOKN")?atoi(getenv("WOKN")):1; inline double okno(const array<int,4>&p,int t){ return p[2]+max(p[3],t); }
int nabKl(int q,uint32_t D){ if(!D)return 0; if(q>16)return 2; static unordered_map<uint64_t,int> pam; auto&o=pam[(uint64_t)q<<32|D]; if(o)return o; const uint32_t vse=(1u<<q)-1; int best=q; for(uint32_t m=1;m<=vse;m+=2){ const int c=__builtin_popcount(m); if(c>=best)continue; uint32_t raz=0; for(uint32_t x=m;x;x&=x-1){const int j=__builtin_ctz(x); raz|=((m>>j)|(m<<(q-j)))&vse;} if((raz&D)==D)best=c; } return o=best; }
int plohih(const Ur&u,int f,int q,double pokr,int e,int r,int a0,int b0){ const int n=u.n; uint32_t D=0; bool est=false; for(int b=1;b<n;b++){ const int s=max(0,u.t[b]-f); for(int a=0;a<b;a++){ const int dl=(u.t[b]-u.t[a])%q; if(!dl)continue; int g=a==a0&&b==b0?r:a==a0||b==a0?e:0; if(PORCHA==31)g*=2; const int H=max(min(u.R[a],u.R[b]),u.R[a]+u.R[b]-g)+max(0,s-1); if(pokr<21+11*H+max(0,f-u.t[a])+q+1e-6||!(H<=8||kraiDyr(H)))continue; est=true; if(q<=16)D|=1u<<dl|1u<<(q-dl); } } return !est?0:(q>16?2:nabKl(q,D))+(PORCHA==32); }
/* Тройки f, f+d, f+2d. Новая строка или лежит в решётке f+jd, или может платить (тогда f не ниже её больше чем на 10+наибольшее H): остальное уже проверено раньше. Куски разной длины (2j мест) проверяются отдельно. */
bool lem6(const Ur&u,const vector<char>&est){ const int n=u.n,last=u.t[n-1]; static long Kh=0; static int Hm=8; if(Kh!=K){Kh=K;Hm=8;while(kraiDyr(Hm+1))Hm++;}
  for(int a=0;a<n-2;a++){ const int f=u.t[a],i=u.num[a],R1=u.R[a]; const bool plat=last-f-1<=Hm; for(int b=a+1;b<n-1;b++){ const int d=u.t[b]-f,q=2*d; if(f+2*d>last||q>LIM)break; if(!est[f+2*d]||(!plat&&(last-f)%d))continue; const int l2=R1+u.R[b]; if(2*q*n<=R1)continue; const double osn=K-4.5-1.5*i-Fsum(q-1,q,i,R1)-d; if(osn<=0)continue;
      int r=0,e=0; double ro=1; for(int j=2;f+(long)j*d<=last;j++){ if(!est[f+j*d])continue; if(r)ro=max(ro,(j-2)/(double)r); r++; e+=j%2==0; if(!plat&&f+j*d<last)continue; if(2*q*e<=R1&&2*q*r<=l2)continue; const double k1=max(ro,(2*j-1)/(double)r)*l2,hv=osn-(KRR?min(k1,korRyad(u,a,q,2*j,l2)):k1); if(hv<=0)continue; const int x=plohih(u,f,q,q*hv,e,r,a,b); if(x&&(2*x*e>R1||2*x*r>l2))return true; } } }
  return false; }
/* То же с периодом (q, цена Ф) вместо тройки; vse: период новый, проверить все строки B. */
bool lem6per(const Ur&u,const array<int,4>&p,bool vse){ const int n=u.n,q=p[0],last=u.t[n-1]; if(q<2||q>LIM)return false; int Hm=8; while(kraiDyr(Hm+1))Hm++;
  for(int B=0;B<n-1;B++){ const int R=u.R[B],nB=u.num[B],f=u.t[B]; const bool plat=vse||last-f-1<=Hm; if(!plat&&(last-f)%q)continue; const double osn=K-4.5-1.5*nB-Fsum(q-1,q,nB,R)-okno(p,f); if(osn<=0)continue; int e=0; for(int g=B+1;g<n;g++){ if((u.t[g]-f)%q)continue; e++; const int i=(u.t[g]-f)/q; if((!plat&&g<n-1)||2*q*e<=R)continue; const double hv=osn-(KRR?korRyad(u,B,q,4*i,p[1]+q):(4.0*i-1)*(p[1]+q))-4.0*q*i; if(hv<=0){if(KRR)continue;break;} const int x=plohih(u,f,q,q*hv,e,0,B,-1); if(x&&2*x*e>R)return true; } }
  return false; }
bool krUsl(const Ur&u,int f,int d,int i,int R1,int R2,int r,int e,double ro){ const int l2=R1+R2; if(4*e+(PORCHA==15)<=R1&&4*r<=l2)return false; const double q=2*d;
  if(3*q*q+19<=K&&kraiDyr(l2)){ const double m=K/q+6.5*q+7-14/q,hv=K-4.5-1.5*i-(q-1)*(m+1.5*i)-R1-d-ro*l2; if(q*hv>=21+11*l2+q)return true; }
  if(!LEM6||UT6||q>LIM)return false; const double hv=K-4.5-1.5*i-Fsum((int)q-1,q,i,R1)-d-ro*l2; return hv>0&&plata(u,f,(int)q,q*hv); }
/* Лемма КП (промежуток). Строка f на высоте y >= 1 над крайней, ниже неё не больше i свободных (i >= 1). Разностей с отступом строго между 0 и y не больше i-1+sigma: остальные дали бы потери столбца a1.
   Поэтому хвостов, дошедших до нуля, не больше gt, остальные хвосты вместе не длиннее i+sigma. Значит, длинные внутренние куски разностей есть не меньше чем в W классах по модулю 2d, сумм тоже.
   Потери складываются: запрещено, если 2We > R1 или 2Wr > R1+R2. */
double mK(double q){ if(ORT&&(long)q%2==0)q/=2; double m=4*K/q+1; if(q<=LIM)m=min(m,(2.0*K+2)/q+2); if(3*q*q+19<=K){m=min(m,(2.0*K+2)/q+2); m=min(m,((long)q%2==0)?K/q+6.5*q+7-14/q:K/q+9*q+2-6.5/q);} return m; }
bool kpUsl(int d,int i,long y,int R1,int R2,int r,int e,double ro){ if(i<1||y<1)return false; const double q=2*d; const long n0=(y-1)/(2*d); if(n0<1)return false; const int us=i-1+SG; const long gt=us/n0;
  const double P=K-4.5-1.5*i-R1-(us+1)-ro*(R1+R2)-d; if(P<=0)return false; const long W=klN(P+R1,q,i,R1)-gt; return W>0&&(2*W*e>R1||2*W*r>R1+R2); }
long krP=0,krS=0;
/* Лемма КП*. Тройка f, f+d, f+2d (строки a, b набора и известная f+2d): разности строки f лежат не больше чем в l2 = R_f+R_{f+d} внутренних кусках через 2d, суммы тоже. Те же куски видны на любой строке.
   B, g любые две известные строки, g = B+2di. Каждый класс, где за промежутком есть кусок разностей не короче 4i мест, стоит i потерь строки B, для сумм тоже, и всё складывается. Запрещено, если 2Wi > R_B.
   Поправки: окно строки B сдвинуто на |t_B-f| мест, и у правого края может быть обрезано по одному куску на класс (4i*2d мест). */
bool kpSil(const Ur&u,int a,int b,int y0,const vector<char>&est,bool vse){ const int n=u.n,f=u.t[a],d=u.t[b]-f,l2=u.R[a]+u.R[b],T=u.t[n-1]; const double q=2*d; static double M[4096]; static long Mk=0; if(Mk!=K){for(int z=2;z<4096;z++)M[z]=mK(z);Mk=K;}
  for(int g=vse?1:n-1;g<n;g++)for(int B=0;B<g;B++){ const int h=u.t[g]-u.t[B]; if(h%(2*d))continue; const int i=h/(2*d),nB=u.num[B],us=nB-1+SG; if(2L*2*d*i<=u.R[B])continue; const long y=(long)y0+u.t[B],n0=(y-1)/(2*d); if(nB<1||y<1||n0<1||n0<(long)(us+2)*i)continue;
    double ro=1;int c=0; for(int j=2;j<=4*i+1&&f+(long)j*d<=T;j++)if(est[f+j*d]){if(c)ro=max(ro,(j-2)/(double)c);c++;} ro=max(ro,4.0*i/c);
    const double P=K-4.5-1.5*nB-u.R[B]-(us+1)-ro*l2-d-abs(u.t[B]-f)-4.0*h; if(P<=0)continue; const long W=min<long>(2*d,klN(P+u.R[B],q,nB,u.R[B]))-us/n0; if(W>0&&2*W*i+(PORCHA==14)>u.R[B])return true; }
  return false;}
/* Лемма КП-период. Вместо тройки: выведен период q с ценой Ф (лемма Ц2, пункт 4, клетки только известных строк). Тогда внутренних кусков через q не больше Ф (плюс q у правого края).
   B, g = B+qi известные строки. Запрещено, если 2Wi > R_B. По отражению то же верно для сумм с той же ценой. */
int PDE=1,PERV=getenv("PERV")?atoi(getenv("PERV")):3; long krQ=0; bool kpPer(const Ur&u,const array<int,4>&p,bool vse){ const int n=u.n,q=p[0]; for(int g=vse?1:n-1;g<n;g++)for(int B=0;B<g;B++){ const int h=u.t[g]-u.t[B]; if(h%q)continue; const int i=h/q,nB=u.num[B],us=nB-1+SG; if(2L*h<=u.R[B])continue;
    const long y=(long)(SKOP?KA:0)+u.t[B],n0=(y-1)/q; if(nB<1||y<1||n0<1||n0<(long)(us+2)*i)continue;
    const double P=K-4.5-1.5*nB-u.R[B]-(us+1)-(KRR?korRyad(u,B,q,4*i,p[1]+q):(4.0*i-1)*(p[1]+q))-2.0*h-okno(p,u.t[B]); if(P<=0)continue; const long W=min<long>(q,klN(P+u.R[B],q,nB,u.R[B]))-us/n0; if(W>0&&2*W*i>u.R[B])return true; }
  return false;}
/* короткие внутренние ряды отдельной записью (лемма 2а ITOG7): мест в не больше чем kol рядах одного знака на строке b, каждый короче Lg */
extern int RYAD,KORR; double kratkNez(const Ur&u,int b,int q,int Lg,double kol){ double l=(Lg-1.0)*kol; if(!KORR||Lg<2||RYAD<2)return l; const int n=u.n; set<int> T(u.t,u.t+n); auto Rr=[&](int a){int p=u.num[a];return !p?LL:SKOP||!LA?2*p+(a==0?SGB:SG):min(2*p+SG,LL+2*u.t[a]);}; for(int x=b;x<n;x++){ vector<int> I; for(int g:T)if(g>u.t[x]&&(g-u.t[x])%q==0)I.push_back((g-u.t[x])/q); if(I.empty())continue; const double a=min(2*I[0]-1,Lg-1); double y=0; for(int N=2*I[0];N<Lg;N++){int c=0;for(int i:I)c+=2*i<=N;y=max(y,(N-(2.0*I[0]-1))/c);} l=min(l,a*kol+y*Rr(x)+(x>b?u.t[x]-u.t[b]+q:0)); } return l; }
double oknoNez(const array<int,4>&p,int t){ const int sleva=p[2]+t,sprava=p[3]>t?p[3]-t:0; return sleva+sprava; }
/* PROV2: закрытие правилом ищем заново отдельной записью лемм КР, КП, КП*, КП-период: перебор всех троек и пар, целые и дробные числа без таблиц. */
long p5n=0; bool krajNez(const Ur&u){ set<int> T(u.t,u.t+u.n); int n=u.n; long k=K; auto klass=[&](int q){double m=4.0*k/q+1;if(1000L*q<=39L*(4*k+1))m=min(m,(2.0*k+2)/q+2);if(3L*q*q+19<=k){m=min(m,(2.0*k+2)/q+2);m=min(m,q%2?k/(double)q+9*q+2-6.5/q:k/(double)q+6.5*q+7-14.0/q);}return m;};
  auto R=[&](int a){int p=u.num[a];return !p?LL:SKOP||!LA?2*p+(a==0?SGB:SG):min(2*p+SG,LL+2*u.t[a]);}; auto vys=[&](int a){return (long)(SKOP?KA:0)+u.t[a];};
  auto vmest=[&](int N,int q,int p,int pot)->double{ double x=N*(klass(q)+1.5*p)+pot; if(!LEM6||1000L*q>39L*(4*k+1))return x; const double ost=q-N,A=2*(q+1.0)/q,Bt=2*(q+2.0)/q,dev=1.5*(1+ost*Bt)+(1+ost*Bt)+1.5*(ost*A+p),opora=N*(q-1)*A; return min(x,min(N*(k/(double)q+2.5+1.0/q+1)+dev+opora,N*(k/(double)q+1+(A+Bt-0.5)+1)+dev+0.5*opora)); };
  auto hvat=[&](int H){ if(H<=8)return true; for(int h0=0;h0<=H;h0++)for(int h1=0;h0+h1<=H;h1++)if(k-52-20.0*h0-2*((1.0+h1)*(18+8*h0)+1)-3*h0<160)return false; return true; };
  auto platyat=[&](int f,int q,double pokr){ for(int a=0;a<n;a++)for(int b=0;b<n;b++){ if(u.t[a]>=u.t[b]||(u.t[b]-u.t[a])%q==0)continue; int H=R(a)+R(b); if(u.t[a]>f)H+=u.t[a]-f; if(u.t[b]>f)H+=u.t[b]-f; if(hvat(H)&&pokr>=21+11*H+q+(u.t[a]<f?f-u.t[a]:0))return true; } return false; };
  auto W=[&](int B,int q,double korotkie){ int p=u.num[B]; long y=vys(B); if(p<1||y<1)return 0L; long mest=(y-1)/q; if(!mest)return 0L; int ch=p-1+SG; double P=k-4.5-1.5*p-R(B)-(ch+1)-korotkie; if(P<=0)return 0L; long w=0; while(w<=q&&vmest(w,q,p,R(B))<P+R(B)-1e-6)w++; return min<long>(w,q)-ch/mest; };
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ int f=u.t[a],d=u.t[b]-f,q=2*d; if(!T.count(f+2*d))continue; int l2=R(a)+R(b); vector<int> J;for(int j=2;f+j*d<=u.t[n-1];j++)if(T.count(f+j*d))J.push_back(j);
    auto cen=[&](int N){int c=0;for(int j:J)c+=j<=N+1;return c;}; auto hud=[&](int Nm){double z=1;for(int N=1;N<=Nm;N++)z=max(z,N/(double)cen(N));return z;};
    for(size_t s=1;s<=J.size();s++){ int jr=J[s-1],e=0;for(size_t x=0;x<s;x++)e+=J[x]%2==0; double kor=hud(2*jr-1)*l2+d; // первые s строк решётки
      if(4*e>R(a)||4*(int)s>l2){ if(LEM6&&1000L*q<=39L*(4*k+1)){ double hv=k-4.5-1.5*u.num[a]-vmest(q-1,q,u.num[a],R(a))-kor; if(hv>0&&platyat(f,q,q*hv))return true; } if(3L*q*q+19<=k&&k>=587){ bool o=true; for(int h0=0;h0<=l2;h0++){int h1=l2-h0;o&=k-52-20.0*h0-2*((1.0+h1)*(18+8*h0)+1)-3*h0>=160;} double hv=k-4.5-1.5*u.num[a]-(q-1)*(k/(double)q+6.5*q+7-14.0/q+1.5*u.num[a])-R(a)-kor; if(o&&q*hv>=21+11*l2+q)return true; } }
      long w=W(a,q,kor); if(w>0&&(2*w*e>R(a)||2*w*(long)s>l2))return true; }
    for(int g=0;g<n;g++)for(int B=0;B<g;B++){int h=u.t[g]-u.t[B];if(h%q)continue;int i=h/q; if((vys(B)-1)/q<(long)(u.num[B]-1+SG+2)*i)continue; long w=W(B,q,hud(4*i)*l2+d+abs(u.t[B]-f)+4.0*h);if(w>0&&2*w*i>R(B))return true;} }
  for(auto&p:u.per)for(int g=0;g<n;g++)for(int B=0;B<g;B++){int q=p[0],h=u.t[g]-u.t[B];if(h%q)continue;int i=h/q;if((vys(B)-1)/q<(long)(u.num[B]-1+SG+2)*i)continue;long w=W(B,q,(KRR?kratkNez(u,B,q,4*i,p[1]+q):(4.0*i-1)*(p[1]+q))+2.0*h+oknoNez(p,u.t[B]));if(w>0&&2*w*i>R(B))return true;}
  if(LEM6)for(auto&p:u.per)for(int B=0;B<n;B++){ int q=p[0],e=0; if(q<2||1000L*q>39L*(4*k+1))continue; for(int g=B+1;g<n;g++){int h=u.t[g]-u.t[B];if(h%q)continue;e++;if(4*e<=R(B))continue; double hv=k-4.5-1.5*u.num[B]-vmest(q-1,q,u.num[B],R(B))-((4.0*h/q-1)*(p[1]+q)+4.0*h+oknoNez(p,u.t[B])); if(hv>0&&platyat(u.t[B],q,q*hv))return true; } }
  for(auto&p:u.per)for(int B=0;B<n;B++)for(int tt=0;tt<n;tt++){ int q=p[0]; if((u.t[tt]-u.t[B])%q==0||3L*q*q+19>k||k<587)continue; int H=R(B)+R(tt)+abs(u.t[tt]-u.t[B]); bool o=true; for(int h0=0;h0<=H;h0++){int h1=H-h0;o&=k-52-20.0*h0-2*((1.0+h1)*(18+8*h0)+1)-3*h0>=160;} if(!o)continue;
    int e=0; for(int g=B+1;g<n;g++){int h=u.t[g]-u.t[B];if(h%q)continue;e++;if(4*e<=R(B))continue;double kor=(4.0*h/q-1)*(p[1]+q)+4.0*h+oknoNez(p,u.t[B]),kl=(q%2?k/(double)q+9*q+2-6.5/q:k/(double)q+6.5*q+7-14.0/q)+1.5*u.num[B]; if(q*(k-4.5-1.5*u.num[B]-R(B)-kor-(q-1)*kl)>=21+11*H+q)return true;} }
  return false;}
/* PROV2 для леммы 6 с уточнениями: прямой перебор. Сколько плохих классов строка f может себе позволить (T на знак), есть ли T остатков, разности которых содержат b-a для каждой принуждающей пары строк? Если нет, закрыто. Наборы остатков перебираются все, ноль не закрепляется. */
bool lem6Nez(const Ur&u){ if(!UT6||!LEM6)return false; const int n=u.n; const long k=K; if(k<587)return false; auto R=[&](int a){const int p=u.num[a]; if(!p)return LL; if(SKOP)return 2*p+(a?SG:SGB); return LA?min(2*p+SG,LL+2*u.t[a]):2*p+SG;};
  auto malo=[&](int H){ for(int x=0;x<=H&&H>8;x++)for(int y=0;x+y<=H;y++)if((double)k-52-20*x-2*((1+y)*(18+8*x)+1)-3*x<160)return false; return true; }; // занято не больше H среди первых 21+11H столбцов невозможно
  auto vmeste=[&](int q,int p,int pot){ double kl=min((4.0*k)/q+1,(2.0*k+2)/q+2); if(3L*q*q+19<=k)kl=min(kl,(q&1)?double(k)/q+9*q+2-13.0/(2*q):double(k)/q+6.5*q+7-14.0/q); const int N=q-1; const double x=N*(kl+1.5*p)+pot, A=2+2.0/q,Bt=2+4.0/q,ob=2.5*(1+Bt)+1.5*(A+p),op=N*N*A; return min(x,ob+min(N*(double(k)/q+3.5+1.0/q)+op,N*(double(k)/q+1.5+A+Bt)+op/2)); }; // разностей в q-1 классах
  auto zakryto=[&](int a0,int b0,int q,double pokr,int e,int r,int l2)->bool{ const int f=u.t[a0],Rf=R(a0); vector<int> raz; for(int a=0;a<n;a++)for(int b=0;b<n;b++){ const int x=u.t[a],y=u.t[b]; if(x>=y||(y-x)%q==0)continue; int vychet=0; if(b0>=0&&x==f&&y==u.t[b0])vychet=r; else if(x==f||y==f)vychet=e; int H=R(a)+R(b)-vychet; if(H<R(a)&&H<R(b))H=min(R(a),R(b)); if(y>f+1)H+=y-f-1; double nado=21+11.0*H+q; if(x<f)nado+=f-x; if(pokr>=nado&&malo(H))raz.push_back(y-x); } if(raz.empty())return false;
    int T=0; while(T<=q&&2*(T+1)*e<=Rf&&(b0<0||2*(T+1)*r<=l2))T++; if(T<2)return true; if(T>=q||q>16)return false; vector<int> X; function<bool(int)> est=[&](int ot){ if((int)X.size()==T){ for(int w:raz){ bool ok=false; for(int x:X)for(int y:X)ok|=(x-y-w)%q==0; if(!ok)return false; } return true; } for(int x=ot;x<q;x++){X.push_back(x);bool o=est(x+1);X.pop_back();if(o)return true;} return false; }; return !est(0); };
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ const int f=u.t[a],d=u.t[b]-f,q=2*d; if(1000L*q>39L*(4*k+1))continue; vector<int> J; bool tri=false; for(int c=0;c<n;c++)if(u.t[c]>u.t[b]&&(u.t[c]-f)%d==0){J.push_back((u.t[c]-f)/d);tri|=u.t[c]==f+2*d;} if(!tri)continue; const int l2=R(a)+R(b); int e=0; for(size_t s=0;s<J.size();s++){ e+=J[s]%2==0; double cena=1; for(int N=1;N<=2*J[s]-1;N++){int c=0;for(size_t x=0;x<=s;x++)c+=J[x]<=N+1;cena=max(cena,N/(double)c);} const double hv=k-4.5-1.5*u.num[a]-vmeste(q,u.num[a],R(a))-d-(KRR?min(cena*l2,kratkNez(u,a,q,2*J[s],l2)):cena*l2); if(hv>0&&zakryto(a,b,q,q*hv,e,(int)s+1,l2))return true; } }
  for(auto&p:u.per)for(int a=0;a<n;a++){ const int q=p[0]; if(q<2||1000L*q>39L*(4*k+1))continue; int e=0; for(int c=a+1;c<n;c++){ const int h=u.t[c]-u.t[a]; if(h%q)continue; e++; const double hv=k-4.5-1.5*u.num[a]-vmeste(q,u.num[a],R(a))-(KRR?kratkNez(u,a,q,4*(h/q),p[1]+q):(4.0*h/q-1)*(p[1]+q))-4.0*h-oknoNez(p,u.t[a]); if(hv>0&&zakryto(a,-1,q,q*hv,e,0,0))return true; } }
  return false; }
/* Независимая запись правил П и П2 (ITOG5.md, раздел 4): все пары, без отбора лучших, длина куска ищется прямым просмотром m = 1, 2, ... */
bool krajNez2(const Ur&u){ const int n=u.n; const long k=K; auto potPlus=[&](int a,int b)->long{ // классов, где пара (a,b) не работает в нужную сторону
    const bool nizko=(SKOP?KB:0)+u.t[b]<=k-1; const long sg=nizko?SG:8; const long na=u.num[a],nb=u.num[b]; if(na==0)return nb+sg; long z=na+nb+sg; if(nizko){long R=SKOP||!LA?2*na+SG:min<long>(2*na+SG,LL+2L*u.t[a]); z=min(z,nb-a+R+SG-LL);} return z; };
  for(auto&P:u.per){ const long q=P[0],kus=P[1]+q; // кусков не больше kus
    const double klass=q==1?1e9:min({4.0*k/q+1,(2.0*k+2)/q+2,3*q*q+19>k?1e18:q&1?k/(double)q+9.0*q+2-6.5/q:k/(double)q+6.5*q+7-14.0/q});
    if(1000L*q<=39L*(4*k+1))for(int b=1;b<n;b++)for(int a=0;a<b;a++){ long h=u.t[b]-u.t[a]; if(h%q)continue; long i=h/q,N=potPlus(a,b); if(N>=h)continue; double D=k-4.5-1.5*u.num[a]-oknoNez(P,u.t[a]); double luchshe=1e18; for(long s=0;s<q&&s*i<=N;s++){ double ost=D-(s?s*(klass+1.5*u.num[a])+u.R[a]:0); if(ost<=0){luchshe=0;break;} double C=N-s*i,sred=q==1?i+min<double>(C,i-1):min<double>(2*i-1,i+(klass+1.5*u.num[a]+u.R[a])*C/ost); luchshe=min(luchshe,s+ost/sred);} if(luchshe>kus)return true; }
    const double D=k-4.5-1.5*u.num[0]-oknoNez(P,0); struct Q{long s,h,N,L;}; vector<Q> v; for(int b=1;b<n;b++)for(int a=0;a<b;a++){long h=u.t[b]-u.t[a];v.push_back({u.t[a]+u.t[b],h,potPlus(a,b),h/std::gcd(h,q)});}
    auto vv=[](long m,long L){return m<=0?0L:(m-1)/L+1;}; for(long m=2;D>(double)kus*(m-1)&&m<=4000;m++)for(auto&A:v){ const long o1=m-A.N*vv(m,A.L); if(o1<=0)continue;
        for(int h=0;h<n;h++){long w=A.s-2L*u.t[h];if(w%q==0&&o1-labs(w/q)>u.R[h])return true;}
        for(auto&B:v){ if(&A==&B)continue; const long o2=o1-B.N*vv(m,B.L); if(o2<=0)continue; for(auto&C:v)for(int zn:{1,-1}){ long w=zn*C.h-(A.s-B.s); if(w%q)continue; long l=labs(w/q); if(o2-l>C.N*vv(max(1L,m-l),C.L))return true; } } } }
  return false; }
extern int RYAD; int KORR=getenv("KORR")?atoi(getenv("KORR")):1; /* KORR=1: короткие ряды по потерям (korRyad, лемма 2а ITOG7). Правило Р отдельной записью (ITOG7.md): все модули, строки B и g, все отборы длинных рядов. */
bool ryadNez(const Ur&u){ const int n=u.n; const long k=K; set<int> T(u.t,u.t+n); auto Rr=[&](int a){int p=u.num[a];return !p?LL:SKOP||!LA?2*p+(a==0?SGB:SG):min(2*p+SG,LL+2*u.t[a]);};
  auto kratk=[&](int b,int q,int Lg,double kol){ return kratkNez(u,b,q,Lg,kol); };
  struct Sv{int q,f,d,l2;double fi;array<int,4> p;}; vector<Sv> sv; for(int f:T)for(int g:T)if(g>f&&T.count(2*g-f)){ int a=0,b=0; while(u.t[a]!=f)a++; while(u.t[b]!=g)b++; sv.push_back({2*(g-f),f,g-f,Rr(a)+Rr(b),0,{}}); } for(auto&p:u.per)sv.push_back({p[0],0,0,0,(double)p[1]+p[0],p});
  for(auto&c:sv){ const int q=c.q; if(q<1||1000L*q>39L*(4*k+1))continue; const double A=2*(q+1.0)/q,Bt=2*(q+2.0)/q;
    for(int b=0;b<n;b++){ const int p=u.num[b]; double kl=min(4.0*k/q+1,(2.0*k+2)/q+2); if(3L*q*q+19<=k)kl=min(kl,q%2?k/(double)q+9.0*q+2-6.5/q:k/(double)q+6.5*q+7-14.0/q);
      auto em=[&](int N)->double{ if(!N)return 0; double x=min(N*(kl+1.5*p)+Rr(b),k+4.5+1.5*p); if(!LEM6)return x; const double o=q-N,dev=2.5*(1+o*Bt)+1.5*(o*A+p),op=N*(q-1)*A; return min({x,N*(k/(double)q+3.5+1.0/q)+dev+op,N*(k/(double)q+1.5+A+Bt)+dev+op/2}); }; vector<double> e2(2*q+1,0); for(int x=0;x<=q;x++)for(int y=0;y<=q;y++)e2[x+y]=max(e2[x+y],em(x)+em(y));
      vector<int> I; for(int g:T)if(g>u.t[b]&&(g-u.t[b])%q==0)I.push_back((g-u.t[b])/q); // ряды на B
      vector<array<int,2>> ot{{-1,1}}; for(int x=0;x<n;x++){ int s=0; for(int g:T)if(g>u.t[x]&&(g-u.t[x])%q==0){ s++; int J=Rr(x)/s,Lg=4*((g-u.t[x])/q); if(u.t[x]!=u.t[b])Lg+=abs(u.t[x]-u.t[b])/q+1; if(u.t[b]>u.t[x])J+=2*min(q,u.t[b]-u.t[x]); ot.push_back({J,Lg}); } }
      for(auto&oo:ot){ const int s=oo[0]>=0,Lg=oo[1]; int J; double kor; if(c.d){ const int svd=min(q,max(0,u.t[b]-c.f)); J=s?oo[0]:2*(c.l2+svd); double ro=0; for(int N=1;N<Lg;N++){int cc=0;for(int j=2;j<=N+1;j++)cc+=T.count(c.f+j*c.d);ro=max(ro,N/(double)cc);} kor=min(ro*c.l2,kratk(b,q,Lg,c.l2))+c.d+abs(u.t[b]-c.f)+(Lg-1.0)*svd; } else { J=s?oo[0]:2*(int)c.fi; kor=min((Lg-1)*c.fi,kratk(b,q,Lg,c.fi))+oknoNez(c.p,u.t[b]); }
        for(int g=b+1;g<n;g++){ const int h=u.t[g]-u.t[b],i0=h/q; if(!i0)continue; int om=1; while((long)om*h%q)om++; const int N2=2*u.num[g]+((SKOP?KB:0)+u.t[g]<=k-1?SG:8)+Rr(b); const long y=(SKOP?KA:0)+u.t[b]; const int nizh=2*p+(SKOP&&b==0?SGB:SG); bool zak=true;
          for(int f=0;f<=2*q&&(long)f*i0<=N2&&zak;f++){ const int dl=(om>1?2*(q/om)*(om/2):0)+f; double ost=N2-f*i0; ost=om>1?ost:ost*(1+J)+(double)J*i0; ost+=2*kor; const int kr=i0+(om>1); const int F=min(2*q,dl+(om>1?J:0)); double v=e2[F]+(2.0*q-F)*kr+ost; if(y>=q){ const int hv=nizh/(y/q); if(hv<2*q)v=min(v,e2[min(2*q,om>1?min(dl,hv)+J:min(f,hv+J))]+(double)hv*kr+nizh+ost); } if(v>=2*k-1e-7)zak=false; }
          if(!zak&&RYAD>=2){ const double by=Rr(g)+N2+2*kor,gr=2.0*k+18-q*em(1); long us=(long)floor((gr-h)/q); if(us>i0)us=i0; if(us>=1){ zak=true; for(long f=0;f<=2*q&&f*us<=by&&zak;f++)if(e2[(int)min<long>(2*q,2*J+f)]+by-f*us+2*kor>=2*k-1e-7)zak=false; } }
          if(zak)return true; } } } }
  return false; }
bool kraj0(const Ur&u); bool kraj(const Ur&u){ bool z=kraj0(u); if(z&&PROV2){ long t=krT; static long tp=0; if(t!=tp){tp=t;return z;} p5n++; if(!krajNez(u)&&!lem6Nez(u)&&!krajNez2(u)&&!ryadNez(u)){printf("ОШИБКА: закрытие правилом KRAJ не подтвердилось, набор %s\n",nabor(u).c_str());exit(9);} } return z; }
/* Лемма КР-период. Период (q, Ф), строка B, выше неё известны e строк B+q*i, наибольшее i. Есть известная строка t, не сравнимая с B по модулю q. Тогда плохих классов не меньше 4, каждый стоит e потерь строки B. Запрещено, если 4e > R_B
   и хвосты хороших классов накрывают первые 21+11H столбцов, H = R_B+R_t+|t-B|. Промежуток под строкой не нужен. */
long krV=0; bool krPer(const Ur&u,const array<int,4>&p,bool vse=true){ const int n=u.n,q=p[0]; if(q<2)return false; if(UT6&&LEM6&&lem6per(u,p,vse)){krL6++;return true;} const bool st=3L*q*q+19<=K; if(!st&&(q>LIM||!LEM6))return false; const double m=q%2?K/(double)q+9*q+2-6.5/q:K/(double)q+6.5*q+7-14.0/q;
  for(int B=0;B<n-1;B++){ const int R=u.R[B],nB=u.num[B]; int e=0,i=0; for(int g=B+1;g<n;g++)if((u.t[g]-u.t[B])%q==0){e++;i=(u.t[g]-u.t[B])/q;if(4*e>R)break;} if(4*e+(PORCHA==15)<=R||!e)continue;
    if(LEM6&&!UT6&&q<=LIM){ const double hv=K-4.5-1.5*nB-Fsum(q-1,q,nB,R)-(4.0*i-1)*(p[1]+q)-4.0*q*i-okno(p,u.t[B]); if(hv>0&&plata(u,u.t[B],q,q*hv))return true; } if(!st)continue;
    int H=INT_MAX; for(int t=0;t<n;t++)if((u.t[t]-u.t[B])%q)H=min(H,R+u.R[t]+abs(u.t[t]-u.t[B])); if(H==INT_MAX||H>200||!kraiDyr(H))continue;
    const double hv=K-4.5-1.5*nB-R-(4.0*i-1)*(p[1]+q)-4.0*q*i-okno(p,u.t[B])-(q-1)*(m+1.5*nB); if(q*hv>=21+11*H+q)return true; }
  return false;}
/* ПРАВИЛО П (recenzent4/ITOG5.md): период q с ценой Ф, известные строки p < j, t_j-t_p = q*i. Кусков разностей через q не больше Ф+q.
   Классов по модулю q*i, где на строке p есть пара разностей через q*i, не больше N. Если разностей слишком много для такого числа кусков, набор закрыт. */
long krN=0; map<int,long> krNq; int NKR=1; bool novPer(const Ur&u,const array<int,4>&P){ if(!NKR)return false; const int n=u.n,q=P[0]; const double E=P[1]+q; if(q>LIM)return false; const double tr3=3.0*q*q+19; /* третье число леммы К законно с k >= tr3 */
  for(int j=1;j<n;j++)for(int p=0;p<j;p++){ const int h=u.t[j]-u.t[p]; if(h%q)continue; const long i=h/q; const bool nizko=(long)(SKOP?KB:0)+u.t[j]<=K-1; const int sg=nizko?SG:8; const int np=u.num[p],nj=u.num[j]; long N=p==0&&np==0?nj+sg:nj+np+sg; if(nizko&&np>0)N=min<long>(N,nj-p+u.R[p]+SG-LL); if(h<=N)continue;
    /* Окно: слева выпадает μ+t_p мест, справа μ-t_p, если это больше нуля. Второе k: до излома k* леммы К (второе её число сравнивается с третьим) правило по k может слабеть, дальше только крепнет;
       поэтому, чтобы ответ годился для всех k >= K, проверяем K и k*. */
    auto godno=[&](double kk){ const double m=q==1?1e9:min({4*kk/q+1,(2*kk+2)/q+2,kk<tr3?1e18:q%2?kk/q+9.0*q+2-6.5/q:kk/q+6.5*q+7-14.0/q}); const double T=kk-4.5-1.5*np-okno(P,u.t[p]);
      for(long s=0;s<q&&s*i<=N;s++){ const double Ts=T-(s?s*(m+1.5*np)+u.R[p]:0); if(Ts<=0)return false; const double C=N-s*i; double sh; if(q==1)sh=i+min<double>(C,i-1); else {const double Mu=m+1.5*np+u.R[p]; sh=i+min<double>(i-1,Mu*C/Ts);} if(s+Ts/sh<=E+1e-9)return false; } return true; };
    const double kIzlom=q%2?9.0*q*q-8.5:6.5*q*q+5*q-16; if(godno(K)&&(q==1||kIzlom<=K||godno(kIzlom)))return true; }
  return false;}
/* ПРАВИЛО П2: в куске разностей через q длины m всего m-1 не хватает... см. recenzent4/ITOG5.md. Кусок длины m* невозможен, тогда разностей не больше (Ф+q)(m*-1). */
long krM=0; map<int,long> krMq; int NP2=10; int mzv(const Ur&u,const array<int,4>&P,int mmax){ const int n=u.n,q=P[0]; struct Pa{int s,h,N,L;}; static Pa v[NM*NM/2]; int c=0; for(int j=1;j<n;j++)for(int p=0;p<j;p++){ const int h=u.t[j]-u.t[p],g=__gcd(h,q); const bool nizko=(long)(SKOP?KB:0)+u.t[j]<=K-1; const int sg=nizko?SG:8,np=u.num[p],nj=u.num[j]; long N=np==0?nj+sg:nj+np+sg; if(nizko&&np>0)N=min<long>(N,nj-p+u.R[p]+SG-LL); v[c++]={u.t[j]+u.t[p],h,(int)N,h/g}; }
  static int id[NM*NM/2]; for(int i=0;i<c;i++)id[i]=i; const int k1=min(c,NP2); partial_sort(id,id+k1,id+c,[&](int x,int y){return v[x].N*(long)v[y].L<v[y].N*(long)v[x].L;});
  int best=mmax+1; auto resh=[&](int l,int N1,int L1,int N2,int L2,int N3,int L3,int R){ int m=1; while(m<best){ long need=(long)l+(long)N1*((m+L1-1)/L1)+(L2?(long)N2*((m+L2-1)/L2):0)+(L3?(long)N3*((max(1,m-l)+L3-1)/L3):0)+R+1; if(need<=m){best=m;return;} if(need>=best)return; m=need; } };
  for(int x=0;x<k1;x++){ const Pa&A=v[id[x]]; if(A.N>=A.L)continue; for(int h=0;h<n;h++){int w=A.s-2*u.t[h]; if(w%q==0)resh(abs(w/q),A.N,A.L,0,0,0,0,u.R[h]);}
    for(int y=0;y<k1;y++){ if(y==x)continue; const Pa&B=v[id[y]]; if(B.N>=B.L||A.N+B.N+2>=best)continue; const int cc=A.s-B.s; for(int z=0;z<c;z++){ const Pa&C=v[z]; if(C.N>=C.L)continue; if((C.h-cc)%q==0)resh(abs((C.h-cc)/q),A.N,A.L,B.N,B.L,C.N,C.L,0); if((C.h+cc)%q==0)resh(abs((C.h+cc)/q),A.N,A.L,B.N,B.L,C.N,C.L,0); } } }
  return best; }
bool nov2(const Ur&u,const array<int,4>&P){ if(NP2<=0)return false; const double T=K-4.5-1.5*u.num[0]-okno(P,0); if(T<=0)return false; const long E=P[1]+P[0]; const int mmax=(int)min(4000.0,ceil(T/E)-1+1e-9); if(mmax<2)return false; const int m=mzv(u,P,mmax); return m<=mmax&&T>(double)E*(m-1)+1e-6; }
/* ПРАВИЛО Р (ряды; ITOG7.md). Модуль q, строка B, её разностей и сумм вместе не меньше 2K. По классам mod q они стоят рядами: ряды от своего края, длинные внутренние (не больше J на оба знака), короткие внутренние (мест не больше Sh на знак).
   Строка g = B+h: подклассов mod h, где на B есть пара одного знака через h, не больше N2. Поэтому длинный ряд от края бывает не больше чем в половине классов каждого круга r -> r+h (если круг из одного класса, то ни в одном), кроме f полных. */
long krRy=0; int RYAD=getenv("RYAD")?atoi(getenv("RYAD")):2; bool RPECH=false; struct RL{double w;string s;}; vector<RL> rLuch;
bool ryadProv(const Ur&u,int B,int q,double Sh,int J,int novaya){ const int n=u.n,nB=u.num[B]; const long y=(long)(SKOP?KA:0)+u.t[B]; if(q>LIM||q<1)return false; static vector<double> C; C.assign(q+1,0); for(int a=1;a<=q;a++)C[a]=min(Fsum(a,q,nB,u.R[B]),K+4.5+1.5*nB);
  const int sB=SKOP&&B==0?SGB:SG; auto C2=[&](int F){ double c=0; for(int a=max(0,F-q);a<=min(F,q);a++)c=max(c,C[a]+C[F-a]); return c; };
  for(int g=max(B+1,novaya);g<n;g++){ const int h=u.t[g]-u.t[B],i0=h/q; if(i0<1)continue; const int om=q/__gcd(h,q),sg=(SKOP?KB:0)+u.t[g]<=K-1?SG:8,N2=2*u.num[g]+sg+u.R[B],ed=om>1?1:0; const int F0=om>1?2*(q/om)*(om/2):0,Jk=om>1?J:0; if(!RPECH&&N2/i0>=2*q&&(RYAD<2||y<q))continue; /* все классы могут быть полными: строк до g слишком много */ int hv=2*q; double bl=0; if(y>=q){hv=min<long>(hv,(2*nB+sB)/(y/q));bl=2*nB+sB;} double w=0;
    for(int f=0;f<=min(2*q,N2/i0);f++){ const double ost=(double)(N2-f*i0)*(om==1?1+J:1)+(om==1?(double)J*i0:0)+2*Sh; const int F=min(2*q,F0+Jk+f); double v=C2(F)+(double)(2*q-F)*(i0+ed)+ost; if(hv<2*q){ const int Fh=min(2*q,om>1?min(F0+f,hv)+Jk:min(f,hv+J)); v=min(v,C2(Fh)+(double)hv*(i0+ed)+bl+ost); } w=max(w,v); if(w>=2*K&&!RPECH&&RYAD<2)break; }
    if(RYAD>=2){ const int Rg=u.R[g]; const double smin=2.0*K+18-q*C[1],bud=Rg+N2+2*Sh; const long us=min<long>(i0,(long)floor((smin-h)/q)); if(us>=1){ double w2=0; for(int f=0;f<=min<long>(2*q,(long)(bud/us));f++)w2=max(w2,C2(min(2*q,2*J+f))+bud-(double)f*us+2*Sh); w=min(w,w2); } }
    if(RPECH){char x[240];snprintf(x,240,"w/2k=%.3f B=%d q=%d J=%d Sh=%.0f g=%d i0=%d krug %d N2=%d hv=%d",w/(2*K),u.t[B],q,J,Sh,u.t[g],i0,om,N2,hv);rLuch.push_back({w,x});continue;} if(w<2*K-1e-6)return true; }
  return false; }
/* korRyad ниже */
double korRyad(const Ur&u,int B,int q,int Lg,double kol){ double best=(Lg-1.0)*kol; if(!KORR||Lg<=1||RYAD<2)return best; for(int b=B;b<u.n-1;b++){ int I[NM],m=0; for(int g=b+1;g<u.n;g++)if((u.t[g]-u.t[b])%q==0)I[m++]=(u.t[g]-u.t[b])/q; if(!m)continue; const double y0=2*I[0]-1; double y=0; int c=0; for(int N=2*I[0];N<Lg;N++){ while(c<m&&2*I[c]<=N)c++; y=max(y,(N-y0)/c); } const double dob=b>B?u.t[b]-u.t[B]+q:0; best=min(best,min<double>(y0,Lg-1)*kol+y*u.R[b]+dob); } return best; } // kol рядов одного знака, каждый короче Lg
bool ryady(const Ur&u){ const int n=u.n; static vector<char> est(1<<15,0); for(int i=0;i<n;i++)est[u.t[i]]=1; bool z=false; const int last=u.t[n-1];
  auto bazy=[&](int q,auto korot,int vsego,int nov,int f){ struct O{int J,Lg,Bz;}; static vector<O> v; v.clear(); // отборы длинных рядов: J внутренних не короче Lg мест по потерям строки Bz; те же ряды видны на любой строке B
    for(int b=0;b<n-1;b++){ int s=0; for(int g=b+1;g<n;g++){ const int h=u.t[g]-u.t[b]; if(h%q)continue; s++; const int J=u.R[b]/s; if(!v.empty()&&v.back().Bz==b&&v.back().J==J)continue; v.push_back({J,4*(h/q),b}); if(J==0)break; } }
    for(int B=0;B<n-1&&!z;B++){ if(ryadProv(u,B,q,korot(1,B),2*(vsego+(f<0?0:min(q,max(0,u.t[B]-f)))),nov)){z=true;return;} vector<pair<int,int>> w; for(auto&o:v){ const int sd=u.t[B]-u.t[o.Bz]; w.push_back({o.J+(sd>0?2*min(q,sd):0),o.Lg+(sd?abs(sd)/q+1:0)}); } sort(w.begin(),w.end()); int l=INT_MAX; for(auto&x:w){ if(x.second>=l)continue; l=x.second; if(ryadProv(u,B,q,korot(x.second,B),x.first,nov)){z=true;return;} } } };
  static vector<int> skolko; skolko.assign(last+1,0); for(int a=0;a<n-2&&!z;a++)for(int b=a+1;b<n-1&&!z;b++){ const int f=u.t[a],d=u.t[b]-f; if(f+2*d>last||2*d>LIM)break; if(est[f+2*d]&&++skolko[d]>2)continue; /* для каждого шага две самые низкие тройки */ if(!est[f+2*d])continue; const int l2=u.R[a]+u.R[b];
    bazy(2*d,[&](int Lg,int B){ double ro=0; if(Lg>1){ int c=0; ro=1; for(int j=2;j<=Lg&&f+(long)j*d<=last;j++)if(est[f+j*d]){if(c)ro=max(ro,(j-2)/(double)c);c++;} ro=max(ro,(Lg-1.0)/max(1,c)); } return min(ro*l2,korRyad(u,B,2*d,Lg,l2))+d+abs(u.t[B]-f)+(Lg-1.0)*min(2*d,max(0,u.t[B]-f)); },l2,1,f); }
  for(auto&p:u.per){ if(z)break; const int q=p[0]; bazy(q,[&](int Lg,int B){ return korRyad(u,B,q,Lg,p[1]+q)+okno(p,u.t[B]); },p[1]+q,1,-1); }
  for(int i=0;i<n;i++)est[u.t[i]]=0; if(z)krRy++; return z; }
/* Запреты плотных начал (recenzent5/ITOG5.md, рецензия recenzent2/ITOG_TROJKI.md): у края с потерями крайней строки не больше LL строки 0,a,b не свободны сразу при K не меньше порога.
   Только основной разбор: нижняя строка должна быть крайней. Пороги: больший из двух (автор и рецензент); непроверенные 0,1,7; 0,4,6; 0,2,7,9; 0,3,9,10; 0,4,6,10 не взяты. TROJ=0 выключает. */
const int TROJ=getenv("TROJ")?atoi(getenv("TROJ")):2; long krZ=0; const int ZTR[][4]={{1,2,587,587},{1,3,587,587},{2,3,587,587},{1,4,587,587},{2,4,587,587},{3,4,587,587},{1,5,587,587},{4,5,587,587},{2,5,587,607},{3,6,587,587},{3,5,632,720},{2,6,591,615}}, ZCH[][3]={{1,6,7},{1,6,8},{1,6,9},{1,7,8},{1,7,9},{1,8,9},{2,5,6},{2,5,7},{2,5,8},{2,5,9},{2,6,7},{2,6,8},{2,6,9},{2,6,10},{2,7,8},{2,8,9},{2,9,10},{3,5,7},{3,5,8},{3,5,9},{3,7,8},{3,7,9},{3,8,9},{3,9,10},{4,6,7},{4,6,8},{4,6,9},{4,7,8},{4,7,9},{4,8,9},{5,6,7},{5,6,8},{5,6,9},{5,7,8},{5,7,9},{5,8,9},{6,7,8},{6,7,9},{6,8,9},{7,8,9}};
const int ZTOCH[][4]={{2,5,587,587},{2,7,587,587},{3,5,587,587},{5,6,587,587},{6,7,587,587},{7,8,587,587},{8,9,587,587},{9,10,587,587},{5,7,9999999,592}}; // ровно первые три свободные строки 0,a,b (num 1 и 2): только теорема Е (ryadom-dve.md), столбцы: k для случая (2,4), k для (3,3); a = 1: b от 2 до 189
bool zapret(const Ur&u){ if(!TROJ||SKOP||u.n<3||u.t[0]!=0||LL>3||K<587)return false; if(TROJ>=2&&u.num[1]==1&&u.num[2]==2){ const int a=u.t[1],b=u.t[2]; if(a==1&&b<=189)return true; for(auto&z:ZTOCH)if(a==z[0]&&b==z[1]&&K>=(LL<=2?z[2]:z[3]))return true; } bool e[11]={}; for(int i=0;i<u.n;i++)if(u.t[i]<=10)e[u.t[i]]=true;
  for(auto&z:ZTR)if(e[z[0]]&&e[z[1]]&&K>=(LL<=2?z[2]:z[3]))return true; for(auto&z:ZCH)if(e[z[0]]&&e[z[1]]&&e[z[2]])return true; return false; }
bool kraj0(const Ur&u){ if(!KRAJ)return false; int n=u.n; if(zapret(u)){krT++;krZ++;return true;} if(RYAD&&n>=3&&ryady(u))return true; if(KRAJ>=7)for(auto&p:u.per){if(novPer(u,p)){krN++;krNq[p[0]]++;return true;}if(nov2(u,p)){krM++;krMq[p[0]]++;return true;}} if(KRAJ>=5&&!BEZKP)for(auto&p:u.per){if(kpPer(u,p,false)){krQ++;if(KRP)krR[{3000+p[0],0}]++;return true;} if(KRAJ>=6&&!BEZKR&&krPer(u,p,false)){krV++;return true;}} if(n<3)return false; static vector<char> est(1<<15,0); const int last=u.t[n-1]; bool z=false; if(!SKOP&&!BEZKR&&last<=108){ /* Lean zanyato_bolshe (k >= 587): среди линий 0..20+11s занято больше s, s <= 8 */ for(int s=0,i=0;s<=8;s++){ while(i<n&&u.t[i]<=20+11*s)i++; if(i>=21+10*s){krT++;return true;} } }
  for(int i=0;i<n;i++)est[u.t[i]]=1;
  if(UT6&&LEM6&&!BEZKR&&KRAJ>=2&&!BEZKP&&lem6(u,est)){z=true;krL6++;}
  for(int a=0;a<n-2&&!z;a++){ const int i=u.num[a],f=u.t[a];
    // 6б и 6в: d = 1
    if(!BEZKR&&est[f+1]&&est[f+2]){ if(i==0&&!SKOP&&n>=12){bool o=true;for(int j=0;j<12;j++)o&=est[j];if(o){z=true;krT++;break;}}
      static const int IM[9]={19,12,8,5,4,3,2,1,0}; int dyr=0; for(int j=0;j<=21+4*i+8;j++){ if(!est[f+j])dyr++; if(dyr>8||i>IM[dyr])break; if(j+1>=21+4*i+dyr){z=true;krT++;break;} } if(z)break; }
    // 7г: d = 2, 3, 4 от строки 0
    if(!BEZKR&&i==0&&!SKOP&&a==0)for(int d=2;d<=4&&!z;d++){ bool o=true;for(int j=0;j<=34&&o;j++)o=est[d*j];if(o){z=true;krT++;} }
    if(z||KRAJ<2||BEZKP)continue;
    if(KRAJ>=4)for(int b=a+1;b<n-1&&!z;b++){ const int d=u.t[b]-f; if(f+2*d>last)break; if(!est[f+2*d])continue; if(kpSil(u,a,b,SKOP?KA:0,est,(last-f)%d==0)){z=true;krS++;if(KRP)krR[{2000+d,0}]++;} }
    for(int b=a+1;b<n-1&&!z;b++){ const int d=u.t[b]-f; if(f+2*d>last)break; if((last-f)%d||!est[f+2*d])continue; // новая строка лежит в решётке
      int r=0,e=0,jp=0;double ro=1; for(int j=2;f+(long)j*d<=last;j++)if(est[f+j*d]){ if(r)ro=max(ro,(j-2)/(double)r); r++;e+=j%2==0;jp=j; } ro=max(ro,(2*jp-1)/(double)r);
      if(!BEZKR&&krUsl(u,f,d,i,u.R[a],u.R[b],r,e,ro)){z=true;krL++;if(KRP)krR[{d,r+2}]++;} else if(KRAJ>=3&&kpUsl(d,i,(SKOP?KA:0)+f,u.R[a],u.R[b],r,e,ro)){z=true;krP++;if(KRP)krR[{1000+d,r+2}]++;} } }
  for(int i=0;i<n;i++)est[u.t[i]]=0; return z;}
long krT9=0,p9n=0; bool prov9(const Ur&u){ if(!PROV2)return true; p9n++; const int n=u.n; const long s0=YS; auto Zz=[&](int a,int b){ if(!SKOP)YS=u.t[a]; double z=min(Znez(LL,SG,u.num[a],u.num[b],u.t[b]-u.t[a],u.R[a]),z9nez(u,a,b)); YS=s0; return z; }; double l=1e18; for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){ const double x=Zz(a,b); const NM3 w=NsumM(u,u.t[a]+u.t[b],u.t[n-1]); if(w.b<BESK)l=min(l,x+w.c+u.num[n-1]-u.num[b]); for(int c=b+1;c<n;c++)l=min(l,u.R[a]+x+Zz(a,c)+Zz(b,c)); } if(l>THR+1e-6){printf("ОШИБКА: закрытие ценами леммы 9 не подтвердилось: %s, %.1f\n",nabor(u).c_str(),l);exit(9);} return true; }
bool zakryt(const Ur&par,Ur&u){ if(kraj(u))return true; // медленная проверка набора u (новая строка последняя); тройки и пары с N родителя уже проверены
  medl++; int n=u.n; u.ist=par.ist; u.W=par.W; u.MW=par.MW; u.MR=par.MR; u.pst=par.pst; u.ist.push_back({2*u.t[n-1],u.R[n-1],-u.t[n-1],u.t[n-1]});
  if(perenos(u)){zak_per++;return true;}
  modul(par,u);
  if(LEM9){ /* правило Т с новыми ценами: тройки с новой строкой */ static int zz[NM][NM]; for(int b=1;b<n;b++)for(int a=0;a<b;a++)zz[a][b]=zt9(u,a,b,zt(u,a,u.num[b])[u.t[b]-u.t[a]]); for(int q=1;q<n-1;q++)for(int p=0;p<q;p++)if(u.R[p]+zz[p][q]+zz[p][n-1]+zz[q][n-1]<=THR){krT9++;return prov9(u);} for(int b=1;b<n;b++)for(int a=0;a<b;a++){ const NM3 x=NsumM(u,u.t[a]+u.t[b],u.t[n-1]); if(x.b<BESK&&x.c+u.num[n-1]-u.num[b]+zz[a][b]<=THR){krT9++;return prov9(u);} } }
  struct P{int a,b,z;}; static thread_local vector<P> v; v.clear(); vector<P> w;
  for(int b=1;b<n;b++)for(int a=0;a<b;a++){ if(!mozhet(u,a,b))continue; int z=zt9(u,a,b,zt(u,a,u.num[b])[u.t[b]-u.t[a]]); int N=Nsum(u,u.t[a]+u.t[b]); if(N<=3*u.R[a])continue; v.push_back({a,b,z});}
  sort(v.begin(),v.end(),[](const P&x,const P&y){return x.z<y.z;}); vector<P> vv=v;
  bool nov=false; int pop=0;
  for(auto&x:vv){ if(x.z+20>THR||++pop>POPYT)break; const int bud=THR-x.z,si=u.t[x.a]+u.t[x.b];
    if(!LV||NOVM){ int f=cepochka(u,x.a,x.b,LAM>0?bud/(NOVM?1:2):-1); if(f<0)continue; const int kr=kraiCep(u,x.b); if(x.z+f+kr<=THR){prov2(u,x.a,x.b,f+kr);zak_cep++;return true;} u.ist.push_back({si,f,KLL,KLR});nov=true; continue;}
    int N=Nsum(u,si),fp=spisokP(u,x.a,x.b,bud); int ist=fp<0?BESK:fp+u.R[x.a]; if(fp<0||fp>N)fp=N; if(fp<bud){ int fq=spisokQ(u,x.a,x.b,bud-fp); if(fq<0||fq>N)fq=N; if(fp+fq<=bud){prov2(u,x.a,x.b,fp+fq);zak_cep++;return true;} }
    if(ist<N&&ist<=((THR-ZMIN)/(NOVM?1:2))){u.ist.push_back({si,ist});nov=true;} }
  if(nov&&ET2&&perenos(u)){zak_per++;return true;}
  if(!ET3)return false;
  for(auto&x:vv){ if(x.z+20<=THR)continue; int si=u.t[x.a]+u.t[x.b]; int N=Nsum(u,si); if(N<200)continue; int f=cepochka(u,x.a,x.b); if(f<0||f>=N)continue; u.ist.push_back({si,f,KLL,KLR}); if(perenos(u)){zak_per++;return true;}}
  return false;}
long pobN=0; bool pob(const Ur&u){ if(PROV2){ pobN++; if(!krajNez(u)&&!lem6Nez(u)&&!krajNez2(u)&&!ryadNez(u)){ printf("ОШИБКА: закрытие в obogatit не подтвердилось, набор %s\n",nabor(u).c_str()); exit(9);} } return true; }
int MPR=8,DALN=45,DAL2=70; bool PRYZH=true,PERIOD=true; long prygnul=0,periodov=0;
// Для открытого набора: источники от цепочек коротких пар и периоды (лемма 4(4)); true: набор закрылся
bool obogatit(Ur&u){ if(u.n<3||!PERIOD)return false; int n=u.n; bool nov=false; int pop=0; struct P{int a,b,d;}; vector<P> v;
  for(int b=1;b<n;b++)for(int a=0;a<b;a++)if(mozhet(u,a,b)){int N=Nsum(u,u.t[a]+u.t[b]);if(N>8*u.R[n-1])v.push_back({a,b,u.t[b]-u.t[a]});}
  sort(v.begin(),v.end(),[](const P&x,const P&y){return x.d<y.d;});
  for(auto&x:v){ if(++pop>3)break; int f=cepochka(u,x.a,x.b); if(f<0||f>THR)continue; u.ist.push_back({u.t[x.a]+u.t[x.b],f,KLL,KLR});nov=true;}
  if(nov&&perenos(u))return true;
  long L=1; for(auto&m:u.ml){L=lcm(L,(long)m.first);if(L>300)return false;}
  if(KRAJ>=7&&n>=4)for(int q=1;q<=QMAX;q++){ bool est=false; for(auto&x:u.per)est|=x[0]==q; if(est)continue; bool pol=false; for(int j=1;j<n&&!pol;j++)for(int p=0;p<j;p++){const int h=u.t[j]-u.t[p];if(h%q==0&&h>u.num[j]+u.num[p]+SG){pol=true;break;}} if(!pol)continue;
      int f=vyvesti(u,{{1,0},{0,q}}); if(f<0)continue; if(f>40){const int a0=KLL,b0=KLR; int f2=vyvesti(u,{{1,0},{0,q}},f-1);if(f2>=0&&f2<f)f=f2; else {KLL=a0;KLR=b0;}} const int mu_=(int)(SHIR*u.t[n-1])+q; const array<int,4> pp{q,f,WOKN?max(0,KLL):mu_,WOKN?max(0,KLR):mu_}; u.per.push_back(pp); if(getenv("PERP"))printf("  ПЕРИОД %d цена %d %s\n",q,f,nabor(u).c_str()); if(novPer(u,pp)){krN++;krNq[q]++;return pob(u);} if(nov2(u,pp)){krM++;krMq[q]++;return pob(u);} }
  bool ch=false; for(int zn:{1,-1})for(int j=1;j<=3;j++){int d=zn*(int)L*j; if(abs(d)>VV)break; if(u.W&&u.W[VV+d]<=max<double>(3*u.R[n-1],PKO*((THR-ZMIN)/(NOVM?1:2))))break; int f=vyvesti(u,{{1,0},{0,d}}); if(f<0||f>THR)continue;
      if(KRAJ>=5&&PDE&&f>40){int f2;const int a0=KLL,b0=KLR; f2=vyvesti(u,{{1,0},{0,d}},f-1); if(f2>=0&&f2<f)f=f2; else {KLL=a0;KLR=b0;}} // дешевле
      const int PL_=KLL,PR_=KLR;
      if(KRAJ>=5&&PORCHA!=3){ const int mu_=(int)(SHIR*u.t[n-1])+abs(d); const array<int,4> p{abs(d),f,WOKN?max(0,PL_):mu_,WOKN?max(0,PR_):mu_}; /* храним все несравнимые (Ф, L, P) одного q, не больше PERV */
        { bool huzhe=false; int skol=0; for(auto&x:u.per)if(x[0]==p[0]){skol++;huzhe|=x[1]<=p[1]&&x[2]<=p[2]&&x[3]<=p[3];} if(!huzhe){ u.per.erase(remove_if(u.per.begin(),u.per.end(),[&](const array<int,4>&x){return x[0]==p[0]&&x[1]>=p[1]&&x[2]>=p[2]&&x[3]>=p[3];}),u.per.end()); if(skol>=PERV){ int h=-1; for(size_t x=0;x<u.per.size();x++)if(u.per[x][0]==p[0]&&(h<0||u.per[x][1]>u.per[h][1]))h=x; if(h>=0)u.per.erase(u.per.begin()+h); } u.per.push_back(p); } } if(getenv("PERP"))printf("  период %d цена %d %s\n",d,f,nabor(u).c_str()); if(BEZKP){if(novPer(u,p)){krN++;krNq[p[0]]++;return pob(u);}if(nov2(u,p)){krM++;krMq[p[0]]++;return pob(u);}}else{if(kpPer(u,p,true)){krQ++;return pob(u);} if(KRAJ>=6&&!BEZKR&&krPer(u,p)){krV++;return pob(u);}} }
      if(PORCHA==3)f/=4; {bool e=false;for(auto&q:u.pst)if(q[0]==d){e=true;if(f<q[1])q={d,f,PL_,PR_};} if(!e)u.pst.push_back({d,f,PL_,PR_});} if(shag(u,d,f,PL_,PR_)){ch=true;periodov++;} break;}
  return ch&&perenos(u);}
// Отдельная запись цены пары: лемма 11 (раздел 14) с R из леммы А и новая оценка пары полным перебором потерь, концов и 16 способов оплаты.
double ZnezN(int l,int sg,int p,int q,int d,double zad){ const long k=K,n=4*k+1; double klassov=(p==0?0:p)+q+sg; const double dr=SRED?0.25:0.5; if(SRED)klassov=(2*q+sg)*0.5; if(zad>=0&&zad<klassov)klassov=zad; if(klassov>d)klassov=d; double best=1e18,kk=k; // больше всего мест в классе
  double vklasse=(double)(n-1)/d+1; bool razm=10000L*d<=(getenv("STGAM")?(k>=3500?107L:k>=2000?106L:k>=1000?103L:100L):390L)*n&&k>=587, pust=3L*d*d+19<=k; if(razm||pust)vklasse=min(vklasse,(2*kk+2)/d+2+(razm&&!pust?0:0)); if(pust){double m=d&1?kk/d+9.0*d+2-6.5/d:kk/d+6.5*d+7-14.0/d; vklasse=min(vklasse,m);} best=klassov*vklasse+l;
  if(razm){ double Rp=p?2*p+sg:l, al=2+2.0/d, be=2+4.0/d, kap=4+10.0/d, V=2.0*d+p+2, ves=max(3.0,0.5+Rp*dr); best=min(best,klassov*(kk/d+2+2.0/d+4.5*kap)+ves*V+l+1); best=min(best,klassov*(kk/d+2+2.0/d)+1.5*(d*be+1)+2*(d*be+1)+3*(d*al+p)+0.5*d*al+Rp*dr*d*al+l+1); } return best; }
/* PROV2, леммы 8 и 9 отдельной записью: слагаемые из доказательства, наибольшее по xi (eta) на мелкой сетке. Сетка даёт чуть меньше настоящего наибольшего, программа обязана брать не меньше сетки. */
double f8nez(int d,int N,int I){ static map<array<int,3>,double> pm; auto&o=pm[{d,N,I}]; if(o)return o; const double A=2*(d+1.0)/d,B=2*(d+2.0)/d; double w=-1e18; for(int t=0;t<=300;t++){ const double xi=I<d?(d-I)*A/I*t/300:0; double dn=-B,sn=-B,yv=A; if(I<d){ const double pr=I*xi/(d-I),po=(I*(A+B)+(d%2?1:4))/(d-I); dn=max(dn,-2+pr-po); sn=dn; yv=min(yv,2-pr+(2+2*I*B)/(d-I)); }
    // класс вне T: 1,5d+s-1,5y; или через опору d+s-y >= -xi-2
    const double W=max(1.5*dn+sn-1.5*yv,-xi-2+0.5*dn-0.5*yv); double vid=max(0.0,min(yv-0.5*(dn+sn)-0.5,0.5*yv+0.5*xi+0.5)); const double mest=I==1?N+1:2*N; w=max(w,mest+N*vid+0.5*N*xi+1.5+1-(d-N)*W); } return o=w; }
double h9nez(int d,int J,int I){ static map<array<int,3>,double> pm; auto&o=pm[{d,J,I}]; if(o)return o; const double A=2*(d+1.0)/d,B=2*(d+2.0)/d; double w=-1e18; for(int t=0;t<=150;t++){ const double et=I<d?(d-I)*A/I*t/150:0; double dn=-B,xv=A; if(I<d){ const double pr=I*et/(d-I),po=(I*(A+B)+(d%2?1:4))/(d-I); dn=max(dn,-2+pr-po); xv=min(xv,2-pr+(2+2*I*B)/(d-I)); }
    auto odin=[&](int N){ if(!N)return 0.0; double vne=max((d-N)*(1.5*dn+dn-0.5*xv),(d-N)*(0.5*(-et-2)+dn+0.5*dn)); vne=max(vne,(d-N)*(-et-2+0.5*dn)-0.5*N*xv); return 2.0*N+N*max(0.0,-et-0.5*(dn+dn)-0.5)+1.5*N*et+2.5-vne; }; for(int a=0;a<=J;a++)if(a<=d&&J-a<=d)w=max(w,odin(a)+odin(J-a)); } return o=w; }
/* KLYUCHI=1 вместе с PROV2=1: в конце печатаются все цены леммы 23, на которых стоят закрытия (d, J', остатки строк, число программы), их проверяет opory/cena_lp.cpp линейной задачей. На обход не влияет. */
map<vector<int>,float> kl_g; int KLYUCHI=getenv("KLYUCHI")?1:0; void klyuch(const Ur&u,int a,int b){ if(!KLYUCHI)return; const int d=u.t[b]-u.t[a],p=u.num[a],q=u.num[b]; if(!LEM9||d>LIM||d<2)return; const int z0=zt(u,a,q)[d]; if(zt9(u,a,b,z0)>=z0)return; const int sp=SKOP&&a==0?SGB:SG,J1=min(2*q+SG,2*d); int J2=2*d+1; double dob=0; const long ys=SKOP?YS:u.t[a]; if(PROM&&p>0&&ys>=d){J2=min<long>(2*d,2*p+sp+(2*p+sp)/(ys/d));dob=p+sp/2.0;} double w=1e18; int C=0; vector<int> luch,ost; float lg=0; set<int> o; for(int c=0;c<u.n;c++){ if(c>a&&(SKOP?KB:0)+u.t[c]>K-1&&SG<8)break; o.insert(u.t[c]%d); C=max(C,u.R[c]); if(c<a)continue; const auto&g=g9(d,min({(int)o.size(),I9-1,d})); for(int v=0;v<2;v++){ const int J=v?J2:J1; if(v&&J2>=J1)break; const double x=(J*(double)K/d+g[J]+C)/2+(v?dob:0); if(x<w){w=x;luch={d,J};luch.insert(luch.end(),o.begin(),o.end());lg=g[J];} } } kl_g[luch]=lg; }
struct PechKl{~PechKl(){for(auto&x:kl_g){printf("KL %.3f",x.second);for(int y:x.first)printf(" %d",y);puts("");}}} pechKl;
double z9nez(const Ur&u,int a,int b){ klyuch(u,a,b); const int d=u.t[b]-u.t[a],p=u.num[a],q=u.num[b]; if(!LEM9||1000L*d>39L*(4*K+1)||d<2)return 1e18; auto R=[&](int i){const int w=u.num[i];return !w?LL:SKOP||!LA?2*w+(i==0?SGB:SG):min(2*w+SG,LL+2*u.t[i]);}; double luch=1e18; for(int c=a;c<u.n;c++){ if(c>a&&SG<8&&(SKOP?KB:0)+u.t[c]>=K)continue; set<int> o; int C=0; for(int i=0;i<=c;i++){o.insert(u.t[i]%d);C=max(C,R(i));} const int I=min<int>({(int)o.size(),I9-1,d}); const int J=min(2*q+SG,2*d); luch=min(luch,(J*(double)K/d+h9nez(d,J,I)+C)/2); const long vys=SKOP?YS:u.t[a]; if(PROM&&p>0&&vys>=d){ const int s=2*p+(SKOP&&a==0?SGB:SG); const int J2=min<long>(2*d,s+s/(vys/d)); luch=min(luch,(J2*(double)K/d+h9nez(d,J2,I)+C)/2+s/2.0); } } return luch+q+SG; }
// лемма 4 отдельной записью: полный перебор чисел классов с минусом и плюсом и грязных среди них, слагаемые из доказательства
double Znez4(int l,int sg,int p,int d,int vsego){ static map<array<int,5>,double> pam; const int R=p?2*p+sg:l; auto&o=pam[{l,sg,p,d,vsego}]; if(o)return o; const double kk=K,al=2*(d+1.0)/d,be=2*(d+2.0)/d; vector<vector<double>> f(d+1,vector<double>(R+1,0)); for(int n=1;n<=d;n++)for(int x=0;x<=R;x++){ const double izbytok=1+(d-n)*be,opor=max(1,n-x); f[n][x]=n*(kk/d+2.5+1.0/d+1)+1.5*izbytok+izbytok+1.5*((d-n)*al+p)+n*((d-opor)*al)/opor; if(LEM5)f[n][x]=min(f[n][x],n*(kk/d+1)+n*(al+be-0.5)+n+1.5*izbytok+izbytok+1.5*((d-n)*al+p)+0.5*n*((d-opor)*al)/opor); if(LEM8)f[n][x]=min(f[n][x],n*kk/d+1.5*p+f8nez(d,n,(int)opor)); }
  double m=0; for(int a=0;a<=d;a++)for(int b=0;b<=d&&a+b<=vsego;b++)for(int x=0;x<=R;x++)for(int y=R-x;y<=R-x;y++)m=max(m,f[a][x]+f[b][y]); return o=m/2; }
double ZnezG(int l,int sg,int p,int q,int d){ double a=ZnezN(l,sg,p,q,d,-1); const bool mozh=LEM4&&d<400&&10000L*d<=(getenv("STGAM")?(K>=3500?107L:K>=2000?106L:K>=1000?103L:100L):390L)*(4*K+1); if(mozh&&2*q+sg<2*d)a=min(a,Znez4(l,sg,p,d,2*q+sg)); if(!PROM||!p||YS<d)return a; const int ryadov=YS/d,u=2*p+(SKOP&&p==BAZ0?SGB:sg); const int kl=u+u/ryadov; double b=ZnezN(l,SKOP&&p==BAZ0?SGB:sg,p,q,d,0.5*kl); if(mozh&&kl<2*d)b=min(b,Znez4(l,SKOP&&p==BAZ0?SGB:sg,p,d,kl)); return min(a,b+0.5*u); }
double Znez(int l,int sg,int p,int q,int d,int R){ if(NOVM)return ZnezG(l,sg,p,q,d)+q+sg; double Q0=2.0*K/d,J=2*q+sg; double o1=J*(Q0+1); if(l<1000&&R>(p?2*p+sg:l)){printf("R больше леммы 3\n");exit(9);} if(d*10000.0>GAMV*(4.0*K+1))return o1;
  double al=2+2.0/d,be=2+4.0/d,ka=4+10.0/d,chi=min(Q0/2+4,Q0+1),o2=(J-R)*chi+R*(Q0+1); long om=C0_BOOT>0&&C0_BOOT<0.999?max(1L,(long)floor(((1-C0_BOOT)*K-1)*d/(double)(K+d))):1; double g=__gcd(2,d),psi=0,th=4+8.0/d;
  for(int x=1;x<=d;x++){double P=1+(d-x)*be;psi=max(psi,1.5*P+min(P,th*x)+2.5*(d-x)*al+1.5*p+(4.5-1.0/d)*x);}
  double w1=R/(2.0*om),w2=1.5*min<double>(R,2*om)/om,w3=min(1.0,g*R/om),w4=min(2.0,g*R/om),F=min(max({w1,w2,w3})*(2*d+p+2)+(3*ka+1)*R,w1*d*al+w2*(d*al+p)+w4*(d*be+1)+R),o3=R*K/(double)d+2*psi+d+F,z=min({o1,o2,o3});
  if(LP&&q<=LPQ){ double naib=0; for(int x=0;x<=R;x++)for(int a=0;a<=x;a++)for(int m=0;m<=J-x;m++){int b=x-a,n=J-x-m;double luch=1e18; for(int mm:{0,m})for(int nn:{0,n})for(int aa:{0,a})for(int bb:{0,b}){ double W=0; if(mm+nn+aa+bb)W=max({(mm+aa>0?1.5:0)+(nn>0?1:0)+min(1.0,g*bb/om),(nn+bb>0?1.5:0)+(mm>0?1:0)+min(1.0,g*aa/om),((mm>0)+(nn>0))/2.0+(aa+bb)/(2.0*om),1.5*((mm>0)+(nn>0))+1.5*(min<double>(aa,om)+min<double>(bb,om))/om});
        luch=min(luch,(m-mm+n-nn)*chi+(a-aa+b-bb)*(Q0+1)+(aa+bb)*(double)K/d+W*(2*d+p+2)+4.5*ka*(mm+nn+aa+bb)+5*(mm+nn)+2*(aa+bb));} naib=max(naib,luch);} z=min(z,naib);}
  return z;}
double Znez8(int p,int q,int d,int R){ // та же цена, если верхняя строка выше k-1: J = 2q+8, потери нижней строки по-прежнему R
  double z; int s=SG,l=LL; z=Znez(1000,8,p,q,d,R); return z;}
// ---- часть 4: обход ----
int UROV=-1; long nomer=0,NACH=0,chast=0,chastey=1,vzyato=0,pervNe=-1; // деление работы: вершины с UROV строками
// строка на высоте h (или на любой высоте >= h, если luch) с номером из [m1,m2] попадает в закрытые скопления
bool vTabl(int m1,int m2,int h,bool luch=false){ if(SKOP||TABL.empty())return false; for(int m=m1;m<=m2;m++){
    long p=h;bool o=false; for(bool ch=true;ch&&!o;){ch=false;for(auto&x:TABL)if(x.m==m&&x.A<=p&&(x.B<0||x.B>=p)){if(!luch||x.B<0){o=true;break;}p=x.B+1;ch=true;}} // луч можно покрыть несколькими промежутками подряд
    if(!o)return false;}return true;}
// Цена (лучшая тройка с двумя известными строками или строкой 0, сразу для всех h >= g) для строки с номером не больше num
int luchCena(const Ur&u,int num,int g){ int n=u.n,w=INT_MAX; for(int q=0;q<n;q++){int zv=::zv(u,q,num)[g-u.t[q]]; if(zv>=THR)continue; if(SKOP)w=min(w,LL+(int)Z0[u.num[q]][u.t[q]]+(int)Z0V[num][g]+zv);
    for(int p=0;p<q;p++)w=min(w,u.R[p]+(int)zt(u,p,u.num[q])[u.t[q]-u.t[p]]+(int)::zv(u,p,num)[g-u.t[p]]+zv);} return w;}
// B[h-lo]: лучшая цена троек и пар с известными N, если на высоте h стоит строка с номером не больше num; h из [lo,KH]
void ceny(const Ur&u,int num,int lo,int KH,u16*B){
  int n=u.n,last=u.t[n-1],Nh=max(0,KH-lo+1); const __m256i ff=_mm256_set1_epi16(-1); for(int i=0;i<Nh;i+=16)_mm256_store_si256((__m256i*)(B+i),ff);
  auto troika=[&](int c,const u16*x,const u16*y){ if(c>THR)return; __m256i cc=_mm256_set1_epi16((short)c); for(int i=0;i<Nh;i+=16){__m256i s=_mm256_adds_epu16(_mm256_adds_epu16(cc,_mm256_loadu_si256((const __m256i*)(x+i))),_mm256_loadu_si256((const __m256i*)(y+i)));_mm256_store_si256((__m256i*)(B+i),_mm256_min_epu16(_mm256_load_si256((__m256i*)(B+i)),s));}};
  for(int q=0;q<n;q++){ const u16*zq=zt(u,q,num); if(SKOP)troika(LL+Z0[u.num[q]][u.t[q]],Z0[num]+lo,zq+lo-u.t[q]);
    for(int p=0;p<q;p++)troika(u.R[p]+zt(u,p,u.num[q])[u.t[q]-u.t[p]],zt(u,p,num)+lo-u.t[p],zq+lo-u.t[q]);}
  if(u.W){ alignas(64) static u16 N[2*TD+256]; int Nn=KH+last+1; const int n0=OKNO?lo&~15:0; for(int i=n0;i<=Nn+16;i+=16)_mm256_store_si256((__m256i*)(N+i),ff);
    for(auto&x:u.ist){ if(x.second>THR)continue; __m256i cc=_mm256_set1_epi16((short)x.second); const int ur=max(lo,last); int i0=max(n0,x.first-VV),i1=min(Nn,x.first+VV); i1=min(i1,x.first+ur-x.R); i0=max<long>(i0,SKOP?x.first+x.L-ULL:x.first+x.L); if(i0>i1)continue; const u16*w=u.W+VV-x.first,*mr=u.MR+VV-x.first,*ml=u.MW+VV-x.first; const __m256i vl=_mm256_set1_epi16(SKOP?0:-1); const __m256i urr=_mm256_set1_epi16((short)ur); int i=i0; for(;i+16<=i1+1;i+=16){__m256i s=_mm256_adds_epu16(cc,_mm256_loadu_si256((const __m256i*)(w+i))),mm=_mm256_loadu_si256((const __m256i*)(mr+i)); s=_mm256_adds_epu16(s,_mm256_and_si256(vl,_mm256_loadu_si256((const __m256i*)(ml+i)))); s=_mm256_or_si256(s,_mm256_andnot_si256(_mm256_cmpeq_epi16(_mm256_min_epu16(mm,urr),mm),ff)); _mm256_storeu_si256((__m256i*)(N+i),_mm256_min_epu16(_mm256_loadu_si256((__m256i*)(N+i)),s));} for(;i<=i1;i++)if(mr[i]<=ur)N[i]=min<int>(N[i],min(BESK,x.second+w[i]+(SKOP?0:ml[i])));}
    for(int p=0;p<n;p++){ const u16*z=zt(u,p,num)+lo-u.t[p]; const u16*nn=N+lo+u.t[p]; for(int i=0;i<Nh;i+=16){__m256i y=_mm256_loadu_si256((const __m256i*)(nn+i));__m256i s=_mm256_adds_epu16(_mm256_loadu_si256((const __m256i*)(z+i)),NOVM?y:_mm256_adds_epu16(y,y));_mm256_store_si256((__m256i*)(B+i),_mm256_min_epu16(_mm256_load_si256((__m256i*)(B+i)),s));}
      for(int i=0;i<Nh;i++){int v=lo+i-u.t[p]; if(v>VV)break; int w=u.W[VV-v]; if(w<BESK&&u.MR[VV-v]<=lo){int s=Rv(num,lo+i,SG)+w+VL()*u.MW[VV-v]+z[i]; if(s<B[i])B[i]=s;}}} // источник 2h с ценой R и перенос вниз
  } else for(auto&x:u.ist)for(int p=0;p<n;p++){int h=x.first-u.t[p];if(h>=lo&&h<=KH&&x.L<=ULL&&x.R<=h){int s=x.second+VL()*max(0,x.L)+zt(u,p,num)[h-u.t[p]];if(s<B[h-lo])B[h-lo]=s;}}
  kandid+=Nh;}
void rebenok(const Ur&u,int h,int num,Ur&c){int n=u.n;c.n=n+1;memcpy(c.t,u.t,n*sizeof(int));memcpy(c.R,u.R,n*sizeof(int));memcpy(c.num,u.num,n*sizeof(int));c.t[n]=h;memcpy(c.red,u.red,n*sizeof(int));c.R[n]=Rv(num,h,SG);c.red[n]=num<PA?min(::Rn(num,SG)-c.R[n],max(0,SG-LL)):0;c.num[n]=num;c.svoyo.clear();c.svoyoM.clear();c.W=nullptr;c.MW=nullptr;c.per=u.per;}
/* Общий шаг ветвления. Q = {y > t_last: y >= G или y = r (mod q)}. Во всяком полном наборе есть строка из Q (строк не меньше 2k, а выше G лежат все места).
   Пусть h первая такая строка. Строки между t_last и h стоят на местах y вне Q. Идём по местам снизу и держим num, верхнюю оценку номера следующей строки:
   если на месте y вне Q строка с номером не больше num уже закрывает набор (тройкой, парой, цепочкой с известными строками, таблицей), то дальше
   считаем y пустым; иначе num растёт на 1. SCHET=0: num растёт на каждом месте вне Q. Значит, номер h не больше num в момент y = h.
   Q = всё: обычный шаг по следующей строке; q = 0: прыжок. Незакрытые h идут в out. false: бросили (их стало limit или h > hmax) либо луч не закрыт (luch=false). */
bool SCHET=true; int lucP=0;
int PAMD=getenv("PAMD")?atoi(getenv("PAMD")):2048; struct Pam{vector<int> zak,otk;int last=0; Pam(int l):zak(PAMD,-1),otk(PAMD,INT_MAX),last(l){}}; // наибольший num, при котором место закрыто, и наименьший, при котором нет
// PROV2: закрытие места ценой из ceny пересчитываем без таблиц ZT: R и Z отдельным кодом, N по определению (лучший источник плюс перенос)
long p3n=0; map<array<int,6>,double> znk; double Zk(int p,int q,int d,int R,int y){auto&z=znk[{p,q,d,R,SG,y}];if(z==0){const long s0=YS;if(!SKOP)YS=y;z=Znez(LL,SG,p,q,d,R);YS=s0;}return z;}
void prov3(const Ur&u,int y,int num){ p3n++; int n=u.n; auto R=[&](int i){int w=u.num[i];return !w?LL:SKOP||!LA?2*w+(i==0?SGB:SG):min(2*w+SG,LL+2*u.t[i]);}; double luch=1e18,C=NOVM?THR+1e-6:CC*K+1e-6; for(int i=0;i<n;i++)if(u.R[i]<R(i)){printf("ОШИБКА: потери строки занижены, набор %s\n",nabor(u).c_str());exit(9);}
  for(int q=0;q<n&&luch>C;q++){double a=Zk(u.num[q],num,y-u.t[q],R(q),u.t[q]); for(int p=0;p<q;p++)luch=min(luch,R(p)+Zk(u.num[p],u.num[q],u.t[q]-u.t[p],R(p),u.t[p])+Zk(u.num[p],num,y-u.t[p],R(p),u.t[p])+a);
    if(SKOP&&KB-KA<=8){double x=0,z=0;for(long h=KA;h<=KB;h++){x=max(x,Zk(0,u.num[q],h+u.t[q],LL,0));z=max(z,Zk(0,num,h+y,LL,0));}luch=min(luch,LL+x+z+a);}
    int N=min(NsumM(u,u.t[q]+y,y).c,2*num+SG+(u.t[q]+y==2*y?0:BESK)); if(u.W&&abs(u.t[q]-y)<=VV&&u.W[u.t[q]-y+VV]<BESK&&u.MR[u.t[q]-y+VV]<=y)N=min(N,(SKOP||!LA?2*num+SG:min(2*num+SG,LL+2*y))+u.W[u.t[q]-y+VV]+VL()*u.MW[u.t[q]-y+VV]); luch=min(luch,(NOVM?1.0:2.0)*N+a);}
  if(luch>C&&!(SKOP&&KB-KA>8)){printf("ОШИБКА: закрытие места %d при наборе %s не подтвердилось: %.1f\n",y,nabor(u).c_str(),luch);exit(9);}}
bool mesto(const Ur&u,int y,int num,const u16 cena,Pam&pm){ // закрыто ли место y при номере не больше num
  if(cena<=THR){if(PROV2)prov3(u,y,num);if(cena>hudsh)hudsh=cena;return true;} if(vTabl(u.n,num,y))return true;
  int i=y-pm.last; if(i<PAMD){if(num<=pm.zak[i])return true;if(num>=pm.otk[i])return false;}
  static Ur x; rebenok(u,y,num,x); bool z=zakryt(u,x); if(i<PAMD){if(z)pm.zak[i]=max(pm.zak[i],num);else pm.otk[i]=min(pm.otk[i],num);} return z;}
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
  if(num<NM&&luchCena(u,num,HH+1)>THR&&!vTabl(n,num,HH+1,true)){if(getenv("LUCH")&&lucP<40&&num>=atoi(getenv("LUCH"))){lucP++;printf("LUCH %s nomer do %d\n",nabor(u).c_str(),num);} luch=false;if(limit!=SIZE_MAX)return false;} // луч не закроется ни при каком y: для проб это сразу отказ
  alignas(64) static u16 B[TD+64]; int Bn=-1,Bl=0,Bh=-1; static vector<int> zk; zk.clear(); auto da=[&](int y){if(!svid.empty())svProverka(u,q,r,G,out,zk,y,num);return true;};
  for(int y=last+1;;y++){ if(!svid.empty())zk.push_back(0); if(num>=NM){luch=false;return false;}
    if((y-last)%8==1||y==G||y>HH){ // луч: первая строка не ниже y есть, и её номер не больше num
     int w=luchCena(u,num,y); if(w<=THR){hudsh=max(hudsh,w);return da(y);} if(vTabl(n,num,y,true))return da(y);}
    if(y>HH){luch=false;return false;}
    if(Bn!=num||y>Bh){const int sh=OKNO&&Bn>=0&&Bn!=num?15:63;Bn=num;Bl=y;Bh=min(HH,y+sh);ceny(u,num,Bl,Bh,B);} // номер только что вырос: скорее всего вырастет снова, берём 16 высот
    bool vQ=y>=G||(q&&y%q==r); if(!vQ){if(!SCHET||!mesto(u,y,num,B[y-Bl],pm)){if(PORCHA!=5)num++;}else if(!svid.empty())zk.back()=num;continue;}
    if(mesto(u,y,num,B[y-Bl],pm)){if(!svid.empty())zk.back()=num;continue;} if(out.size()+1>=limit||y>hmax)return false; out.push_back({y,num}); }}
// Закрыть набор u, разобрав не больше bud вершин. true: закрыт. false: не хватило bud (или времени) либо набор не закрывается.
long prob_n=0,upor=0; bool tupik=false; // tupik: встретился набор, у которого не закрыт луч h > HH и другие ветвления не помогли
int NLU=0; int NVAR=2; int VIDCH=40; int PORR[NM]; // PORR[p]: с какого расстояния пара (p,q) закрывает набор, если N мало (400: никогда); только для выбора ветвления
bool KLASS=true; double KAP=2; // KAP: сколько вершин в среднем разрешено на один незакрытый набор пробного ветвления
bool reshit(Ur&u,long&bud,bool pr=false){ // pr: мы внутри пробы, далёкие незакрытые места считаем неудачей пробы
  if(obryv||--bud<0)return false;
  vershin++; poUr[u.n]++; glub=max(glub,u.n); if(u.MW)for(int i=0;i<=2*VV;i++)if(u.W[i]<BESK&&u.MW[i]>maxU)maxU=u.MW[i]; if((vershin&7)==0&&sek()>SROK){obryv=true;return false;}
  if(obogatit(u)){zak_per++;return true;}
  { static int VIDN=getenv("VIDN")?atoi(getenv("VIDN")):0; static long vs=0,zk=0,ne=0; static mt19937 rr(7); if(VIDN&&u.n==VIDN&&rr()%VIDCH==0){ vs++; printf("VID %s nom",nabor(u).c_str());for(int i=0;i<u.n;i++)printf(" %d",u.num[i]);printf(" ml");for(auto&x:u.ml)printf(" (%d,%d)",x.first,x.second);printf(" per");for(auto&x:u.per)printf(" %d:%d(%d,%d)",x[0],x[1],x[2],x[3]); string z; for(int q=1;q<=(getenv("ESTP")?60:0);q++){int f=vyvesti(u,{{1,0},{0,q}});if(f<0)continue;for(int w=0;w<6;w++){int f2=vyvesti(u,{{1,0},{0,q}},f-1);if(f2>=0&&f2<f)f=f2;else break;} array<int,4> pq{q,f,(int)(SHIR*u.t[u.n-1])+q}; bool nz=novPer(u,pq),n2=nov2(u,pq); z+=" "+to_string(q)+":"+to_string(f)+"/"+to_string(mzv(u,pq,3000))+(nz?"!":"")+(n2?"*":""); } printf(" | est:%s\n",z.c_str()); } }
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
  long i=nomer++; if(i<NACH||i%chastey!=chast)return true; { static const char*on=getenv("ONE"); static int o1=-1,o2=-1; if(on&&o1<0)sscanf(on,"%d %d",&o1,&o2); if(on&&!(u.n==3&&u.t[1]==o1&&u.t[2]==o2))return true; } if(obryv||sek()>SROK){obryv=true;if(pervNe<0)pervNe=i;return false;} vzyato++;
  long v0=vershin; double t0=sek(); bool ok=false; tupik=false;
  KAP=2; for(long B=64;B<=BMAX;B*=4,KAP*=2){Ur c=u;if(c.svoyo.size()){c.W=c.svoyo.data();c.MW=c.svoyoM.data();c.MR=c.svoyoR.data();}long b=B;if((ok=reshit(c,b))||obryv)break; }
  if(getenv("ZAD")&&(vershin-v0>atol(getenv("ZAD"))||!ok))printf("  задача %ld %s: %s, вершин %ld, %.2f с\n",i,nabor(u).c_str(),ok?"закрыта":"НЕТ",vershin-v0,sek()-t0);
  if(!ok){if(obryv){if(pervNe<0)pervNe=i;}else neZakryt(u,string("не хватило запаса вершин")+(tupik?"; встречался незакрытый луч h > "+to_string(HH)+" наибольший номер "+to_string(NLU):""));}
  return ok;}
void podgotov(){ gotov_M(); gotov_Z(); THR=(int)floor(CC*K-1e-6); if(NOVM){ MARG=getenv("MARG")?atol(getenv("MARG")):300; GRR=getenv("GR")?atoi(getenv("GR")):40; const long UL0=getenv("UL")?atol(getenv("UL")):60; ULL=SKOP?min(YS,20000L):UL0; THR=(int)floor(K-1e-6)-1; printf("новая мера: поле %ld, порог %d\n",MARG,THR); } if(THR>60000){printf("порог не помещается\n");exit(2);} for(int p=0;p<NM;p++){PORR[p]=400;for(int d=1;d<400;d++)if(ZT[p][min(p+15,NM-1)][d]+100<=THR){PORR[p]=d;break;}} XMAX=getenv("XM")?atoi(getenv("XM")):min(8000,3*HH+1);UMAX=min<long>(30000,NOVM?MARG-XMAX:K-1-HH-XMAX); if(UMAX<0){printf("окно не помещается\n");exit(2);} DEL.assign(TD*2,{});for(int m=2;m<TD*2;m++)for(int x=m;x<TD*2;x+=m)DEL[x].push_back(m); VV=2*HH; if(getenv("VV"))VV=atoi(getenv("VV"));if(getenv("PRYZH"))PRYZH=atoi(getenv("PRYZH"));if(getenv("ZAP1"))ZAP1=atol(getenv("ZAP1"));if(getenv("NVAR"))NVAR=atoi(getenv("NVAR"));if(getenv("KLASS"))KLASS=atoi(getenv("KLASS"));if(getenv("SCHET"))SCHET=atoi(getenv("SCHET"));if(getenv("PERIOD"))PERIOD=atoi(getenv("PERIOD"));if(getenv("MPR"))MPR=atoi(getenv("MPR"));if(getenv("DALN"))DALN=atoi(getenv("DALN"));if(getenv("DAL2"))DAL2=atoi(getenv("DAL2"));if(getenv("BMAX"))BMAX=atol(getenv("BMAX"));if(getenv("HOR"))HOR=atoi(getenv("HOR"));if(getenv("PROB"))PROB=atoi(getenv("PROB"));ZMIN=BESK;for(int p=SKOP?BAZA:0;p<NM;p++)for(int q=p+1;q<NM;q++)for(int d=1;d<TD;d++){ZMIN=min<int>(ZMIN,ZT[p][q][d]);if(LA&&!SKOP&&p&&p<PA)for(int r=1;r<=min(SG-LL,8);r++)ZMIN=min<int>(ZMIN,ZTA[r][p][q][d]);}if(getenv("ONLY3"))ONLY3=atol(getenv("ONLY3")); }
void sbros(){vershin=kandid=medl=zak_per=zak_cep=obnov=0;glub=hudsh=0;fill(poUr.begin(),poUr.end(),0);nezakr=0;primery.clear();nomer=vzyato=nom3=0;pervNe=-1;prygnul=periodov=prob_n=upor=0;st_p=Poisk();provereno=otkOkno=0;maxU=0;}
int itog(const string&nm){ double s=sek(); bool ok=!obryv&&!nezakr; printf("НАСТРОЙКИ: k=%ld, l=%d, sigma=%d, c=%.4f, c0=%.4f, H=%d, z=%d, u до %d, DIJ=%d, часть %ld из %ld, порча %d, правила A%d B%d V%d P%d, граница %d, KRAJ=%d\n",(long)K,LL,SG,CC,C0_BOOT,HH,XMAX,UMAX,DIJ_THR,chast,chastey,PORCHA,LA,LB,LV,LP,LIM,KRAJ);
  printf("%s: %s; вершин %ld, проверено h %ld, медленных %ld (переносом %ld, цепочкой %ld), поисков %ld (без успеха %ld), закрыто до упора %ld, других удачных ветвлений %ld, периодов %ld, глубина %d строк, худшая цена троек %.5f, %.1f с, %.0f вершин/с\n",nm.c_str(),ok?(vzyato<nomer?"ЗАКРЫТА ТОЛЬКО ВЗЯТАЯ ЧАСТЬ ЗАДАЧ":"ЗАКРЫТО"):obryv?"ОБОРВАНО ПО ВРЕМЕНИ, НЕ ДОКАЗАНО":"НЕ ЗАКРЫТО",vershin,kandid,medl,zak_per,zak_cep,st_p.zap,st_p.otkaz,upor,prygnul,periodov,glub,hudsh/(double)K,s,vershin/s);
  printf("  вершин по числу строк:");for(int i=1;i<NM;i++)if(poUr[i])printf(" %d:%ld",i,poUr[i]);puts("");
  if(!svid.empty())printf("  свидетели: шагов ветвления %ld, проверок %ld, потеряно %ld\n",svShag,svPodosh,svPlokh);
  printf("  выводов проверено %ld, наибольшее u %d, шагов отброшено из-за окна %ld; брошено по длине %ld, дешёвых поисков %ld (удачных %ld, фактов %ld)\n",provereno,maxU,otkOkno,brosov,d2n,d2ok,dij2.popov);
  if(krM){printf("  правило П2 закрыло %ld:",krM);for(auto&x:krMq)printf(" q=%d %ld",x.first,x.second);puts("");}
  if(krN){printf("  правило П закрыло %ld:",krN);for(auto&x:krNq)printf(" q=%d %ld",x.first,x.second);puts("");}
  printf("  лемма 9: цен снижено %ld, закрыто сразу %ld\n",krZ9,krT9); printf("  правило Р закрыло %ld, запретом плотных начал %ld (TROJ=%d), леммой 6 с уточнениями %ld (UT6=%d); korRyad %s\n",krRy,krZ,TROJ,krL6,UT6,KORR?"включён":"выключен"); printf("  правило KRAJ=%d: закрыто теоремами %ld, леммой КР %ld, леммой КП %ld, леммой КП* %ld, периодом %ld, леммой КР-период %ld\n",KRAJ,krT,krL,krP,krS,krQ,krV); if(krR.size()){printf("   (шаг, строк):");for(auto&x:krR)printf(" (%d,%d):%ld",x.first[0],x.first[1],x.second);puts("");}
  if(PROV2)printf("  закрытий в obogatit пересчитано: %ld\n",pobN); printf("  закрытий правилом KRAJ пересчитано: %ld, все верны\n",p5n); if(PROV2)printf("  закрытий ценами леммы 9 пересчитано: %ld\n",p9n); if(PROV2)printf("  пересчитано отдельным кодом: закрытий парой %ld, мест ценой троек и пар %ld, переносов прежним кодом %ld (закрывших %ld), все верны\n",p2n,p3n,p4n,p4z); if(PORCHA>=6)printf("  ПОРЧА %d: испорчено выводов %ld, поймано %ld\n",PORCHA,porch,porPojm);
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
  long vP=0,vPn=0,vPr=0,vP0=0,vQ=0,vQn=0,vQr=0,vQ0=0,vN=0,vNn=0; double LAM0=LAM; LAM=0; LIMO=0; PROBZ=1000; long mirov=0,srav=0,nar=0,konech=0,l3=0,l3n=0,l3p1=0,l3p2=0; vector<double> tes;
  while(sek()<sekund){ Mir w; sluchMir(w,r); Ur u; u.n=3+r()%4; set<int> s{0}; int mx=6+r()%30; while((int)s.size()<u.n)s.insert(1+r()%mx); int i=0;for(int x:s){u.t[i]=x;u.num[i]=i;i++;}
    w.n=u.n;copy(u.t,u.t+u.n,w.t);w.schet(r,r()%3?0:r()%30); long mA=0;for(char c:w.a)mA+=c; if(mA<2)continue; for(int i=0;i<u.n;i++)u.R[i]=w.R[i];
    mirov++; Ur par; par.n=1;par.t[0]=0;par.R[0]=u.R[0];par.num[0]=0;par.ist={{0,u.R[0]}}; for(int j=1;j<u.n;j++){Ur c;c.n=j+1;memcpy(c.t,u.t,sizeof c.t);memcpy(c.R,u.R,sizeof c.R);memcpy(c.num,u.num,sizeof c.num); if(zakryt(par,c)){printf("закрылся?\n");return 1;} obogatit(c); if(c.W&&c.svoyo.empty())svoya(c); par=c; if(par.svoyo.size()){par.W=par.svoyo.data();par.MW=par.svoyoM.data();par.MR=par.svoyoR.data();} else {par.W=nullptr;par.MW=nullptr;}}
    for(int q=0;q<=2*u.t[u.n-1]+40;q++){int b=Nsum(par,q);if(b>=BESK)continue; konech++; long N=w.N(q); srav++; if(N>b){ if(nar<3)printf("  нарушение: набор %s sigma=%d N=%ld оценка %d\n",nabor(u).c_str(),q,N,b); nar++;} if(N==b&&N>0)tes.push_back(1);}
    // списки леммы В с бесплатными клетками: X из A, где обе диагонали есть (вид 1) или обеих нет (вид 2), не больше цены вывода при настоящих потерях
    for(int q=1;q<u.n;q++)for(int p=0;p<q;p++){ long c1=0,c2=0;for(int X=-Mir::O;X<w.L+Mir::O;X++)if(w.A(X)){int f=w.F(X-u.t[p]),g=w.G(X+u.t[q]);c1+=f&&g;c2+=!f&&!g;}
      Ur&v=par; int P=spisokP(v,p,q,1<<20),Q=spisokQ(v,p,q,1<<20); if(P>=0){vP++;vPn+=c1>P;vPr+=c1==P&&c1>0;vP0+=c1>0;} if(Q>=0){vQ++;vQn+=c2>Q;vQr+=c2==Q&&c2>0;vQ0+=c2>0;} int N=cepochka(v,p,q,1<<20); if(N>=0){vN++;vNn+=w.N(u.t[p]+u.t[q])>N;} }
    // лемма 3 с настоящими N и числом мест G != 0
    for(int q=1;q<u.n;q++)for(int p=0;p<q;p++){long z=0;for(int X=-Mir::O;X<w.L+Mir::O;X++)if(w.A(X))z+=w.G(X+u.t[q])!=w.F(X-u.t[p]);long N=w.N(u.t[p]+u.t[q]);l3++;l3n+=mA>2*N+z;l3p1+=mA>N+z;l3p2+=mA>2*N;}}
  printf("порча %d: накрытий %ld, сравнений N с оценкой программы %ld (равенств %zu), нарушений %ld; лемма 3 (без R_p): пар %ld, нарушений %ld, без множителя 2: %ld, без Z: %ld\n",PORCHA,mirov,srav,tes.size(),nar,l3,l3n,l3p1,l3p2);
  printf("лемма В: список 1: %ld случаев (непустых %ld, равенств %ld), нарушений %ld; список 2: %ld (непустых %ld, равенств %ld), нарушений %ld; цепочки с бесплатными клетками: %ld, нарушений %ld\n",vP,vP0,vPr,vPn,vQ,vQ0,vQr,vQn,vN,vNn); nar+=vPn+vQn+vNn;
  // направленный поиск: меняем S и D по одной точке, стараясь поднять N_sigma выше оценки программы (и m_A выше цены пары без R_p и с R_p)
  { long shagov=0; int luch=-BESK,l3a=-BESK,l3b=-BESK; long vyshe=0; double t0=sek();
    while(sek()<t0+sekund){ Mir w; int L=6+r()%14; w.L=L; w.f.assign(L+2*Mir::O,0);w.g=w.f; Ur b;b.n=3+r()%2;set<int> st{0};int mx=2+r()%6;while((int)st.size()<b.n)st.insert(1+r()%(mx+b.n));int i=0;for(int x:st){b.t[i]=x;b.num[i]=i;i++;} w.n=b.n;copy(b.t,b.t+b.n,w.t);
      bool rez3=r()%3==0; int pr=-BESK; for(int j=0;j<L;j++){w.f[j+Mir::O]=r()&1;w.g[j+Mir::O]=r()&1;}
      for(int it=0;it<400;it++){ int k=1+r()%2,mesta[2];bool ff[2];for(int q=0;q<k;q++){mesta[q]=r()%L+Mir::O;ff[q]=r()&1;auto&z=ff[q]?w.f[mesta[q]]:w.g[mesta[q]];z^=1;}
        // короткий счёт: всё лежит в [-40, L+40]
        w.a.assign(L+2*Mir::O,0);w.R.assign(w.n,0);int mA=0;for(int X=-40;X<L+40;X++){bool o=true;for(int i=0;i<w.n&&o;i++)o=w.F(X-w.t[i])||w.G(X+w.t[i]);w.a[X+Mir::O]=o;mA+=o;for(int i=0;i<w.n;i++)w.R[i]+=w.F(X-w.t[i])+w.G(X+w.t[i])-o;}
        auto Nk=[&](int q){int c=0;for(int x=0;x<L;x++)c+=w.F(x)&&w.G(x+q);return c;}; int z=-BESK; shagov++;
        if(rez3){for(int q=1;q<w.n;q++)for(int p=0;p<q;p++){int e=0;for(int X=-40;X<L+40;X++)if(w.A(X))e+=w.G(X+w.t[q])!=w.F(X-w.t[p]);int d=mA-2*Nk(w.t[p]+w.t[q])-e;if(mA<3)continue;z=max(z,d);l3b=max(l3b,d);l3a=max(l3a,mA-Nk(w.t[p]+w.t[q])-e);}}
        else { for(int i=0;i<w.n;i++)b.R[i]=w.R[i]; Ur par; par.n=1;par.t[0]=0;par.R[0]=b.R[0];par.num[0]=0;par.ist={{0,b.R[0]}}; for(int j=1;j<b.n;j++){Ur c;c.n=j+1;memcpy(c.t,b.t,sizeof c.t);memcpy(c.R,b.R,sizeof c.R);memcpy(c.num,b.num,sizeof c.num);zakryt(par,c);obogatit(c);if(c.W&&c.svoyo.empty())svoya(c);par=c;if(par.svoyo.size()){par.W=par.svoyo.data();par.MW=par.svoyoM.data();par.MR=par.svoyoR.data();}else {par.W=nullptr;par.MW=nullptr;}}
          for(int q=-6;q<=L;q++){int o=Nsum(par,q);if(o<BESK){bool ist=false;for(auto&y:par.ist)ist|=y.first==q;int N=Nk(q);if(N>0&&!ist)z=max(z,N-o);if(N>o)vyshe++;}} if(z>luch)luch=z; }
        if(z>=pr)pr=z;else for(int q=0;q<k;q++){auto&y=ff[q]?w.f[mesta[q]]:w.g[mesta[q]];y^=1;} } }
    printf("направленный поиск: шагов %ld; наибольшее N - оценка = %d (кроме прямых источников; превышений вообще %ld); лемма 3: наибольшее m_A - цена = %d, без множителя 2 = %d\n",shagov,luch,vyshe,l3b,l3a); if(luch>0||vyshe||l3b>0)nar++; }
  // цепочки по отдельности: выбрасываем по одной клетке и строим накрытие, где на остальных потерь нет
  VV=2*HH; long sv=0,svP=0,svM=0,svL=0; long cep=0,kletok=0,poym=0,neud=0,pr=0,prl=0; PORCHA=0;
  for(int it=0;it<3000;it++){ Ur u;u.n=4+r()%4;set<int> s{0};while((int)s.size()<u.n)s.insert(1+r()%40);int i=0;for(int x:s){u.t[i]=x;u.R[i]=5+i;i++;}
    int a=r()%u.n,b=r()%u.n;if(a>=b)continue; bool per=r()%2; int d=u.t[a]+u.t[b]; vector<pair<int,int>> nf{{1,0},{per?0:3,per?2*(u.t[b]-u.t[a]):d}},lem; vector<Kl> k;int vid; bool lozh=!per&&it%3==0; if(lozh)nf.push_back({5,u.t[a]}); // ложный вариант: столбец t_a заранее свободен
    if(!dvi.iskat(u.t,u.n,nf,-200,400,1000,k,vid,lem))continue; if(!prov.verno(k,u.t,nf,lem)){printf("вывод неверен\n");return 1;}
    if(lozh)nf.pop_back();
    auto model=[&](const vector<Kl>&k,map<pair<int,int>,int>&m){map<pair<int,int>,int> id;vector<pair<int,int>> im;auto I=[&](int w,int x){auto q=id.find({w,x});if(q!=id.end())return q->second;int z=im.size();im.push_back({w,x});return id[{w,x}]=z;};vector<array<int,4>> e;for(auto&x:k)e.push_back({I(2,x.X),I(0,x.X-u.t[x.i]),I(1,x.X+u.t[x.i]),x.pl});vector<int> v(id.size()+4,-1);for(auto&x:nf){int z=I(x.first/2,x.second);v[z]=x.first&1;}
      static const int S[7][3]={{0,0,0},{1,1,0},{1,0,1},{0,1,0},{0,0,1},{0,1,1},{1,1,1}};long sh=0;function<int(vector<int>&)> f=[&](vector<int>&v)->int{if(++sh>3000)return -1;bool ch=true;while(ch){ch=false;for(auto&a:e){int m[3]={-1,-1,-1};bool any=false;for(int y=0;y<(a[3]?3:7);y++){const int*s=S[y];bool o=true;for(int j=0;j<3;j++)if(v[a[j]]>=0&&v[a[j]]!=s[j])o=false;if(!o)continue;for(int j=0;j<3;j++)m[j]=!any?s[j]:(m[j]==s[j]?m[j]:2);any=true;}if(!any)return 0;for(int j=0;j<3;j++)if(v[a[j]]<0&&m[j]<2){v[a[j]]=m[j];ch=true;}}}
          for(auto&a:e)for(int y:{1,2,0})if(v[a[y]]<0){for(int z=0;z<2;z++){auto w=v;w[a[y]]=z;int q=f(w);if(q){if(q>0)v=w;return q;}}return 0;}return 1;};
      int q=f(v);if(q==1)for(size_t i=0;i<im.size();i++)if(v[i]>=0)m[im[i]]=v[i];return q;};
    auto nakr=[&](const vector<Kl>&k,map<pair<int,int>,int> m){ // достроить до S, D, A; true: набор клеток k без потерь при x=0 и A накрыт на всех строках
      vector<int> cc;for(auto&x:m)if(x.first.first==2&&x.second)cc.push_back(x.first.second);for(int X:cc)for(int i=0;i<u.n;i++){auto F=make_pair(0,X-u.t[i]),G=make_pair(1,X+u.t[i]);if((m.count(F)&&m[F])||(m.count(G)&&m[G]))continue;if(!m.count(F))m[F]=1;else if(!m.count(G))m[G]=1;else return false;}
      auto V=[&](int w,int x){auto q=m.find({w,x});return q==m.end()?0:q->second;};for(auto&x:k)if(x.pl?V(0,x.X-u.t[x.i])+V(1,x.X+u.t[x.i])!=V(2,x.X):V(0,x.X-u.t[x.i])+V(1,x.X+u.t[x.i])<V(2,x.X))return false;for(auto&x:nf)if(V(x.first/2,x.second)!=(x.first&1))return false;return true;};
    if(!lozh){ auto z=k;int j=r()%z.size();for(size_t q=0;q<z.size()&&!z[j].pl;q++)j=(j+1)%z.size();z[j].pl=0;bool v=prov.verno(z,u.t,nf,lem);map<pair<int,int>,int> m;int q=model(z,m);sv++;svP+=!v;svM+=q==1;if(v&&q==1){printf("ОШИБКА: проверяльщик пропустил неверный вывод\n");return 1;}svL+=v&&q==0;}
    map<pair<int,int>,int> m; if(lozh){pr++;if(model(k,m)==1&&nakr(k,m))prl++;continue;}
    bool dolgo=false;for(size_t i=0;i<k.size();){auto z=k;z.erase(z.begin()+i);m.clear();int q=model(z,m);if(q<0){dolgo=true;break;}if(q==0)k=z;else i++;} if(dolgo)continue; m.clear();if(model(k,m)!=0){printf("ОШИБКА: верная цепочка имеет модель\n");return 1;}
    cep++;for(size_t i=0;i<k.size();i++){auto z=k;z.erase(z.begin()+i);m.clear();kletok++;if(model(z,m)==1&&nakr(z,m))poym++;else neud++;}}
  printf("цепочки и периоды: %ld, полный перебор модели не нашёл ни у одной; порч (выброшена клетка) %ld, поймано настоящим накрытием %ld, не удалось достроить %ld; ложное «столбец свободен заранее»: %ld цепочек, опровергнуто %ld\n",cep,kletok,poym,neud,pr,prl);
  printf("платная клетка объявлена бесплатной: %ld, проверяльщик поймал %ld, у %ld есть настоящая модель (ни одна не пропущена), у %ld вывод остался верным (модели нет)\n",sv,svP,svM,svL);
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
double hudshR=0; int PORX=40; int testOkno(int sekund,int zerno){ ULL=1000000; mt19937 r(zerno); T0=chrono::steady_clock::now(); K=40000;LL=4;SG=4;CC=0.6;podgotov();VV=400;THR=50000;for(int p=0;p<NM;p++)for(int q=0;q<NM;q++)for(int d=0;d<TD;d++)ZT[p][q][d]=BESK; HH=200;
  long pr=0,nar=0,vne=0,vnar=0,per=0; const int O=2400; vector<char> f(2*O),g(2*O);
  while(sek()<sekund){ int m=2+r()%5; bool sl=r()%2; // внутри узор по модулю m (два класса) с редким шумом, снаружи другой узор или шум
    Ur u;u.n=3+r()%3;set<int> st{0};int a=1+r()%(m-1);while((int)st.size()<u.n){int h=1+r()%24;if(sl||h%m==0||h%m==a)st.insert(h);}int i=0;for(int x:st){u.t[i]=x;u.num[i]=i;i++;} int T=u.t[u.n-1];
    int x1=0,x2=20+r()%200,U=r()%4?r()%700:r()%60,c0=r()%m,vid=r()%3; int kr=r()%80; // узор: f на классе c0, g на классе c0+a: клетки без потерь
    for(int y=-O;y<O;y++){bool vn=y>=x1-kr&&y<=x2+kr;int z=((y-c0)%m+m)%m;char F,G;if(vn){F=vid==0?z==0:vid==1;G=vid==0?z==a:0;}else{int w=r()%3;F=w==0;G=w==1;if(r()%5==0)F=G=1;}if(vn&&r()%60==0)F^=1;if(vn&&r()%60==0)G^=1;f[y+O]=F;g[y+O]=G;}
    int l=x1-U,h=x2+U; bool pl=false; for(i=0;i<u.n;i++)u.R[i]=0; for(int X=l;X<=h;X++){bool o=true;for(i=0;i<u.n;i++)o&=f[X-u.t[i]+O]||g[X+u.t[i]+O];for(i=0;i<u.n;i++)u.R[i]+=f[X-u.t[i]+O]+g[X+u.t[i]+O]-o;} (void)pl;
    int svX=XMAX; XMAX=max(3*T+2,2*T+20);
    long p0=periodov;
    Ur par;par.n=1;par.t[0]=0;par.R[0]=u.R[0];par.num[0]=0;par.ist={{0,u.R[0]}};for(int j=1;j<u.n;j++){Ur c;c.n=j+1;memcpy(c.t,u.t,sizeof c.t);memcpy(c.R,u.R,sizeof c.R);memcpy(c.num,u.num,sizeof c.num);zakryt(par,c);obogatit(c);if(c.W&&c.svoyo.empty())svoya(c);par=c;if(par.svoyo.size()){par.W=par.svoyo.data();par.MW=par.svoyoM.data();par.MR=par.svoyoR.data();}else {par.W=nullptr;par.MW=nullptr;}}
    if(periodov>p0)per++; int S=2*T+20; for(int q=-T;q<=S;q++){auto [b,nL,nR,nc]=NsumM(par,q,100000);if(b>=BESK)continue; int N=0; for(int x=l+nL;x<=h-nR;x++)N+=f[x+O]&&g[x+q+O]; pr++; hudshR=max(hudshR,(double)N/max(1,b)); if(N>b&&nar++<3)printf("  нарушение окна: %s sigma=%d N=%d оценка %d, поля %d %d\n",nabor(u).c_str(),q,N,b,nL,nR); int N2=0; for(int x=max(-O+1200,l+nL-PORX);x<=min(h-nR+PORX,O-1200);x++)N2+=f[x+O]&&g[x+q+O]; vne++; vnar+=N2>b;} XMAX=svX;}
  printf("наибольшее N/оценка %.3f; ",hudshR); printf("окно: проверок с достаточным запасом %ld (накрытий с периодами %ld), нарушений %ld; без достаточного запаса сравнений %ld, нарушений %ld\n",pr,per,nar,vne,vnar);return nar?1:0;}
void testNov(){ long c=0,b=0; for(double c0:{0.0,0.82,0.7,0.6})for(int sg:{4,5,6,8})for(int l:{0,2,4}){C0_BOOT=c0;LL=l;for(int q=1;q<NM;q+=1+q/8)for(int p=0;p<q;p+=1+p/8)for(int d=1;d<=(int)(165*(4*K+1)/10000);d+=1+d/20)for(int ub=0;ub<=(p?4:0);ub+=2){int R=Rn(p,4)-ub;if(R<0||R>2*q+sg)continue;POLN=0;double x=novaya(2*q+sg,R,d,p);POLN=1;double y=novaya(2*q+sg,R,d,p);POLN=0;c++;b+=fabs(x-y)>1e-9*y;}}
  printf("новая оценка: наибольшее при x = R, сравнений %ld, расхождений %ld\n",c,b);}
void testZ(){ // оценка пары не убывает по обоим номерам (нужно для прыжка)
  long c=0,b=0; gotov_M(); for(int sg:{4,5,6,8})for(int l:{0,1,2,3,4}){LL=l;SG=sg;gotov_Z();for(int p=0;p<NM;p++)for(int q=p+1;q<NM;q++)for(int d=1;d<=LIM+50;d++){double z=Zt(p,q,d,sg);if(q+1<NM){c++;b+=z>Zt(p,q+1,d,sg)+1e-9;}if(p>0&&p+1<q){c++;b+=z>Zt(p+1,q,d,sg)+1e-9;}}}
  printf("Z не убывает по номерам: сравнений %ld, нарушений %ld\n",c,b);}
// odin l sigma q1,q2.. t1 t2 ... : цены периодов одного набора с номерами 0,1,2,... и порог k, с которого правило П его закрывает
int odin(int c,char**v){ LL=atoi(v[2]);SG=atoi(v[3]);CC=0.99;HH=1700;K=40000;podgotov(); Ur u; u.n=1;u.t[0]=0;u.num[0]=0;u.R[0]=LL; for(int i=5;i<c;i++){u.t[u.n]=atoi(v[i]);u.num[u.n]=u.n;u.R[u.n]=Rv(u.n,u.t[u.n],SG);u.n++;} printf("%s R:",nabor(u).c_str());for(int i=0;i<u.n;i++)printf(" %d",u.R[i]);puts(""); stringstream ss(v[4]);string q; while(getline(ss,q,',')){int d=stoi(q); auto t0=chrono::steady_clock::now(); int f=vyvesti(u,{{1,0},{0,d}}); int f0=f; for(int z=0;z<12&&f>0;z++){int f2=vyvesti(u,{{1,0},{0,d}},f-1);if(f2>=0&&f2<f)f=f2;else break;} double ms=chrono::duration<double>(chrono::steady_clock::now()-t0).count()*1000; long kk=-1; if(f>=0)for(long k=600;k<60000;k=k*21/20+1){K=k;if(novPer(u,{abs(d),f,(int)(SHIR*u.t[u.n-1])+abs(d)})){kk=k;break;}} long k6=-1; if(f>=0)for(long k=3500;k<60000;k=k*21/20+1){K=k; array<int,4> P{abs(d),f,(int)(SHIR*u.t[u.n-1])+abs(d)}; if(kpPer(u,P,true)||krPer(u,P)){k6=k;break;}} K=40000; printf("  q=%d: cena %d (srazu %d), %.1f ms, pravilo P s k=%ld, prezhnie s k=%ld\n",d,f,f0,ms,kk,k6);} return 0; }
// dolya l sigma c H stolko zerno m1,m2,..: доля случайных наборов из m строк на высотах до H, закрытых сразу (без ветвления)
int dolya(int c,char**v){ LL=atoi(v[2]);SG=atoi(v[3]);CC=atof(v[4]); const int H=atoi(v[5]),sk=atoi(v[6]); HH=getenv("HO")?atoi(getenv("HO")):200; SKOP=false; podgotov(); mt19937 r(atoi(v[7])); stringstream ss(v[8]); string z; printf("k=%ld l=%d sigma=%d H=%d:",K,LL,SG,H);
  while(getline(ss,z,',')){ const int m=stoi(z); int zakr=0; double t0=sek(); string ost; for(int it=0;it<sk;it++){ set<int> T; while((int)T.size()<m-1)T.insert(1+r()%H); static Ur u[NM]; u[0]=Ur(); u[0].n=1;u[0].t[0]=0;u[0].num[0]=0;u[0].R[0]=LL; bool zk=false; int i=0; obogatit(u[0]); for(int y:T){ alignas(64) static u16 B[TD+64]; ceny(u[i],i+1,y,y+16,B); Pam pm(u[i].t[u[i].n-1]); Ur&x=u[i+1]; if(B[0]<=THR){zk=true;break;} x=Ur(); rebenok(u[i],y,i+1,x); if(zakryt(u[i],x)||obogatit(x)){zk=true;break;} i++; } zakr+=zk; if(!zk&&ost.size()<80)ost+=" "+nabor(u[m-1]); }
    printf(" | %d strok: %.1f%% (%.2f ms)",m,100.0*zakr/sk,(sek()-t0)*1000/sk); if(getenv("OST"))printf(" ost:%s",ost.c_str()); } puts(""); return 0; }
// nabory l sigma c < файл строк VID: какая доля чужих застрявших наборов (с их оценками номеров) закрывается сразу
int nabory(int c,char**v){ LL=atoi(v[2]);SG=atoi(v[3]);CC=atof(v[4]); HH=getenv("HO")?atoi(getenv("HO")):200; podgotov(); string z; long vs=0,zakr=0,dl=0; double t0=sek(); string ost; while(getline(cin,z)){ for(char&ch:z)if(ch=='{'||ch=='}'||ch==',')ch=' '; stringstream ss(z); string w; ss>>w; if(w!="VID")continue; vector<int> T,N; bool nn=false; while(ss>>w){if(w=="nom"){nn=true;continue;}if(w=="ml"||w=="per"||w=="|")break; (nn?N:T).push_back(stoi(w));} if(T.size()!=N.size()||T.size()<3||T.back()>HH){dl++;continue;} vs++;
    static Ur u[NM]; u[0]=Ur(); u[0].n=1;u[0].t[0]=0;u[0].num[0]=0;u[0].R[0]=LL; obogatit(u[0]); bool zk=false; for(size_t i=0;i+1<T.size();i++){ alignas(64) static u16 B[TD+64]; const int y=T[i+1],nu=N[i+1]; ceny(u[i],nu,y,y+16,B); if(B[0]<=THR){zk=true;break;} u[i+1]=Ur(); rebenok(u[i],y,nu,u[i+1]); if(zakryt(u[i],u[i+1])||obogatit(u[i+1])){zk=true;break;} } if(getenv("BITS"))fputc(zk?'1':'0',stderr); zakr+=zk; if(!zk&&ost.size()<160)ost+=" "+nabor(u[T.size()-1]); }
  printf("k=%ld l=%d: наборов %ld (слишком высоких %ld), закрыто %ld = %.1f%%, %.3f мс на набор;%s\n",K,LL,vs,dl,zakr,100.0*zakr/max(1L,vs),(sek()-t0)*1000/max(1L,vs),getenv("OST")?ost.c_str():""); return 0; }
// ryad l sigma t1[:номер] t2 ...: лучшие значения правила Р и цены пар одного набора
int ryadM(int c,char**v){ LL=atoi(v[2]);SG=atoi(v[3]);CC=0.9;HH=1700;podgotov(); static Ur a[NM]; a[0].n=1;a[0].t[0]=0;a[0].num[0]=0;a[0].R[0]=LL;a[0].ist={{0,LL}}; obogatit(a[0]); int i=0; for(int j=4;j<c;j++){int y=atoi(v[j]),nu=a[i].num[i]+1;const char*p=strchr(v[j],':');if(p)nu=atoi(p+1);rebenok(a[i],y,nu,a[i+1]);bool z=zakryt(a[i],a[i+1])||obogatit(a[i+1]);if(z)printf("%s ZAKRYT\n",nabor(a[i+1]).c_str());i++;} RPECH=true; ryady(a[i]); sort(rLuch.begin(),rLuch.end(),[](const RL&x,const RL&y){return x.w<y.w;}); for(int q=0;q<(int)rLuch.size()&&q<8;q++)puts(rLuch[q].s.c_str()); for(auto&p:a[i].per)printf("period %d cena %d\n",p[0],p[1]);
  vector<pair<int,string>> v2; for(int q=1;q<=i;q++)for(int p=0;p<q;p++){ Ur&w=a[i]; int zz=zt(w,p,w.num[q])[w.t[q]-w.t[p]]; auto N=NsumM(w,w.t[p]+w.t[q],w.t[w.n-1]); int f=cepochka(w,p,q); char x[200]; snprintf(x,200,"para %d %d: Z %d, N %d, cepochka %d",w.t[p],w.t[q],zz,N.c,f); v2.push_back({zz+min(N.c,f<0?BESK:f+kraiCep(w,q)),x}); } sort(v2.begin(),v2.end()); for(int q=0;q<(int)v2.size()&&q<5;q++)printf("%d iz %d: %s\n",v2[q].first,THR,v2[q].second.c_str()); return 0; }
// test6 секунд зерно: лемма 6 с уточнениями против прямого перебора (lem6Nez) на случайных наборах. Должны совпадать в обе стороны: lem6 видит набор строка за строкой, lem6Nez целиком. PORCHA=31 (g вдвое), 32 (плохих на один больше) должны ловиться.
int test6(double sekund,int zerno){ mt19937 g(zerno); long n1=0,zak=0,lishn=0,nedost=0,per=0,zper=0; K=atol(getenv("K")); while(sek()<sekund){ const bool tri=g()%2; LL=tri?3:2; SG=tri?3:4; SGB=SG; SKOP=g()%5==0; BAZA=SKOP?1+g()%6:0; BAZ0=BAZA; LIM=(int)min<long>(39L*(4*K+1)/1000,4000); Ur u; u.n=1;u.t[0]=0;u.num[0]=BAZA;u.R[0]=SKOP?Rn(BAZA,SGB):LL; const int N=3+g()%9,mod=1+g()%4,sh=1+g()%(g()%2?3:12); bool z=false; vector<char> est(1<<15,0); est[0]=1; if(g()%2){array<int,4> P{2+(int)(g()%30),(int)(g()%60),(int)(g()%60),(int)(g()%90)};u.per.push_back(P);}
    for(int i=1;i<N;i++){ int y=u.t[i-1]+(g()%3?mod:1)*(1+g()%sh); u.t[i]=y;u.num[i]=u.num[i-1]+1+(g()%12==0);u.R[i]=Rv(u.num[i],y,SG);u.n=i+1;est[y]=1; if(!z&&u.n>=3)z=lem6(u,est); if(!z)for(auto&P:u.per)if(lem6per(u,P,false)){z=true;zper++;} if(z)break; }
    n1++; per+=u.per.size(); const bool w=lem6Nez(u); zak+=z; if(z&&!w){ if(!lishn)printf("  лишнее закрытие: k=%ld l=%d SKOP=%d %s\n",K,LL,(int)SKOP,nabor(u).c_str()); lishn++; } if(w&&!z){ if(!nedost)printf("  пропущено: k=%ld l=%d SKOP=%d %s\n",K,LL,(int)SKOP,nabor(u).c_str()); nedost++; } }
  printf("наборов %ld (с периодом %ld), закрыто %ld (периодом %ld), без основания %ld, пропущено %ld\n",n1,per,zak,zper,lishn,nedost); return lishn?1:0; }
int main(int c,char**v){ string r=v[1]; if(getenv("PORCHA"))PORCHA=atoi(getenv("PORCHA")); if(r=="test6"){T0=chrono::steady_clock::now();return test6(atof(v[2]),atoi(v[3]));} if(r=="ryad"){T0=chrono::steady_clock::now();K=atol(getenv("K"));VV=400;return ryadM(c,v);} if(r=="odin"){ T0=chrono::steady_clock::now(); return odin(c,v);} T0=chrono::steady_clock::now();
  if(getenv("STAR")&&atoi(getenv("STAR"))){KRAJ=0;LA=LB=LV=LP=0;ET3=1;POPYT=4;UZKO=0;LAM=0;DK=0;ET2=1;LIMO=0;LIMP=0;}
  for(auto&x:vector<pair<const char*,int*>>{{"LA",&LA},{"LB",&LB},{"LV",&LV},{"LP",&LP},{"ET2",&ET2},{"ET3",&ET3},{"POPYT",&POPYT},{"UZKO",&UZKO},{"VEKT",&VEKT},{"PROV2",&PROV2},{"LPQ",&LPQ},{"KRAJ",&KRAJ},{"QMAX",&QMAX},{"NKR",&NKR},{"NP2",&NP2},{"VIDCH",&VIDCH},{"PDE",&PDE},{"OKNO",&OKNO},{"PROBO",&PROBO},{"PROBZ",&PROBZ}})if(getenv(x.first))*x.second=atoi(getenv(x.first));
  if(getenv("LAM"))LAM=atof(getenv("LAM"));if(getenv("LIMP"))LIMP=atol(getenv("LIMP"));if(getenv("LIMO"))LIMO=atol(getenv("LIMO"));if(getenv("PKO"))PKO=atof(getenv("PKO"));if(getenv("LAP"))LAP=atof(getenv("LAP"));if(getenv("DK"))DK=atof(getenv("DK"));if(getenv("LIMF"))LIMF=atol(getenv("LIMF"));if(getenv("DPOP"))DPOP=atol(getenv("DPOP"));
  if(getenv("SROK"))SROK=atof(getenv("SROK")); if(getenv("SHIR"))SHIR=atof(getenv("SHIR")); if(getenv("K"))K=atol(getenv("K"));
  if(getenv("C0"))C0_BOOT=atof(getenv("C0")); if(getenv("ELEM"))ELEM_PSI=atoi(getenv("ELEM")); if(getenv("DIJ"))DIJ_THR=atoi(getenv("DIJ"));
  if(getenv("PORCHA"))PORCHA=atoi(getenv("PORCHA"));if(getenv("SVID"))svideteli(atoi(getenv("SVID")));
  if(r=="okno")return testOkno(atoi(v[2]),atoi(v[3]));
  if(r=="test"){if(!PORCHA){double c0=C0_BOOT;testNov();C0_BOOT=c0;testZ();testPerenos(20000000,atoi(v[3]));}int o=testOkno(atoi(v[2]),atoi(v[3]));LIM=0;HH=1700;return test(atoi(v[2]),atoi(v[3]))|o;}
  if(r=="sver"){ LL=atoi(v[2]);SG=atoi(v[3]);CC=0.6;double srok=atof(v[4]);podgotov(); long c1=0,c2=0,pl=0,bes=0;double hud=1; mt19937 g(atoi(v[5])); // ./razbor2 sver l sigma секунд зерно
    while(sek()<srok){ int q=1+g()%(g()%3?12:30),p=g()%q,d=1+g()%(g()%3?LIM+20:TD-1),ub=LA&&p&&p<PA&&SG>LL?g()%(SG-LL+1):0; auto z=ub?ZTA[ub][p][q]:ZT[p][q],s=ub?ZVA[ub][p][q]:ZV[p][q]; int R=Rn(p,SG)-ub; double x=Znez(LL,SG,p,q,d,R); c1++; if(z[d]<x-1e-6){if(z[d]<BESK){pl++;printf("  занижено Z: p=%d q=%d d=%d ub=%d: %d против %.2f\n",p,q,d,ub,z[d],x);}else bes++;} hud=max(hud,z[d]/x);
      int d2=d+g()%(4*TD); int J=8; double y=max((2.0*q+J)*(2.0*K/d2+1)*(d2>LIM),d2<=LIM?max(x*0,Znez8(p,q,d2,R)):0); c2++; if(s[d]<y-1e-6){if(s[d]<BESK){pl++;printf("  занижен хвост: p=%d q=%d d=%d d2=%d ub=%d: %d против %.2f\n",p,q,d,d2,ub,s[d],y);}else bes++;} }
    printf("таблицы против отдельного кода: цен %ld, хвостов %ld, занижено %ld (ещё %ld стоят «бесконечностью» 65535); наибольшее отношение таблица/отдельный код %.3f\n",c1,c2,pl,bes,hud); return pl?1:0; }
  if(getenv("BMAX"))BMAX=atol(getenv("BMAX"));
  if(r=="dolya")return dolya(c,v);if(r=="nabory")return nabory(c,v);
  if(r=="skop"){ // skop l sigma c m A B [H]
    LL=atoi(v[2]);SG=atoi(v[3]);CC=atof(v[4]);BAZA=atoi(v[5]);BAZ0=BAZA;SGB=SG;long A=atol(v[6]),B=atol(v[7]);HH=c>8?atoi(v[8]):1000;SKOP=true;YS=A;podgotov();
    int kod=0; const long INFV=1L<<40;
    auto tablicy=[&](long A1,long Bb){ // Z0[q][s]: наибольшая цена пары (строка 0, строка q) по всем расстояниям из [A1+s,Bb+s]; Z0V: по всем >= A1+s
      for(int q=BAZA;q<NM;q++){ const u16*z=ZT[0][q]; int w=Bb-A1>TD?TD:(int)(Bb-A1); vector<int> o(2*TD+8); int l=0,p=0,dal=(int)min<long>(A1,TD)-1;
        for(int s=0;s<TD;s++){ int m; if(A1+s>=TD)m=vverh(Zdal(q,SG,A1+s)); else if(Bb+s>=TD)m=ZV[0][q][A1+s];
          else {int hi=(int)(Bb+s);for(int d=max(dal+1,(int)A1+s);d<=hi;d++){while(p>l&&z[o[p-1]]<=z[d])p--;o[p++]=d;dal=d;}while(o[l]<A1+s)l++;m=z[o[l]];(void)w;}
          Z0[q][s]=m;Z0V[q][s]=A1+s<TD?ZV[0][q][A1+s]:vverh(max(Zdal(q,SG,A1+s),Zdal(q,8,max(A1+s,K-1))));}}};
    // закрыть все h из [A1,Bb]; если малым запасом не вышло, делим промежуток
    long kuskov=0,dokuda=0; vector<pair<double,string>> tyazh;
    function<bool(long,long)> razdel=[&](long a,long b){ if(obryv||sek()>SROK){obryv=true;return false;}
      KA=a;KB=b;tablicy(a,b); bool mozhno=b<INFV&&b-a>=3; long v0=vershin;double t0=sek(); bool ok=false; KAP=2;
      for(long B=64,Bm=!mozhno?BMAX:b>2*a?64:ZAP1;B<=Bm;B*=4,KAP*=2){Ur u;u.n=1;u.t[0]=0;u.num[0]=BAZA;u.R[0]=Rn(BAZA,SGB);u.ist={{0,u.R[0]}};long x=B;if((ok=reshit(u,x))||obryv)break;}
      if(ok){kuskov++;dokuda=b;tyazh.push_back({sek()-t0,"["+to_string(a)+","+(b>=INFV?"inf":to_string(b))+"]: вершин "+to_string(vershin-v0)});return true;}
      if(obryv)return false; if(!mozhno){char x[200];snprintf(x,200,"h из [%ld,%ld]: не хватило %ld вершин",a,b,BMAX);nezakr++;primery.push_back(x);return false;}
      long c=max(a+1,min(b-1,(long)sqrt((double)a*(double)b))); bool x=razdel(a,c); return razdel(c+1,b)&&x;};
    auto prohod=[&](long A1,long Bb,const string&nm){ kuskov=0;tyazh.clear();dokuda=A1-1; razdel(A1,Bb); if(obryv)printf("  закрыто подряд до h = %ld, продолжать с A = %ld\n",nezakr?A1-1:dokuda,nezakr?A1:dokuda+1);
      kod|=itog(nm); sort(tyazh.rbegin(),tyazh.rend());printf("  кусков %ld; самые долгие:",kuskov);for(size_t i=0;i<tyazh.size()&&i<3;i++)printf(" %s, %.2f с;",tyazh[i].second.c_str(),tyazh[i].first);puts("");};
    char nm[200]; const long GR=NOVM?K-1-HH:K-1100,GR_=GR; // выше GR строки скопления могут попасть выше k-1: там sigma = 8 (при k = 40 000 это 38 900)
    if(B>GR){printf("B больше %ld: для таких высот нужен проход с sigma = 8 (B = -1)\n",GR);return 2;} if(HH>1000){printf("в скоплениях H не больше 1000\n");return 2;}
    if(B>=0||A<GR){long B1=B>=0?B:GR;snprintf(nm,200,"(%d,%d) скопление m=%d [%ld,%ld]",LL,SG,BAZA,A,B1);prohod(A,B1,nm);}
    if(B<0){int s0=SG;SG=8;if(BAZA+1>8&&!kraiDyr(BAZA+1))SGB=8;YS=max(A,GR_);gotov_Z();snprintf(nm,200,"(%d,%d) скопление m=%d [%ld,inf), sigma=8",LL,s0,BAZA,max(A,GR));sbros();prohod(max(A,GR),INFV,nm);}
    return kod; }
  if(r=="osn"){ // osn l sigma c UROV chast chastey NACH таблица (m A B)...
    if(getenv("HO")&&atol(getenv("HO"))>K-1){printf("ОШИБКА: HO больше k-1, строки выше k-1 разбирать с sigma края нельзя\n");return 3;}
    LL=atoi(v[2]);SG=atoi(v[3]);CC=atof(v[4]);UROV=atoi(v[5]);chast=atol(v[6]);chastey=atol(v[7]);NACH=atol(v[8]);if(getenv("HO"))HH=atoi(getenv("HO"));for(int i=9;i+2<c;i+=3)TABL.push_back({atoi(v[i]),atol(v[i+1]),atol(v[i+2])});podgotov(); if(TABL.size()){printf("УСЛОВИЕ: считаются закрытыми скопления (m, A, B):");for(auto&x:TABL)printf(" (%d, %ld, %s)",x.m,x.A,x.B<0?"inf":to_string(x.B).c_str());puts("");}
    Ur u;u.n=1;u.t[0]=0;u.num[0]=0;u.R[0]=LL;u.ist={{0,LL}}; vershina(u); printf("задач %ld, взято %ld, первая неоконченная %ld\n",nomer,vzyato,pervNe); return itog("основной"); }
}

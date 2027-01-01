// Разбор случая (l, sigma) в новой мере (recenzent4/ITOG5.md): D0+S0 >= 2k на крайней строке. Написано по тексту, из razbor83.cpp. Ступеней c нет.
// Вершина: набор известных свободных строк T_[0..n_) и верхние оценки их номеров Nm[]. Набор невозможен (закрыт), если
//   Т: R_p+Z_pq+Z_pr+Z_qr+n_q+n_r+16 < k; Ц: N_s+Z_pq+2g+n_j+8 < k, g настоящее поле именно этой оценки N_s; П: период; КР, КП, КП*, КП-период: края (kraj83.h).
// режимы: осн k L sigma H сек часть частей [m h1 -1]... | скоп k L sigma H сек m h1 h2 (h2 = -1: без верхней границы, тогда sigma = 8).
// Переменные: PRAV (маска правил: 1 Т, 2 Ц с переносом, 4 цепочки, 8 П, 16 края; по умолчанию все), KRAJ (маска внутри краёв), GP (наибольшее поле), XPER=2 (КР-период в прежнем виде), GAMMA (граница леммы 7 в десятитысячных, 107; 0: без леммы 7 и чисел 2, 3), KMIN (для проб ниже 3500, ничего не доказывает), NV, KAP, KLASS (ветвление), POP, TROP, PAM,
//   SVID, PROV=1, OBMAN=зерно (настоящее накрытие не должно закрываться; запускать с KRAJ=14: без КР и КР-период, они знают о ферзях), PORCHA=1..11, KPOR=1..8, DELENIE="глубина:часть:частей,...", BUD=наибольшее число вершин.
#include "cena_m.h"
#include "bity_m.h"
#include "kraj83.h"
#include "pravilo_p.h"
#include "proverka_m.h"
#include <unordered_map>
int ENV(const char*s,int d){ const char*g=getenv(s); return g?atoi(g):d; }
double k,CK; int L,SG,H; Tabl Z; static Bity Y; Kraj KR; int n0=0,sA=0,sB=0; bool sk=false; int Rr(int p){ return Z.Rr(p); }
const int PMAX=58,LMAX=72,ENG=300,INF=1000000; const int GP=ENV("GP",600); // поле: клетки и сдвиги не дальше GP
double Tlim; bool stop=false; double sek(){ static auto t0=chrono::steady_clock::now(); return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); }
const int KMIN=ENV("KMIN",3500),NPER=12,HPER=80,QM=ENV("QM",14); // периодов на набор, наибольшая высота строк для них, наибольший период сверх основного
// S: оценки N_s (N) с полем (M), цена шага E[d] с полем ME, периоды sd: цена вверх su и вниз sv, поле sm, наибольшее |X| sz
struct S{ int N[2*HM]; int M[2*HM]; int E[HM]; int ME[HM]; int ns,sd[NPER],su[NPER],sv[NPER],sz[NPER],sm[NPER],Lp; }; static S st[62];
int T_[66],R_[66],Ni[66],Yi[66],n_=0,Nm[66];
const bool KLASS=ENV("KLASS",0),PAM=ENV("PAM",1),PROV=ENV("PROV",0); const int PRAV=ENV("PRAV",31),porcha=ENV("PORCHA",0),NV=ENV("NV",0),POP=ENV("POP",3),BUD=ENV("BUD",0); int TROP=ENV("TROP",1); const double KAP=getenv("KAP")?atof(getenv("KAP")):3;
unsigned long long ver=0,vyv=0,hvo=0,pryg=0,upor=0,nom=0,prob=0,zT=0,zC=0,zP=0,zK=0; vector<vector<int>> plohie; int CH=0,MCH=1,maxn=0,maxh=0,PD=1,glubDel=0;
struct Del{int gl,chast,vsego;unsigned long long nom;uint64_t h;}; vector<Del> chitat(){ vector<Del> v; const char*s=getenv("DELENIE"); if(!s)return v; stringstream ss(s); string q; while(getline(ss,q,',')){ Del d{0,0,1,0,1}; if(sscanf(q.c_str(),"%d:%d:%d",&d.gl,&d.chast,&d.vsego)==3)v.push_back(d); } return v; } vector<Del> dele=chitat();
vector<array<int,3>> tabl;
inline int kTr(int nq,int nr){ return porcha==7?0:nq+nr+16; } // края правила Т
inline int kPa(int nj){ return porcha==7?0:nj+8; }            // края правила Ц без поля
int moduli[80],nm=0; static int modL[62][80],ostL[62][80],nmL[62];
void mods(){ nm=0; int h=T_[n_-1]; for(int m=3;m<=h&&nm<80;m++){ int s=-1;bool ok=true; for(int i=1;i<n_;i++){int r=T_[i]%m; if(!r)continue; if(s<0)s=r; else if(s!=r){ok=false;break;}} if(ok)moduli[nm++]=m; } }
void modsVersh(int lv){ mods(); nmL[lv]=nm; for(int i=0;i<nm;i++){ int s=-1; for(int j=1;j<n_;j++)if(T_[j]%moduli[i])s=T_[j]%moduli[i]; modL[lv][i]=moduli[i]; ostL[lv][i]=s; } }
void modsNov(int lv){ if(n_<4||nmL[lv]>=80){mods();return;} nm=0; const int y=T_[n_-1]; for(int i=0;i<nmL[lv];i++){ int r=y%modL[lv][i]; if(!r||ostL[lv][i]<0||r==ostL[lv][i])moduli[nm++]=modL[lv][i]; } }
bool odna(int p,int q){ int d=T_[q]-T_[p]; if(d&1)return false; for(int i=0;i<nm;i++)if(d%moduli[i])return false; return true; }
// Перенос (лемма Ц2, 4 и 5). Из двух оценок берём ту, где меньше N+2M. Поле: max(M+d, поле цены шага) и не больше GP.
void relax(S&s,int top=0,int its=5,bool shagi=true){ if(!top)top=2*T_[n_-1]+150; if(top>2*H)top=2*H; int hh=T_[n_-1]; for(int it=0;it<its;it++){ bool ch=!shagi; if(shagi)for(int p=0;p<n_;p++)for(int q=p+1;q<n_;q++){ int x=T_[p]+T_[q],e=s.N[x]+R_[p],d=T_[q]-T_[p]; if(e<s.E[d]){s.E[d]=e;s.ME[d]=s.M[x];ch=true;} } if(!ch&&it)break;
   int bd[10],nb=0; double bs[10]; auto dob1=[&](int m,auto key){ int a0=nb; for(int d=1;d<=hh&&d<=GP;d++){ if(s.E[d]>=INF/2)continue; double v=key(d); int j; if(nb-a0<m)j=nb++; else if(v<bs[nb-1])j=nb-1; else continue; while(j>a0&&bs[j-1]>v){bs[j]=bs[j-1];bd[j]=bd[j-1];j--;} bs[j]=v;bd[j]=d; } }; dob1(5,[&](int d){return (double)s.E[d]+3*d;}); dob1(4,[&](int d){return (double)s.E[d]/d;});
   for(int j=0;j<nb+min(s.ns,2);j++){ const int d=j<nb?bd[j]:s.sd[j-nb],e=j<nb?s.E[d]:s.sv[j-nb],vv=j<nb?d+e:s.su[j-nb],me=j<nb?s.ME[d]:s.sm[j-nb]; int*N=s.N,*Mm=s.M; if(me>GP)continue;
    #pragma GCC ivdep
    for(int a=0;a<=top-d;a++){ int w=N[a+d]+e,m=Mm[a+d]+d; m=m>me?m:me; int b=(w+2*m<N[a]+2*Mm[a])&(m<=GP); N[a]=b?w:N[a]; Mm[a]=b?m:Mm[a]; }
    for(int b0=d;b0<=top;b0+=d){ int en=min(b0+d-1,top); int*A=N+b0,*B=N+b0-d,*MA=Mm+b0,*MB=Mm+b0-d; int n=en-b0+1;
     #pragma GCC ivdep
     for(int i=0;i<n;i++){ int w=B[i]+vv,m=MB[i]+d; m=m>me?m:me; int b=(w+2*m<A[i]+2*MA[i])&(m<=GP); A[i]=b?w:A[i]; MA[i]=b?m:MA[i]; } } } } }
bool pary(S&s){ if(!(PRAV&2))return false; const double po=CK-kPa(Ni[n_-1]); for(int q=1;q<n_;q++)for(int p=0;p<q;p++){ const int x=T_[p]+T_[q]; if(s.N[x]<INF/2&&s.N[x]+2.0*s.M[x]+Z.ZT(Nm[p],Nm[q])[T_[q]-T_[p]]<=po)return true; } return false; }
// Память: «цепочки нет» и «набор открыт» хешем (ошибка хеша может только не закрыть), периоды с полным ключом.
static uint64_t zob[HM]; static uint64_t smes(uint64_t x){ x^=x>>31; x*=0x9E3779B97F4A7C15ull; x^=x>>29; x*=0xBF58476D1CE4E5B9ull; return x^x>>32; } const int PB=20; static vector<uint64_t> netC,otkP;
uint64_t hT(){ uint64_t h=0; for(int i=0;i<n_;i++)h^=zob[T_[i]]; return h; } uint64_t hTN(){ uint64_t h=1; for(int i=0;i<n_;i++)h=smes(h^(uint64_t)(T_[i]*128+Nm[i])); return h|1; }
struct KeyH{ size_t operator()(const basic_string<short>&s)const{ uint64_t h=7; for(short c:s)h=smes(h^(unsigned short)c); return h; } }; unordered_map<basic_string<short>,array<int,4>,KeyH> perM;
long prK=0,prKX=0,prCe=0,prCeX=0,prPe=0,prPeX=0;
bool kraj(){ Sert c; if(!(PRAV&16)||!KR.zakryt(T_,n_,Ni,R_,Yi,n_-1,c))return false; zK++; if(PROV){ prK++; if(!provKraj(k,L,SG,n0,sA,T_,Nm,n_,c))prKX++; } return true; }
// Цепочка: сумма R в N, поле в M; посылки сдвинуты на -sd. -1: нет. dost: хватит такой цены w = N+2M.
int cep(const array<int,2>*f,int nf,int B,int dost,int sd,int&N,int&M){ vyv++; Y.sdvig=sd; Y.tj=T_[n_-1]; int w=Y.est(T_,n_,R_,f,nf,B,dost,POP); if(w<0)return -1; N=Y.cN;M=Y.cM; if(porcha==6)N=max(0,N-R_[n_-1]); if(porcha==8)M=0; if(PROV){ prCe++; if(!provCep(vector<array<int,2>>(f,f+nf),T_,n_,R_,Y.kletki,N)||!provPole(Y.kletki,sd,T_[n_-1],M))prCeX++; } return N+2*M; }
// Периоды: КП с периодом и правило П. novaya: только основания с последней строкой.
bool period(S&s,bool vse){ for(int j=0;j<s.ns;j++)if(s.su[j]<3000){ const int q=s.sd[j]; if(PRAV&16){ Sert c; if(KR.period(T_,n_,Ni,R_,Yi,q,s.su[j],s.sz[j],c)||KR.krPeriod(T_,n_,Ni,R_,q,s.su[j],s.sz[j],c)){ zK++; if(PROV){ prK++; if(!provKraj(k,L,SG,n0,sA,T_,Nm,n_,c))prKX++; } return true; } }
  if(PRAV&8){ const int mu=max(s.sz[j],T_[n_-1]); for(int b=vse?1:n_-1;b<n_;b++)for(int a=0;a<b;a++){ const int h=T_[b]-T_[a]; if(h%q)continue; if(praviloP(k,q,h/q,Ni[a],Ni[b],R_[a],SG,mu,s.su[j],porcha==9?1:porcha==10?2:0)){ zP++; if(PROV){ prPe++; { bool ok=provP(k,L,SG,Ni[a],Ni[b],q,h/q,mu,s.su[j]); for(double kk=k+1;ok&&kk<9.0*q*q+100;kk+=7+kk/40)ok=provP(kk,L,SG,Ni[a],Ni[b],q,h/q,mu,s.su[j]); /* и при больших k до перелома */ if(!ok)prPeX++; } } return true; } } } } return false; }
// Высокие наборы: цена сдвига на x вниз шагами вершины; отказ только оставляет набор открытым.
static int Dv[62][HM],Dm[62][HM]; static bool estD[62]; void schitD(int lv){ static S q; const S&s=st[lv]; for(int i=0;i<2*HM;i++){q.N[i]=INF;q.M[i]=0;} memcpy(q.E,s.E,sizeof(S)-2*sizeof(s.N)); q.N[H]=0; relax(q,2*H,2,false); for(int x=0;x<=H;x++){Dv[lv][x]=q.N[H-x];Dm[lv][x]=q.M[H-x];} estD[lv]=true; }
int estSmysl(const S&s,int lv){ const int r=n_-1,h=T_[r]; double nu=-1e9; int en=INF; const double po=CK-kPa(Ni[r]); for(int p=0;p<r;p++)en=min(en,s.N[T_[p]+h]+R_[p]); for(int q=1;q<n_;q++)for(int p=0;p<q;p++){ const double nado=po-Z.ZT(Nm[p],Nm[q])[T_[q]-T_[p]]; nu=max(nu,nado); const int x=2*h-T_[p]-T_[q]; if(x<=H&&R_[r]+Dv[lv][x]+2.0*Dm[lv][x]<=nado)return 2; } if(en>nu+1)return 0;
 for(int a=0;a<r;a++){ const int d=h-T_[a],e=s.N[T_[a]+h]+R_[a],me=s.M[T_[a]+h]; if(e>nu||me>GP||d>GP)continue; for(int q=1;q<n_;q++)for(int p=0;p<q;p++){ const int x=T_[p]+T_[q]; const double nado=po-Z.ZT(Nm[p],Nm[q])[T_[q]-T_[p]]; if(x+d<2*HM){ const int m=max(s.M[x+d]+d,me); if(m<=GP&&s.N[x+d]+e+2.0*m<=nado)return 2; } if(x>=d){ const int m=max(s.M[x-d]+d,me); if(m<=GP&&s.N[x-d]+d+e+2.0*m<=nado)return 2; } } }
 return h<=ENG; }
bool trojki(int r){ if(!(PRAV&1))return false; const int h=T_[r]; if(sk)for(int p=0;p<r;p++)if(L+(double)Z.Z0[Nm[p]][T_[p]]+Z.Z0[Nm[r]][h]+Z.ZT(Nm[p],Nm[r])[h-T_[p]]+kTr(Ni[p],Ni[r])<=CK)return true; for(int p=0;p<r;p++){ double z=Z.ZT(Nm[p],Nm[r])[h-T_[p]]+R_[p]; if(z>=CK)continue; for(int q=p+1;q<r;q++) if(z+(double)Z.ZT(Nm[p],Nm[q])[T_[q]-T_[p]]+Z.ZT(Nm[q],Nm[r])[h-T_[q]]+kTr(Ni[q],Ni[r])<=CK)return true; } return false; }
bool ubit(S&s,bool proba){ int r=n_-1,h=T_[r]; if(r==0)return false; if(trojki(r)){zT++;return true;} if(kraj()||period(s,false))return true;
 modsNov(n_-2);
 { long l=2; for(int i=0;i<nm&&l<=LMAX;i++)l=l/__gcd(l,(long)moduli[i])*moduli[i]; if((PRAV&24)&&n_>=3&&l<=LMAX&&h<=HPER){ const int nn=n_; bool nov=false; // периоды l, 2l, ... до QM: для каждого самый дешёвый найденный вывод; строки выше HPER к ним не привлекаем
   for(int d=(int)l;d==(int)l||d<=QM;d+=(int)l){ int j=0; while(j<s.ns&&s.sd[j]!=d)j++; if(j==s.ns&&j>=NPER)break; if(j<s.ns&&s.su[j]<=4*(int)R_[0]+d)continue; const int B=3*min(h,60)+4*d+10; int N1=3000,N2=3000,M=0,zr=0; static basic_string<short> kp; kp.clear(); kp.push_back(d); kp.push_back(B); for(int i=0;i<nn;i++){kp.push_back(T_[i]);kp.push_back(R_[i]);} auto it=PAM?perM.find(kp):perM.end();
    if(it!=perM.end()){ N1=it->second[0];N2=it->second[1];zr=it->second[2];M=it->second[3]; } else { int a,m; array<int,2> f[2]={{1,0},{0,d}},g[2]={{1,0},{0,-d}}; if(cep(f,2,B,-1,0,a,m)>=0){N1=min(a,3000);M=max(M,Y.cZ);zr=Y.cZ;} if(N1<3000&&d==(int)l&&cep(g,2,B,-1,0,a,m)>=0){N2=min(a,3000);M=max(M,Y.cZ);} if(PAM){ if(perM.size()>2000000)perM.clear(); perM[kp]={N1,N2,zr,M}; } }
    if(N1>=3000)break; if(j==s.ns){ s.ns++; s.sd[j]=d;s.su[j]=INF/4;s.sv[j]=INF/4;s.sm[j]=0;s.sz[j]=0; } if(N1+2*zr<s.su[j]+2*s.sz[j]){ s.su[j]=N1;s.sz[j]=zr;s.sv[j]=N2<3000?N2:INF/4;s.sm[j]=M;nov=true; } }
   if(nov&&period(s,true))return true; } }
 if(!(PRAV&2))return false; int per=1; if(proba&&TROP){ const int lv=r-1; if(!estD[lv]){ n_--; schitD(lv); n_++; } per=estSmysl(s,lv); if(per==2){zC++;return true;} if(!per&&h>ENG)return false; }
 if(R_[r]<s.N[2*h]+2*s.M[2*h]){s.N[2*h]=R_[r];s.M[2*h]=0;} if(per){ relax(s); if(pary(s)){zC++;return true;} }
 if(h>ENG||!(PRAV&4))return false; pair<double,int> pr[66]; int np=0; for(int p=0;p<r;p++)if(odna(p,r)&&s.N[T_[p]+h]>20){ double z=Z.ZT(Nm[p],Nm[r])[h-T_[p]]; pr[np++]={z+R_[p]+(z>CK?1e6:0),p}; } if(!np)return false; sort(pr,pr+np);
 bool izm=false; const bool pm=PAM&&r>glubDel; const uint64_t ht=pm?hT():0; const double po=CK-kPa(Ni[r]);
 for(int j=0;j<np&&j<4;j++){ const int p=pr[j].second,x=T_[p]+h; uint64_t key=0,*yach=nullptr; if(pm){ key=smes(ht+p)|1; yach=&netC[key>>(64-PB)]; if(*yach==key)continue; }
  const double z=Z.ZT(Nm[p],Nm[r])[h-T_[p]]; array<int,2> f[2]={{1,-T_[p]},{3,h}}; int N,M; const int w=cep(f,2,2*h+20,proba?(int)floor(po-z-1e-3):-1,T_[p],N,M); if(w<0){ if(yach&&!Y.dolgo)*yach=key; continue; } if(M>GP)continue; if(w+z<=po){zC++;return true;} if(w<s.N[x]+2*s.M[x]){s.N[x]=N;s.M[x]=M;izm=true;} }
 if(izm){ relax(s); if(pary(s)){zC++;return true;} } return false; }
bool hvost(int h0,int r){ if(!(PRAV&1))return false; if(sk)for(int p=0;p<n_;p++)if(L+(double)Z.Z0[Nm[p]][T_[p]]+Z.Z0S[r][h0]+Z.SZ(Nm[p],r)[h0-T_[p]]+kTr(Ni[p],n0+r)<=CK)return true; for(int p=0;p<n_;p++){ double a=R_[p]+Z.SZ(Nm[p],r)[h0-T_[p]]; if(a>=CK)continue; for(int q=p+1;q<n_;q++) if(a+(double)Z.ZT(Nm[p],Nm[q])[T_[q]-T_[p]]+Z.SZ(Nm[q],r)[h0-T_[q]]+kTr(Ni[q],n0+r)<=CK)return true; } return false; }
// Цена набора со строкой на высоте h из [h0, H1) при номере r: наименьшая из троек и пар, вместе с краями.
void ceny(S&s,int r,int h0,int H1,float*m){ for(int h=h0;h<H1;h++)m[h]=1e9f; const float pa=kPa(n0+r);
 for(int p=0;p<n_;p++){ int tp=T_[p]; const float*z=Z.ZT(Nm[p],r); const int*N=s.N+tp,*Mm=s.M+tp; float Rp=R_[p];
  if(PRAV&2){
  #pragma GCC ivdep
  for(int h=h0;h<H1;h++){ float w=(float)(N[h]+2*Mm[h])+z[h-tp]+pa; m[h]=m[h]<w?m[h]:w; } }
  if(!(PRAV&1))continue;
  if(sk){ float a=L+Z.Z0[Nm[p]][tp]+kTr(Ni[p],n0+r);
   #pragma GCC ivdep
   for(int h=h0;h<H1;h++){ float w=a+Z.Z0[r][h]+z[h-tp]; m[h]=m[h]<w?m[h]:w; } }
  for(int q=p+1;q<n_;q++){ float a=Rp+Z.ZT(Nm[p],Nm[q])[T_[q]-tp]+kTr(Ni[q],n0+r); if(a>=CK)continue; const float*y=Z.ZT(Nm[q],r); int tq=T_[q];
   #pragma GCC ivdep
   for(int h=h0;h<H1;h++){ float w=a+z[h-tp]+y[h-tq]; m[h]=m[h]<w?m[h]:w; } } } }
bool vTabl(int h,int lo,int hi){ if(sk)return false; for(int m=lo;m<=hi;m++){ bool z=false; for(auto&a:tabl)if(a[0]==m&&h>=a[1]&&(a[2]<0||h<=a[2])){z=true;break;} if(!z)return false; } return true; }
void dobavit(int lv,int h,int nom_){ S&s=st[lv]; T_[n_]=h; Nm[n_]=nom_; Ni[n_]=n0+nom_; Yi[n_]=sA+h; R_[n_]=Rr(nom_); S&t=st[lv+1]; int K=min(2*HM,2*H+4); memcpy(t.N,s.N,K*sizeof(int)); memcpy(t.M,s.M,K*sizeof(int)); for(int i=K;i<2*HM;i++){t.N[i]=INF;t.M[i]=0;} memcpy(t.E,s.E,sizeof(S)-2*sizeof(s.N)); n_++; }
// ПРОСМОТР (лемма Ц3): как в razbor83.cpp. Y = {y >= G} и, если kl >= 0, ещё y = kl по модулю mo.
struct Prosm{ vector<array<int,2>> deti; int nomer; int G,mo,kl; };
bool luchTabl(int q){ if(sk)return false; for(int m=n_;m<=q;m++){ bool z=false; for(auto&a:tabl)if(a[0]==m&&a[1]<=H+1&&a[2]<0)z=true; if(!z)return false; } return true; }
const int BL=24; struct Svid{ vector<vector<int>> t; long bylo=0,plokho=0; } sv;
void svideteli(){ int m=ENV("SVID",0); mt19937 g(7); for(int i=0;i<m;i++){ vector<int> t{0}; int v=g()%4,h=0; while(h<=H){ h+= v==0?1+g()%2: v==1?1+g()%6: v==2?1+g()%40: g()%6?1+g()%3:1+g()%60; t.push_back(h); } sv.t.push_back(t); } }
void svProv(int h0,const Prosm&P,const vector<int>&zk,int yl){ for(auto&t:sv.t){ int j=0; bool o=true; for(int i=0;i<n_&&o;i++){ while(j<(int)t.size()&&t[j]<T_[i])j++; o=j<(int)t.size()&&t[j]==T_[i]&&j<=Nm[i]; } if(!o)continue; sv.bylo++; bool ok=false;
  for(j++;j<(int)t.size();j++){ int y=t[j]; if(y>=yl){ok=j<=P.nomer;break;} if(zk[y-h0]>=0){ ok=j<=zk[y-h0]; break; } if(y>=P.G||P.kl>=0&&y%P.mo==P.kl){ for(auto&a:P.deti)if(a[0]==y)ok=j<=a[1]; break; } } if(j>=(int)t.size())ok=true; if(!ok)sv.plokho++; } }
short zakN[62][HM],otkN[62][HM]; void ubratPamyat(int lv,int h0){ for(int y=h0;y<=H+1;y++){zakN[lv][y]=-1;otkN[lv][y]=30000;} }
bool mesto(int lv,int y,int q){ if(q<=zakN[lv][y]||porcha==4&&zakN[lv][y]>=0)return true; if(q>=otkN[lv][y])return false; prob++; dobavit(lv,y,q); bool u=ubit(st[lv+1],true); n_--; if(u)zakN[lv][y]=q; else otkN[lv][y]=q; return u; }
// --- PROV=1: закрытия заново отдельным кодом (proverka_m.h) ---
long prC=0,prP=0,prL=0,prL8=0,prX=0,prD=0,prF=0; double zc(int a,int b,int d,int sg){ return cenaProv(k,L,SG,a,b,d,sg); } // a, b полные номера
double svezh(S&s,int y,int q){ double w=1e18; const int nq=n0+q; for(int j=0;j<n_;j++){ double zj=zc(Ni[j],nq,y-T_[j],SG); if(y<=H){ int x=T_[j]+y; if(s.N[x]<INF/2)w=min(w,(double)s.N[x]+2*s.M[x]+zj+nq+8); } if(sk)w=min(w,L+maxProv(k,L,SG,0,Ni[j],sA+T_[j],sB<0?-1:sB+T_[j],SG)+maxProv(k,L,SG,0,nq,sA+y,sB<0?-1:sB+y,SG)+zj+Ni[j]+nq+16); for(int i=0;i<j;i++)w=min(w,R_[i]+zc(Ni[i],Ni[j],T_[j]-T_[i],SG)+zc(Ni[i],nq,y-T_[i],SG)+zj+Ni[j]+nq+16); } return w; }
// Перенос заново и полностью: все шаги, все места, до неподвижной точки (для закрытий, которые relax с девятью шагами не повторил).
bool provPolno(int lv,int y,int q){ dobavit(lv,y,q); const S&s=st[lv+1]; const int V=2*H+1; vector<long> N(V),M(V); for(int i=0;i<V;i++){N[i]=s.N[i];M[i]=s.M[i];} if(2*y<V&&R_[n_-1]<N[2*y]+2*M[2*y]){N[2*y]=R_[n_-1];M[2*y]=0;} bool izm=true,zak=false; const double po=CK-Ni[n_-1]-8+0.02;
 for(int kr=0;kr<30&&izm&&!zak;kr++){ izm=false; vector<array<long,4>> sh; for(int a=0;a<n_;a++)for(int b=a+1;b<n_;b++){ const int x=T_[a]+T_[b]; if(x<V&&N[x]<INF/2){ sh.push_back({T_[b]-T_[a],N[x]+R_[a],(long)(T_[b]-T_[a])+N[x]+R_[a],M[x]}); if(N[x]+2.0*M[x]+zc(Ni[a],Ni[b],T_[b]-T_[a],SG)<=po)zak=true; } }
  for(int j=0;j<s.ns;j++)sh.push_back({s.sd[j],s.sv[j],s.su[j],s.sm[j]}); for(auto&z:sh){ const int d=z[0]; auto t=[&](int x,int iz,long c){ long m=max(M[iz]+d,z[3]),w=N[iz]+c; if(N[iz]<INF/2&&m<=GP&&w+2*m<N[x]+2*M[x]){N[x]=w;M[x]=m;izm=true;} }; for(int x=0;x<V;x++){ if(x+d<V)t(x,x+d,z[1]); if(x>=d)t(x,x-d,z[2]); } } }
 n_--; if(zak)prF++; return zak; }
void provMesto(int lv,int y,int q,bool deshevo){ if(deshevo){ if(++prC%3==0&&svezh(st[lv],y,q)>CK+0.02)prX++; } else if(q>zakN[lv][y])prX++; else if(++prP%2==0){ const int tr=TROP; TROP=0; const auto z0=zT,c0=zC,p0=zP,k0=zK; bool ok=false; for(int g:{q,(int)zakN[lv][y]}){ /* закрытое при номере g закрыто и при меньшем */ dobavit(lv,y,g); const auto t0=zT; bool u=ubit(st[lv+1],true); n_--; if(u&&zT>t0&&svezh(st[lv],y,g)>CK+0.02)u=false; if(u||provPolno(lv,y,g)){ok=true;break;} } zT=z0;zC=c0;zP=p0;zK=k0; TROP=tr; if(!ok)prX++; } }
void provLuch(int lv,int y,int q){ static mt19937 g(5); const int nq=n0+q; for(int t=0;t<8;t++){ const bool vys=t>=6; int h= t<3?y+g()%40: t<5?y+g()%(H+1000): t<6?max(y,(int)k-1000-sA-(int)(g()%(int)(k/4))): max(y,(int)k-sA+(t==6?0:(int)(g()%(int)k))); if(h-T_[n_-1]<q-Nm[n_-1])continue; prL++; prL8+=vys; const int sg=vys?8:SG; double w=1e18;
  for(int b=0;b<n_;b++){ double zb=zc(Ni[b],nq,h-T_[b],sg); if(sk)w=min(w,L+maxProv(k,L,SG,0,Ni[b],sA+T_[b],sB<0?-1:sB+T_[b],SG)+maxProv(k,L,SG,0,nq,sA+h,sB<0?-1:sB+h,sg)+zb+Ni[b]+nq+16); for(int a=0;a<b;a++)w=min(w,R_[a]+zc(Ni[a],Ni[b],T_[b]-T_[a],SG)+zc(Ni[a],nq,h-T_[a],sg)+zb+Ni[b]+nq+16); } if(w>CK+0.02)prX++; } }
bool prosmotr(int lv,int G,int mo,int kl,size_t predel,Prosm&P){ S&s=st[lv]; const float ck=(float)CK*0.999999f; int h0=T_[n_-1]+1,q=Nm[n_-1]+1; P.deti.clear(); P.G=G;P.mo=mo;P.kl=kl; static float m[HM+BL]; int gotovo=h0; vector<int> zk; bool sl=!sv.t.empty();
 for(int y=h0;;y++){ if(q>=PV-1)return false; if(y>H){ if(hvost(H+1,q)||luchTabl(q)){P.nomer=q;if(sl)svProv(h0,P,zk,H+1);return true;} return false; }
  if(((y-h0)&7)==0||y==G)if(hvost(y,q)||porcha==2&&hvost(y,max(q-3,Nm[n_-1]+1))){P.nomer=q;if(PROV)provLuch(lv,y,q);if(sl)svProv(h0,P,zk,y);return true;}
  if(y>=gotovo){ gotovo=min(y+BL,H+1); ceny(s,q,y,gotovo,m); }
  const bool deshevo=m[y]<=ck,tab=!deshevo&&vTabl(y,n_,q); if(deshevo||tab||mesto(lv,y,q)){ if(PROV&&!tab)provMesto(lv,y,q,deshevo); if(sl)zk.push_back(q); continue; } if(sl)zk.push_back(-1); if(stop)return false;
  if(y<G&&!(kl>=0&&y%mo==kl)){ if(porcha!=1){q++; if(porcha!=3)gotovo=y+1;} } else { P.deti.push_back({y,q}); if(P.deti.size()>predel)return false; } } }
uint64_t hPD=1; uint64_t otp(uint64_t h,const array<int,2>&a){ h=smes(h^hTN()); return smes(h^(uint64_t)(a[0]*128+a[1])); }
bool ver_(int lv,long&bud,bool proba){ if(stop)return false; if(proba&&--bud<0)return false; if((++ver&15)==0&&sek()>Tlim||BUD&&ver>(unsigned)BUD){stop=true;return false;} maxn=max(maxn,n_); maxh=max(maxh,T_[n_-1]);
 auto plokho=[&]{ if(!proba&&plohie.size()<3000)plohie.push_back(vector<int>(T_,T_+n_)); return false; };
 if(Nm[n_-1]+1>=PMAX||n_>=60)return plokho(); S&s=st[lv]; relax(s,H+T_[n_-1]+2,1); const int h0=T_[n_-1]+1; Prosm P,O; ubratPamyat(lv,h0); modsVersh(lv); estD[lv]=false;
 const bool svob=n_>glubDel; if(svob&&prosmotr(lv,INT_MAX,1,-1,0,P)){upor++;return true;} // до упора: ни одной ветви
 bool vse=prosmotr(lv,h0,1,-1,SIZE_MAX,O); if(stop)return false; if(!vse){ hvo++; return plokho(); } if(O.deti.empty())return true;
 if(!svob){ for(auto&a:O.deti){ if(stop)return false; if(n_==PD){ hPD=otp(hPD,a); if((int)(nom++%MCH)!=CH)continue; } bool chuzhaya=false; for(auto&d:dele)if(d.gl==n_){ d.h=otp(d.h,a); if((int)(d.nom++%d.vsego)!=d.chast)chuzhaya=true; } if(chuzhaya)continue;
   dobavit(lv,a[0],a[1]); if(!ubit(st[lv+1],false)&&!ver_(lv+1,bud,proba))vse=false; n_--; if(proba&&!vse)return false; } return vse; }
 vector<Prosm> va; if(NV)for(int j=0;j<8&&j<(int)O.deti.size();j++){ if(stop)return false; if(prosmotr(lv,O.deti[j][0]+1,1,-1,O.deti.size(),P))va.push_back(P); }
 if(NV&&KLASS)for(int mo=2;mo<=4;mo++)for(int kl=0;kl<mo;kl++){ if(stop)return false; if(prosmotr(lv,INT_MAX,mo,kl,O.deti.size(),P))va.push_back(P); }
 stable_sort(va.begin(),va.end(),[](const Prosm&a,const Prosm&b){return a.deti.size()<b.deti.size();}); if((int)va.size()>NV)va.resize(NV);
 auto razobrat=[&](const vector<array<int,2>>&d,long&b,bool pr){ bool ok=true; for(auto&a:d){ if(stop)return false; dobavit(lv,a[0],a[1]); bool u=ubit(st[lv+1],false)||ver_(lv+1,b,pr); n_--; if(!u){ ok=false; if(pr)return false; } } return ok; };
 for(auto&x:va){ long b=(long)(KAP*x.deti.size())+4; if(proba)b=min(b,bud/2); long b0=b; bool ok=razobrat(x.deti,b,true); if(proba)bud-=b0-max(b,0L); if(ok){pryg++;return true;} if(stop||(proba&&bud<=0))return false; }
 return razobrat(O.deti,bud,proba); }
// ОБМАН: сплошная расстановка (A и B отрезки по 2k+2, S и D средние) с не больше чем двумя выброшенными строками это настоящее накрытие, l = 0, sigma <= 4. Без КР (KRAJ без бита 1) ни одно правило не вправе закрыть никакую часть её строк с настоящими номерами.
// obman k L sigma H секунд зерно: случайные подмножества строк; строки добавляются по одной, проверяется каждое добавление и хвост. В скоплениях строка номер m стоит на высоте m+(дыр ниже).
int obman(int zerno,double sek_){ mt19937 g(zerno); long nab=0,prov=0,zakr=0,hv=0; while(sek()<sek_){ int dyr=g()%3,R=g()%3==0?59:8+g()%40; vector<int> d; for(int i=0;i<dyr;i++)d.push_back(1+g()%(g()%2?12:R)); sort(d.begin(),d.end()); d.erase(unique(d.begin(),d.end()),d.end()); int m=g()%3?0:1+g()%15; auto svob=[&](int y){ return !binary_search(d.begin(),d.end(),y); }; auto nomer=[&](int y){ return y-(int)(lower_bound(d.begin(),d.end(),y)-d.begin()); }; int niz=0; if(m){ while(!svob(niz)||nomer(niz)!=m)niz++; } if((sk?1:0)!=(m?1:0)||sk&&m!=n0)continue;
  if(sk&&(niz<sA||sB>=0&&niz>sB))continue; n_=1; T_[0]=0; int cel=3+g()%12; vector<int> ys; for(int y=1;y<=R&&y<=H;y++)if(svob(niz+y))ys.push_back(y); shuffle(ys.begin(),ys.end(),g); if(g()%2&&(int)ys.size()>cel){ sort(ys.begin(),ys.end()); int a=g()%3; if(a)ys.erase(ys.begin(),ys.begin()+g()%(ys.size()-cel+1)); } if((int)ys.size()>cel)ys.resize(cel); sort(ys.begin(),ys.end()); nab++; int lv=0; modsVersh(0);
  for(int y:ys){ if(n_>=60)break; const int q=nomer(niz+y)-(m?m:0); if(q>=PMAX)break; estD[lv]=false; if(hvost(y,q)){hv++;break;} dobavit(lv,y,q); prov++; if(ubit(st[lv+1],g()%2)){ if(zakr++<5){ printf("ЗАКРЫТО НАСТОЯЩЕЕ: m=%d низ=%d дыры",m,niz); for(int x:d)printf(" %d",x); printf(" строки"); for(int i=0;i<n_;i++)printf(" %d/%d",T_[i],Nm[i]); puts(""); } break; } lv++; modsVersh(lv); } }
 printf("обман: наборов %ld, проверок %ld, закрыто правилами %ld, хвостом %ld\n",nab,prov,zakr,hv); return zakr||hv; }
int main(int c,char**v){ string rez=v[1]; sk=rez=="скоп"; k=atof(v[2]); L=atoi(v[3]); SG=atoi(v[4]); H=atoi(v[5]); Tlim=atof(v[6]); CK=k-0.05; sek(); if(sk){ n0=atoi(v[7]); sA=atoi(v[8]); sB=atoi(v[9]); PD=0; } else { CH=atoi(v[7]); MCH=atoi(v[8]); PD=2; for(int i=9;i+2<c;i+=3)tabl.push_back({atoi(v[i]),atoi(v[i+1]),atoi(v[i+2])}); }
 if(H+2>=HM||sk&&n0<1||k<KMIN||L>SG||sk&&SG<8&&(sB<0||sB+H>k-1)){ puts("вне условий"); return 1; }
 mt19937_64 g(11); for(auto&x:zob)x=g(); netC.assign(1<<PB,0); Z.init(k,L,SG,H,n0,sk,sA,sB); KR.init(k,L,SG);
 T_[0]=0; Nm[0]=0; Ni[0]=n0; Yi[0]=sA; R_[0]=Rr(0); n_=1; memset(&st[0],0,sizeof(S)); for(auto&x:st[0].N)x=INF; for(auto&x:st[0].E)x=INF; st[0].N[0]=R_[0]; st[0].Lp=1<<20; if(getenv("OBMAN"))return obman(atoi(getenv("OBMAN")),Tlim); svideteli(); glubDel=PD; for(auto&a:dele)glubDel=max(glubDel,a.gl); long bud0=0; bool vseOk=ver_(0,bud0,false); if(!vseOk&&!stop&&plohie.empty())plohie.push_back({-1});
 printf("%s %s",stop?"ОБРЫВ":plohie.empty()?"ok":"ОСТАТОК",rez.c_str()); for(int i=2;i<c;i++)printf(" %s",v[i]); printf(" | вершин %llu, проб %llu, поисков %llu, без хвоста %llu, строк до %d, высота до %d, до упора %llu, t=%.1f | закрыто Т %llu, Ц %llu, П %llu, краем %llu (КР %ld КП %ld КП* %ld пер %ld КР-пер %ld) |",ver,prob,vyv,hvo,maxn,maxh,upor,sek(),zT,zC,zP,zK,KR.bylo[1],KR.bylo[2],KR.bylo[4],KR.bylo[8],KR.bylo[16]);
 if(!stop){ printf(" деление %llu:%016llx",nom,(unsigned long long)hPD); for(auto&d:dele)printf(",%llu:%016llx",d.nom,(unsigned long long)d.h); printf(" |"); } int i=0; for(auto&p:plohie)if(i++<6){printf(" {");for(int x:p)printf("%d ",x);printf("}");}
 if(PROV)printf(" основания: цен %ld, остальных %ld (полным переносом %ld), лучей %ld (выше k-1 %ld), краёв %ld, периодов %ld, цепочек %ld, НЕЗАКОННЫХ %ld (цены, память, лучи %ld, края %ld, П %ld, цепочки %ld)",prC/3,prP/2,prF,prL,prL8,prK,prPe,prCe,prX+prKX+prPeX+prCeX,prX,prKX,prPeX,prCeX); if(!sv.t.empty())printf(" свидетелей %ld, потеряно %ld",sv.bylo,sv.plokho); puts(""); }

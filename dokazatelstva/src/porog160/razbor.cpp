// Разбор наборов нижних свободных строк (леммы о цвете и цепочках). vyvod.h возвращает заданный предел, если вывода нет: такое значение оценкой НЕ является. Вершина: набор строк t_0<...<t_{n-1}. Следующая строка на высоте h отсечена, если есть тройка (p,q,h) или пара (p,h)
// с ценой <= c*k. Ветвимся по неотсечённым h. Выше H одна общая оценка (тройка).
// режимы: осн k L sigma c H сек часть частей | скоп k L sigma c H сек n0 A B [часть частей] (B=-1: без верхней границы; sigma = 8 годится для любых высот, меньшая только до k-1).
// M: насколько надо расширить отрезок мест, чтобы оценка N была верна; больше ZAPAS не допускается
#include "cena_pary.h"
#include "vyvod.h"
const int HM=1760; double k,cel,CK; int L,SG,H; const int PR=46,PV=112; static float ZT[PR][PV][HM],SZ[PR][PV][HM]; static float Z0[PV][HM],Z0S[PV][HM]; // Z0: до строки 0 в режиме скоплений
int n0=0; bool sk=false; int Rr(int p){ p+=n0; return p?2*p+SG:L; } int PMAX=44,LMAX=72,ENG=100; double Tlim; bool stop=false; const int INF=1000000, ZAPAS=30000; int maxM=0;
struct S{ int N[2*HM]; int M[2*HM]; int E[HM]; int ME[HM]; int ns,sd[8],su[8],sv[8],Lp; }; static S st[50]; int T_[60],R_[60],n_=0; Vyvod V; unsigned long long ver=0,zakr=0,vyv=0,hvo=0,sbros=0; vector<vector<int>> plohie; int CH=0,MCH=1; unsigned long long nom=0; int maxn=0,maxh=0,PD=1; /* Дополнительное деление работы, переменная DELENIE="глубина:часть:частей,...": среди вершин из стольких строк берётся каждая частей-я. Все части вместе дают полный обход. */ struct Del{int gl,chast,vsego;unsigned long long nom;}; vector<Del> chitat(){ vector<Del> v; const char*s=getenv("DELENIE"); if(!s)return v; stringstream ss(s); string q; while(getline(ss,q,',')){ Del d{0,0,1,0}; if(sscanf(q.c_str(),"%d:%d:%d",&d.gl,&d.chast,&d.vsego)==3)v.push_back(d); } return v; } vector<Del> dele=chitat();
vector<array<int,3>> tabl; // {строк ниже, от, до}: такие скопления уже закрыты
double sek(){ static auto t0=chrono::steady_clock::now(); return chrono::duration<double>(chrono::steady_clock::now()-t0).count(); }
int moduli[80],nm=0; void mods(){ nm=0; int h=T_[n_-1]; for(int m=3;m<=h&&nm<80;m++){ int s=-1;bool ok=true; for(int i=1;i<n_;i++){int r=T_[i]%m; if(!r)continue; if(s<0)s=r; else if(s!=r){ok=false;break;}} if(ok)moduli[nm++]=m; } }
bool odna(int p,int q){ int d=T_[q]-T_[p]; if(d&1)return false; for(int i=0;i<nm;i++)if(d%moduli[i])return false; return true; }
void relax(S&s,int top=0,int its=5){ if(!top)top=2*T_[n_-1]+150; if(top>2*H)top=2*H; int hh=T_[n_-1]; for(int it=0;it<its;it++){ bool ch=false; for(int p=0;p<n_;p++)for(int q=p+1;q<n_;q++){ int e=s.N[T_[p]+T_[q]]+R_[p],d=T_[q]-T_[p]; if(e<s.E[d]){s.E[d]=e;s.ME[d]=s.M[T_[p]+T_[q]];ch=true;} } if(!ch&&it)break;
   int bd[10],nb=0; double bs[10]; auto dob1=[&](int m,auto key){ int a0=nb; for(int d=1;d<=hh;d++){ if(s.E[d]>=INF/2)continue; double v=key(d); int j; if(nb-a0<m)j=nb++; else if(v<bs[nb-1])j=nb-1; else continue; while(j>a0&&bs[j-1]>v){bs[j]=bs[j-1];bd[j]=bd[j-1];j--;} bs[j]=v;bd[j]=d; } }; dob1(5,[&](int d){return (double)s.E[d]+d;}); dob1(4,[&](int d){return (double)s.E[d]/d;});
   for(int j=0;j<nb+s.ns;j++){ const int d=j<nb?bd[j]:s.sd[j-nb],e=j<nb?s.E[d]:s.sv[j-nb],vv=j<nb?d+e:s.su[j-nb],me=j<nb?s.ME[d]:0; int*N=s.N,*Mm=s.M; if(me>ZAPAS)continue;
    #pragma GCC ivdep
    for(int a=0;a<=top-d;a++){ int w=N[a+d]+e,m=Mm[a+d]+d; m=m>me?m:me; int b=(w<N[a])&(m<=ZAPAS); N[a]=b?w:N[a]; Mm[a]=b?m:Mm[a]; }
    for(int b0=d;b0<=top;b0+=d){ int en=min(b0+d-1,top); int*A=N+b0,*B=N+b0-d,*MA=Mm+b0,*MB=Mm+b0-d; int n=en-b0+1;
     #pragma GCC ivdep
     for(int i=0;i<n;i++){ int w=B[i]+vv,m=MB[i]+d; m=m>me?m:me; int b=(w<A[i])&(m<=ZAPAS); A[i]=b?w:A[i]; MA[i]=b?m:MA[i]; } } } } }
bool pary(S&s){ for(int q=1;q<n_;q++)for(int p=0;p<q;p++){ int n=s.N[T_[p]+T_[q]]; if(n<INF/2&&2.0*n+ZT[p][q][T_[q]-T_[p]]<=CK)return true; } return false; }
bool ubit(S&s){ int r=n_-1,h=T_[r]; if(r==0)return false; if(sk)for(int p=0;p<r;p++)if(L+(double)Z0[p][T_[p]]+Z0[r][h]+ZT[p][r][h-T_[p]]<=CK)return true; for(int p=0;p<r;p++){ double z=ZT[p][r][h-T_[p]]+R_[p]; if(z>=CK)continue; for(int q=p+1;q<r;q++) if(z+(double)ZT[p][q][T_[q]-T_[p]]+ZT[q][r][h-T_[q]]<=CK)return true; }
 if(R_[r]<s.N[2*h]){s.N[2*h]=R_[r];s.M[2*h]=0;} relax(s); if(pary(s))return true; mods();
 { long l=2; for(int i=0;i<nm&&l<=LMAX;i++)l=l/__gcd(l,(long)moduli[i])*moduli[i]; if(n_>=3&&l<=LMAX&&(l<s.Lp||(s.ns&&s.su[s.ns-1]>8*(int)l))&&s.ns<8){ int d=(int)l,nn=n_; while(nn>3&&T_[nn-1]>80)nn--; int B=3*min(h,60)+4*d+10; int u=V.runf(T_,nn,R_,{{0,1,0},{0,0,d}},3000,B),w=V.runf(T_,nn,R_,{{0,1,0},{0,0,-d}},3000,B); vyv+=2; if(u<3000||w<3000){ s.sd[s.ns]=d;s.su[s.ns]=u<3000?u:INF/4;s.sv[s.ns]=w<3000?w:INF/4;s.ns++; s.Lp=d; relax(s); if(pary(s))return true; } } }
 if(h>ENG)return false; vector<pair<double,int>> pr; for(int p=0;p<r;p++)if(odna(p,r)&&s.N[T_[p]+h]>60)pr.push_back({ZT[p][r][h-T_[p]]+R_[p]+(ZT[p][r][h-T_[p]]>CK?1e6:0),p}); if(pr.empty())return false; sort(pr.begin(),pr.end()); int m=0; bool izm=false; for(auto&a:pr){ if(++m>4)break; int sg=T_[a.second]+h; int lim=min(4000,s.N[sg]); vyv++; int x=V.run(T_,n_,R_,a.second,r,lim,3*h+5); if(x<lim&&x<s.N[sg]){s.N[sg]=x;s.M[sg]=0;izm=true;} }
 if(izm){relax(s); return pary(s);} return false; }
static float mn[50][HM];
bool hvost(int h0){ int r=n_; if(sk)for(int p=0;p<n_;p++)if(L+(double)Z0[p][T_[p]]+Z0S[r][h0]+SZ[p][r][h0-T_[p]]<=CK)return true; for(int p=0;p<n_;p++){ double a=R_[p]+SZ[p][r][h0-T_[p]]; if(a>=CK)continue; for(int q=p+1;q<n_;q++) if(a+(double)ZT[p][q][T_[q]-T_[p]]+SZ[q][r][h0-T_[q]]<=CK)return true; } return false; }
// Набор закрыт, что бы ни стояло на высотах [h0, D): первая строка на высоте >= D имеет номер не больше n_+(D-h0), а Z с номером верхней строки не убывает.
unsigned long long srazu=0;
const int OKNO=64; // смотрим на высоты [h0, h0+OKNO)
bool lyubye(S&s,int h0){ int w=min(OKNO,H-h0-1); if(w<2)return false; relax(s,h0+w+T_[n_-1]+1,1); static float mm[OKNO+1]; int rh=n_+w, U[OKNO+2];
 for(int it=0;it<3;it++){ for(int i=0;i<w;i++)mm[i]=1e9f; if(rh>=PV)rh=PV-1; int qi[OKNO+1]; for(int i=0;i<w;i++)qi[i]=min(rh,n_+i); // строка на высоте h0+i имеет номер не больше qi
  for(int p=0;p<n_;p++){ int tp=T_[p]; float yy[OKNO+1]; for(int i=0;i<w;i++)yy[i]=ZT[p][qi[i]][h0+i-tp]; const int*N=s.N+tp+h0; for(int i=0;i<w;i++){ float v=2.0f*N[i]+yy[i]; mm[i]=mm[i]<v?mm[i]:v; } if(sk){ float a=L+Z0[p][tp]; for(int i=0;i<w;i++){ float v=a+Z0[qi[i]][h0+i]+yy[i]; mm[i]=mm[i]<v?mm[i]:v; } }
   for(int q=p+1;q<n_;q++){ float a=R_[p]+ZT[p][q][T_[q]-tp]; if(a>=CK)continue; for(int i=0;i<w;i++){ float v=a+yy[i]+ZT[q][qi[i]][h0+i-T_[q]]; mm[i]=mm[i]<v?mm[i]:v; } } }
  float ck=(float)CK*0.999999f; U[0]=0; for(int i=0;i<w;i++)U[i+1]=U[i]+(mm[i]>ck); int nr=n_+U[w]; if(nr>=rh)break; rh=nr; }
 for(int i=1;i<=w;i++){ int D=h0+i,r=min(n_+U[i],PV-1); if(sk)for(int p=0;p<n_;p++)if(L+(double)Z0[p][T_[p]]+Z0S[r][D]+SZ[p][r][D-T_[p]]<=CK)return true; for(int p=0;p<n_;p++){ double a=R_[p]+SZ[p][r][D-T_[p]]; if(a>=CK)continue; for(int q=p+1;q<n_;q++) if(a+(double)ZT[p][q][T_[q]-T_[p]]+SZ[q][r][D-T_[q]]<=CK)return true; } } return false; }
void ver_(int lv){ // набор T_[0..n_), не закрыт
 if(stop)return; if((++ver&63)==0&&sek()>Tlim){stop=true;return;} maxn=max(maxn,n_); maxh=max(maxh,T_[n_-1]); if(n_>=PMAX){ plohie.push_back(vector<int>(T_,T_+n_)); return; }
 int r=n_,h0=T_[n_-1]+1; if(lyubye(st[lv],h0)){srazu++;return;} int H1=H+1; bool hv=false; { int lo=h0,hi=H1; if(hvost(H1)){ hv=true; while(lo<hi){ int m=(lo+hi)/2; if(hvost(m))hi=m; else lo=m+1; } H1=lo; } } if(!hv&&!sk)for(auto&a:tabl)if(a[0]==n_&&a[1]<=H1&&a[2]<0)hv=true; if(!hv){ hvo++; if(plohie.size()<3000)plohie.push_back(vector<int>(T_,T_+n_)); }
 S&s=st[lv]; if(H1>h0)relax(s,H1+T_[n_-1]+1,1); float*m=mn[lv]; for(int h=h0;h<H1;h++)m[h]=1e9f; 
 for(int p=0;p<n_;p++){ int tp=T_[p]; const float*z=ZT[p][r]; const int*N=s.N+tp; float Rp=R_[p]; 
  #pragma GCC ivdep
  for(int h=h0;h<H1;h++){ float w=2.0f*N[h]+z[h-tp]; m[h]=m[h]<w?m[h]:w; }
  if(sk){ float a=L+Z0[p][tp]; 
   #pragma GCC ivdep
   for(int h=h0;h<H1;h++){ float w=a+Z0[r][h]+z[h-tp]; m[h]=m[h]<w?m[h]:w; } }
  for(int q=p+1;q<n_;q++){ float a=Rp+ZT[p][q][T_[q]-tp]; if(a>=CK)continue; const float*y=ZT[q][r]; int tq=T_[q];
   #pragma GCC ivdep
   for(int h=h0;h<H1;h++){ float w=a+z[h-tp]+y[h-tq]; m[h]=m[h]<w?m[h]:w; } } }
 float ck=(float)CK*0.999999f; zakr++; for(int h=h0;h<H1&&!stop;h++) if(m[h]>ck){ if(n_==PD&&(int)(nom++%MCH)!=CH)continue; if(!dele.empty()){ bool chuzhaya=false; for(auto&a:dele)if(a.gl==n_&&(int)(a.nom++%a.vsego)!=a.chast)chuzhaya=true; if(chuzhaya)continue; }
   bool z=false; if(!sk)for(auto&a:tabl)if(a[0]==n_&&h>=a[1]&&(a[2]<0||h<=a[2])){z=true;break;} if(z){sbros++;continue;}
   T_[n_]=h; R_[n_]=Rr(n_); { S&t=st[lv+1]; int K=min(2*HM,max(2*h+400,H1+h+2)); memcpy(t.N,s.N,K*sizeof(int)); memcpy(t.M,s.M,K*sizeof(int)); for(int i=K;i<2*HM;i++){t.N[i]=INF;t.M[i]=0;} memcpy(t.E,s.E,sizeof(S)-2*sizeof(s.N)); } n_++; bool u=ubit(st[lv+1]); if(!u)ver_(lv+1); n_--; } }
int main(int c,char**v){ string rez=v[1]; sk=rez=="скоп"; k=atof(v[2]); L=atoi(v[3]); SG=atoi(v[4]); LP=8-SG; cel=atof(v[5]); H=atoi(v[6]); Tlim=atof(v[7]); CK=cel*k-0.05; sek(); int A=0,B=0; if(sk){ n0=atoi(v[8]); A=atoi(v[9]); B=atoi(v[10]);  if(c>12){ PD=3; CH=atoi(v[11]); MCH=atoi(v[12]); } } else { CH=atoi(v[8]); MCH=atoi(v[9]); PD=2; for(int i=10;i+2<c;i+=3)tabl.push_back({atoi(v[i]),atoi(v[i+1]),atoi(v[i+2])}); }
 if(H+2>=HM||H+1>(int)floor(DAL*(4*k+1))){ puts("H велико"); return 1; }
 for(int p=0;p<PMAX;p++)for(int q=p+1;q<PV;q++){ for(int d=0;d<=H+1;d++)ZT[p][q][d]= d<q-p?1e9f:(float)max_Z(k,Rr(p),n0+p,n0+q,d,d); float m=(float)max_Z(k,Rr(p),n0+p,n0+q,H+2,-1); for(int d=H+1;d>=0;d--){ if(d>=q-p)m=max(m,ZT[p][q][d]); SZ[p][q][d]=m; } }
 if(sk)for(int q=0;q<PV;q++){ for(int d=0;d<=H+1;d++)Z0[q][d]=(float)max_Z(k,L,0,n0+q,A+d,B<0?-1:B+d); float m=(float)max_Z(k,L,0,n0+q,A+H+2,-1); for(int d=H+1;d>=0;d--){ m=max(m,(float)max_Z(k,L,0,n0+q,A+d,A+d)); Z0S[q][d]=m; } }
 T_[0]=0; R_[0]=Rr(0); n_=1; memset(&st[0],0,sizeof(S)); for(auto&x:st[0].N)x=INF; for(auto&x:st[0].E)x=INF; st[0].N[0]=R_[0]; st[0].ns=0; st[0].Lp=1<<20; ver_(0);
 printf("%s %s",stop?"ОБРЫВ":plohie.empty()?"ok":"ОСТАТОК",rez.c_str()); for(int i=2;i<c;i++)printf(" %s",v[i]); printf(" | вершин %llu, сразу %llu, выводов %llu, по таблице %llu, без хвоста %llu, строк до %d, высота до %d, t=%.0f |",ver,srazu,vyv,sbros,hvo,maxn,maxh,sek()); int i=0; for(auto&p:plohie)if(i++<6){printf(" {");for(int x:p)printf("%d ",x);printf("}");} puts(""); }

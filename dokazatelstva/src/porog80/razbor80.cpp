// Разбор наборов нижних свободных строк (леммы о цвете и цепочках). vyvod.h возвращает заданный предел, если вывода нет: такое значение оценкой НЕ является. Вершина: набор строк t_0<...<t_{n-1}. Следующая строка на высоте h отсечена, если есть тройка (p,q,h) или пара (p,h)
// с ценой <= c*k. Ветвимся по неотсечённым h. Выше H одна общая оценка (тройка).
// режимы: осн k L sigma c H сек часть частей | скоп k L sigma c H сек n0 A B [часть частей] (B=-1: без верхней границы; sigma = 8 годится для любых высот, меньшая только до k-1).
// M: насколько надо расширить отрезок мест, чтобы оценка N была верна; больше ZAPAS не допускается
#include "cena80.h"
#include "vyvod.h"
const int HM=1760; double k,cel,CK; int L,SG,H; const int PR=46,PV=112; static float ZT[PR][PV][HM],SZ[PR][PV][HM]; static float Z0[PV][HM],Z0S[PV][HM]; // Z0: до строки 0 в режиме скоплений
int n0=0; bool sk=false; int Rr(int p){ p+=n0; return p?2*p+SG:L; } int PMAX=44,LMAX=72; const int ENG=300,ZKL=1700; /* цепочки ищем при высоте строк до ENG; клетки цепочки не дальше 3*ENG+5 от столбца и 4*ENG+5 от места x */ static_assert(4*ENG+5<=ZKL,"клетки цепочек дальше z"); double Tlim; bool stop=false; const int INF=1000000, ZAPAS=16000; int maxM=0;
struct S{ int N[2*HM]; int M[2*HM]; int E[HM]; int ME[HM]; int ns,sd[8],su[8],sv[8],Lp; }; static S st[50]; int T_[60],R_[60],n_=0; int Nm[60]; /* Nm[i]: верхняя оценка номера i-й известной строки (без прыжков равна i) */ const bool PRYZH=!getenv("PRYZH")||atoi(getenv("PRYZH")); const int JM=6; unsigned long long pryg=0; Vyvod V; unsigned long long ver=0,zakr=0,vyv=0,hvo=0,sbros=0; vector<vector<int>> plohie; int CH=0,MCH=1; unsigned long long nom=0; int maxn=0,maxh=0,PD=1; /* Дополнительное деление работы, переменная DELENIE="глубина:часть:частей,...": среди вершин из стольких строк берётся каждая частей-я. Все части вместе дают полный обход. */ struct Del{int gl,chast,vsego;unsigned long long nom;}; vector<Del> chitat(){ vector<Del> v; const char*s=getenv("DELENIE"); if(!s)return v; stringstream ss(s); string q; while(getline(ss,q,',')){ Del d{0,0,1,0}; if(sscanf(q.c_str(),"%d:%d:%d",&d.gl,&d.chast,&d.vsego)==3)v.push_back(d); } return v; } vector<Del> dele=chitat();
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
bool pary(S&s){ for(int q=1;q<n_;q++)for(int p=0;p<q;p++){ int n=s.N[T_[p]+T_[q]]; if(n<INF/2&&2.0*n+ZT[Nm[p]][Nm[q]][T_[q]-T_[p]]<=CK)return true; } return false; }
bool ubit(S&s){ int r=n_-1,h=T_[r]; if(r==0)return false; if(sk)for(int p=0;p<r;p++)if(L+(double)Z0[Nm[p]][T_[p]]+Z0[Nm[r]][h]+ZT[Nm[p]][Nm[r]][h-T_[p]]<=CK)return true; for(int p=0;p<r;p++){ double z=ZT[Nm[p]][Nm[r]][h-T_[p]]+R_[p]; if(z>=CK)continue; for(int q=p+1;q<r;q++) if(z+(double)ZT[Nm[p]][Nm[q]][T_[q]-T_[p]]+ZT[Nm[q]][Nm[r]][h-T_[q]]<=CK)return true; }
 if(R_[r]<s.N[2*h]){s.N[2*h]=R_[r];s.M[2*h]=0;} relax(s); if(pary(s))return true; mods();
 { long l=2; for(int i=0;i<nm&&l<=LMAX;i++)l=l/__gcd(l,(long)moduli[i])*moduli[i]; if(n_>=3&&l<=LMAX&&(l<s.Lp||(s.ns&&s.su[s.ns-1]>8*(int)l))&&s.ns<8){ int d=(int)l,nn=n_; while(nn>3&&T_[nn-1]>80)nn--; int B=3*min(h,60)+4*d+10; int u=V.runf(T_,nn,R_,{{0,1,0},{0,0,d}},3000,B),w=V.runf(T_,nn,R_,{{0,1,0},{0,0,-d}},3000,B); vyv+=2; if(u<3000||w<3000){ s.sd[s.ns]=d;s.su[s.ns]=u<3000?u:INF/4;s.sv[s.ns]=w<3000?w:INF/4;s.ns++; s.Lp=d; relax(s); if(pary(s))return true; } } }
 if(h>ENG)return false; vector<pair<double,int>> pr; for(int p=0;p<r;p++)if(odna(p,r)&&s.N[T_[p]+h]>60)pr.push_back({ZT[Nm[p]][Nm[r]][h-T_[p]]+R_[p]+(ZT[Nm[p]][Nm[r]][h-T_[p]]>CK?1e6:0),p}); if(pr.empty())return false; sort(pr.begin(),pr.end()); int m=0; bool izm=false; for(auto&a:pr){ if(++m>4)break; int sg=T_[a.second]+h; int lim=min(4000,s.N[sg]); vyv++; int x=V.run(T_,n_,R_,a.second,r,lim,3*h+5); if(x<lim&&x<s.N[sg]){s.N[sg]=x;s.M[sg]=0;izm=true;} }
 if(izm){relax(s); return pary(s);} return false; }
static float mn[50][HM];
bool hvost(int h0,int r){ if(sk)for(int p=0;p<n_;p++)if(L+(double)Z0[Nm[p]][T_[p]]+Z0S[r][h0]+SZ[Nm[p]][r][h0-T_[p]]<=CK)return true; for(int p=0;p<n_;p++){ double a=R_[p]+SZ[Nm[p]][r][h0-T_[p]]; if(a>=CK)continue; for(int q=p+1;q<n_;q++) if(a+(double)ZT[Nm[p]][Nm[q]][T_[q]-T_[p]]+SZ[Nm[q]][r][h0-T_[q]]<=CK)return true; } return false; }
// Цена набора со строкой на высоте h из [h0, H1) при номере не больше r (наименьшая из троек и пар).
void ceny(S&s,int r,int h0,int H1,float*m){ for(int h=h0;h<H1;h++)m[h]=1e9f;
 for(int p=0;p<n_;p++){ int tp=T_[p]; const float*z=ZT[Nm[p]][r]; const int*N=s.N+tp; float Rp=R_[p];
  #pragma GCC ivdep
  for(int h=h0;h<H1;h++){ float w=2.0f*N[h]+z[h-tp]; m[h]=m[h]<w?m[h]:w; }
  if(sk){ float a=L+Z0[Nm[p]][tp];
   #pragma GCC ivdep
   for(int h=h0;h<H1;h++){ float w=a+Z0[r][h]+z[h-tp]; m[h]=m[h]<w?m[h]:w; } }
  for(int q=p+1;q<n_;q++){ float a=Rp+ZT[Nm[p]][Nm[q]][T_[q]-tp]; if(a>=CK)continue; const float*y=ZT[Nm[q]][r]; int tq=T_[q];
   #pragma GCC ivdep
   for(int h=h0;h<H1;h++){ float w=a+z[h-tp]+y[h-tq]; m[h]=m[h]<w?m[h]:w; } } } }
// Закрыто ли таблицей скоплений: у строки на высоте h номер от lo до hi, для каждого номера нужна своя запись.
bool vTabl(int h,int lo,int hi){ if(sk)return false; for(int m=lo;m<=hi;m++){ bool z=false; for(auto&a:tabl)if(a[0]==m&&h>=a[1]&&(a[2]<0||h<=a[2])){z=true;break;} if(!z)return false; } return true; }
void dobavit(int lv,int h,int nom_){ S&s=st[lv]; T_[n_]=h; Nm[n_]=nom_; R_[n_]=Rr(nom_); S&t=st[lv+1]; int K=min(2*HM,2*H+4); memcpy(t.N,s.N,K*sizeof(int)); memcpy(t.M,s.M,K*sizeof(int)); for(int i=K;i<2*HM;i++){t.N[i]=INF;t.M[i]=0;} memcpy(t.E,s.E,sizeof(S)-2*sizeof(s.N)); n_++; }
// ПРОСМОТР (раздел «прыжок»). Высоты от h0 снизу вверх. Ниже G: если набор со строкой на y закрыт при номере q, строки там нет, иначе она возможна и q растёт на 1.
// От G: первая строка не ниже G имеет номер не больше q; незакрытые высоты идут в deti. Конец: луч, то есть высота, с которой закрыт любой набор со строкой номера не больше q.
// Возврат: true, если дошли до луча. q растёт хотя бы на столько, сколько строк может стоять ниже, поэтому расстояние до y всегда больше q-Nm[последняя]: SZ меньшие расстояния не учитывает.
struct Prosm{ vector<int> deti; int nomer; };
bool luchTabl(int q){ if(sk)return false; for(int m=n_;m<=q;m++){ bool z=false; for(auto&a:tabl)if(a[0]==m&&a[1]<=H+1&&a[2]<0)z=true; if(!z)return false; } return true; }
const int BL=24; int porcha=getenv("PORCHA")?atoi(getenv("PORCHA")):0; // нарочно неверные варианты для испытаний. PORCHA=1: номер не растёт; 2: луч при меньшем номере; 3: цены не пересчитаны после роста номера; 4: память верит большему номеру
struct Svid{ vector<vector<int>> t; long bylo=0,plokho=0; } sv; // свидетели: случайные полные наборы, SVID=сколько
void svideteli(){ int m=getenv("SVID")?atoi(getenv("SVID")):0; mt19937 g(7); for(int i=0;i<m;i++){ vector<int> t{0}; int v=g()%4,h=0; while(h<=H){ h+= v==0?1+g()%2: v==1?1+g()%6: v==2?1+g()%40: g()%6?1+g()%3:1+g()%60; t.push_back(h); } sv.t.push_back(t); } }
void svProv(int h0,int G,const Prosm&P,const vector<int>&zk,int yl){ for(auto&t:sv.t){ int j=0; bool o=true; for(int i=0;i<n_&&o;i++){ while(j<(int)t.size()&&t[j]<T_[i])j++; o=j<(int)t.size()&&t[j]==T_[i]&&j<=Nm[i]; } if(!o)continue; sv.bylo++; bool ok=false;
  for(j++;j<(int)t.size();j++){ int y=t[j]; if(y>=yl){ok=j<=P.nomer;break;} if(zk[y-h0]>=0){ if(j<=zk[y-h0]){ok=true;break;} break; } if(y>=G){ ok=j<=P.nomer&&binary_search(P.deti.begin(),P.deti.end(),y); break; } } if(j>=(int)t.size())ok=true; if(!ok)sv.plokho++; } }
// Место y открыто по дешёвой цене: проверяем полностью (перенос, период, цепочки). Память узла: закрыто при номере q, значит, и при меньшем; открыто при q, значит, и при большем.
short zakN[50][HM],otkN[50][HM]; void ubratPamyat(int lv,int h0){ for(int y=h0;y<=H+1;y++){zakN[lv][y]=-1;otkN[lv][y]=30000;} }
bool mesto(int lv,int y,int q){ if(q<=zakN[lv][y]||porcha==4&&zakN[lv][y]>=0)return true; if(q>=otkN[lv][y])return false; dobavit(lv,y,q); bool u=ubit(st[lv+1]); n_--; if(u)zakN[lv][y]=q; else otkN[lv][y]=q; return u; }
// ПРОВЕРКА ОСНОВАНИЙ (PROV=1, написал рецензент): часть закрытий пересчитывается заново, в double, без буфера m, без памяти mesto и без таблицы SZ.
const bool PROV=getenv("PROV")&&atoi(getenv("PROV")); long prC=0,prP=0,prL=0,prX=0; int sA=0,sB=0; double cenaZ(int a,int b,int d){ return d<1?1e18:max_Z(k,Rr(a),n0+a,n0+b,d,d); }
double svezh(S&s,int y,int q){ double w=1e18; for(int j=0;j<n_;j++){ double zj=cenaZ(Nm[j],q,y-T_[j]); if(y<=H){ int N=s.N[T_[j]+y]; if(N<INF/2)w=min(w,2.0*N+zj); } if(sk)w=min(w,L+max_Z(k,L,0,n0+Nm[j],sA+T_[j],sB<0?-1:sB+T_[j])+max_Z(k,L,0,n0+q,sA+y,sB<0?-1:sB+y)+zj); for(int i=0;i<j;i++)w=min(w,R_[i]+cenaZ(Nm[i],Nm[j],T_[j]-T_[i])+cenaZ(Nm[i],q,y-T_[i])+zj); } return w; }
void provMesto(int lv,int y,int q,bool deshevo){ if(deshevo){ if(++prC%3==0&&svezh(st[lv],y,q)>CK+0.02)prX++; } else if(q>zakN[lv][y])prX++; /* память ответила про больший номер, чем проверен */ else if(++prP%2==0){ auto z=[&](int g){ dobavit(lv,y,g); bool u=ubit(st[lv+1]); n_--; return u; }; if(!z(q)&&!z(zakN[lv][y]))prX++; } }
void provLuch(int lv,int y,int q){ static mt19937 g(5); for(int t=0;t<6;t++){ int h= t<3?y+g()%40: t<5?y+g()%(H+1000): max(y,(int)k-1000-sA-(int)(g()%(int)(k/4))); if(h-T_[n_-1]<q-Nm[n_-1])continue; prL++; double w=1e18; for(int b=0;b<n_;b++){ double zb=cenaZ(Nm[b],q,h-T_[b]); if(sk)w=min(w,L+max_Z(k,L,0,n0+Nm[b],sA+T_[b],sB<0?-1:sB+T_[b])+max_Z(k,L,0,n0+q,sA+h,sB<0?-1:sB+h)+zb); for(int a=0;a<b;a++)w=min(w,R_[a]+cenaZ(Nm[a],Nm[b],T_[b]-T_[a])+cenaZ(Nm[a],q,h-T_[a])+zb); } if(w>CK+0.02)prX++; } }
bool prosmotr(int lv,int G,size_t predel,Prosm&P){ S&s=st[lv]; const float ck=(float)CK*0.999999f; int h0=T_[n_-1]+1,q=Nm[n_-1]+1; P.deti.clear(); static float m[HM+BL]; int gotovo=h0; vector<int> zk; bool sl=!sv.t.empty();
 for(int y=h0;;y++){ if(q>=PV-1)return false; if(y>H){ if(hvost(H+1,q)||luchTabl(q)){P.nomer=q;if(sl)svProv(h0,G,P,zk,H+1);return true;} return false; }
  if(((y-h0)&7)==0||y==G)if(hvost(y,q)||porcha==2&&hvost(y,max(q-3,Nm[n_-1]+1))){P.nomer=q;if(PROV)provLuch(lv,y,q);if(sl)svProv(h0,G,P,zk,y);return true;}
  if(y>=gotovo){ gotovo=min(y+BL,H+1); ceny(s,q,y,gotovo,m); }
  const bool deshevo=m[y]<=ck,tab=!deshevo&&vTabl(y,n_,q); if(deshevo||tab||mesto(lv,y,q)){ if(PROV&&!tab)provMesto(lv,y,q,deshevo); if(sl)zk.push_back(q); continue; } if(sl)zk.push_back(-1);
  if(y<G){ if(porcha!=1){q++; if(porcha!=3)gotovo=y+1;} } else { P.deti.push_back(y); if(stop)return false; if(P.deti.size()>predel)return false; } } }
// Закрыть набор T_[0..n_). proba: пробный разбор с запасом вершин bud, при неудаче ничего не записывает и возвращает false.
const int NV=getenv("NV")?atoi(getenv("NV")):2; const double KAP=getenv("KAP")?atof(getenv("KAP")):3; int glubDel=0; unsigned long long upor=0;
bool ver_(int lv,long&bud,bool proba){
 if(stop)return false; if(proba&&--bud<0)return false; if((++ver&15)==0&&sek()>Tlim){stop=true;return false;} maxn=max(maxn,n_); maxh=max(maxh,T_[n_-1]);
 auto plokho=[&]{ if(!proba&&plohie.size()<3000)plohie.push_back(vector<int>(T_,T_+n_)); return false; };
 if(Nm[n_-1]+1>=PMAX)return plokho(); S&s=st[lv]; relax(s,H+T_[n_-1]+2,1); const int h0=T_[n_-1]+1; Prosm P,O;
 ubratPamyat(lv,h0);
 bool vse=prosmotr(lv,h0,SIZE_MAX,O); if(stop)return false; if(!vse){ hvo++; return plokho(); } // луча нет даже при точном номере
 if(O.deti.empty())return true;
 if(n_<=glubDel||!PRYZH){ for(int h:O.deti){ if(stop)return false; if(n_==PD&&(int)(nom++%MCH)!=CH)continue; bool chuzhaya=false; for(auto&a:dele)if(a.gl==n_&&(int)(a.nom++%a.vsego)!=a.chast)chuzhaya=true; if(chuzhaya)continue;
   dobavit(lv,h,O.nomer); if(!ubit(st[lv+1])&&!ver_(lv+1,bud,proba))vse=false; n_--; if(proba&&!vse)return false; } return vse; }
 if(prosmotr(lv,INT_MAX,0,P)){upor++;return true;} // до упора: ни одной ветви
 vector<Prosm> va; for(int j=0;j<8&&j<(int)O.deti.size();j++){ if(stop)return false; if(!prosmotr(lv,O.deti[j]+1,O.deti.size(),P))continue; if(P.deti.empty()){pryg++;return true;} va.push_back(P); }
 stable_sort(va.begin(),va.end(),[](const Prosm&a,const Prosm&b){return a.deti.size()<b.deti.size();}); if((int)va.size()>NV)va.resize(NV);
 auto razobrat=[&](const vector<int>&d,int nn,long&b,bool pr){ bool ok=true; for(int h:d){ if(stop)return false; dobavit(lv,h,nn); bool u=ubit(st[lv+1])||ver_(lv+1,b,pr); n_--; if(!u){ ok=false; if(pr)return false; } } return ok; };
 for(auto&x:va){ long b=(long)(KAP*x.deti.size())+4; if(proba)b=min(b,bud/2); long b0=b; bool ok=razobrat(x.deti,x.nomer,b,true); if(proba)bud-=b0-max(b,0L); if(ok){pryg++;return true;} if(stop||(proba&&bud<=0))return false; }
 return razobrat(O.deti,O.nomer,bud,proba); }
int main(int c,char**v){ string rez=v[1]; sk=rez=="скоп"; k=atof(v[2]); L=atoi(v[3]); SG=atoi(v[4]); nachat(k,SG); cel=atof(v[5]); H=atoi(v[6]); Tlim=atof(v[7]); CK=cel*k-0.05; sek(); int A=0,B=0; if(sk){ n0=atoi(v[8]); A=atoi(v[9]); B=atoi(v[10]); sA=A; sB=B;  if(c>12){ PD=3; CH=atoi(v[11]); MCH=atoi(v[12]); } } else { CH=atoi(v[8]); MCH=atoi(v[9]); PD=2; for(int i=10;i+2<c;i+=3)tabl.push_back({atoi(v[i]),atoi(v[i+1]),atoi(v[i+2])}); }
 if(H+2>=HM||H+ZKL+ZAPAS>=k){ puts("H велико"); return 1; }
 for(int p=0;p<PMAX;p++)for(int q=p+1;q<PV;q++){ for(int d=0;d<=H+1;d++)ZT[p][q][d]= d<q-p?1e9f:(float)max_Z(k,Rr(p),n0+p,n0+q,d,d); float m=(float)max_Z(k,Rr(p),n0+p,n0+q,H+2,-1); for(int d=H+1;d>=0;d--){ if(d>=q-p)m=max(m,ZT[p][q][d]); SZ[p][q][d]=m; } }
 if(sk)for(int q=0;q<PV;q++){ for(int d=0;d<=H+1;d++)Z0[q][d]=(float)max_Z(k,L,0,n0+q,A+d,B<0?-1:B+d); float m=(float)max_Z(k,L,0,n0+q,A+H+2,-1); for(int d=H+1;d>=0;d--){ m=max(m,(float)max_Z(k,L,0,n0+q,A+d,A+d)); Z0S[q][d]=m; } }
 T_[0]=0; Nm[0]=0; R_[0]=Rr(0); n_=1; memset(&st[0],0,sizeof(S)); for(auto&x:st[0].N)x=INF; for(auto&x:st[0].E)x=INF; st[0].N[0]=R_[0]; st[0].ns=0; st[0].Lp=1<<20; svideteli(); glubDel=PD; if(sk&&c<=12)glubDel=0; for(auto&a:dele)glubDel=max(glubDel,a.gl); long bud0=0; bool vseOk=ver_(0,bud0,false); if(!vseOk&&!stop&&plohie.empty())plohie.push_back({-1}); /* незакрытое без записи: не должно случаться */
 printf("%s %s",stop?"ОБРЫВ":plohie.empty()?"ok":"ОСТАТОК",rez.c_str()); for(int i=2;i<c;i++)printf(" %s",v[i]); printf(" | вершин %llu, выводов %llu, без хвоста %llu, строк до %d, высота до %d, до упора %llu, прыжков %llu, t=%.0f |",ver,vyv,hvo,maxn,maxh,upor,pryg,sek()); int i=0; for(auto&p:plohie)if(i++<6){printf(" {");for(int x:p)printf("%d ",x);printf("}");} if(PROV)printf(" основания: цен %ld, памяти %ld, лучей %ld, НЕЗАКОННЫХ %ld",prC/3,prP/2,prL,prX); if(!sv.t.empty())printf(" свидетелей %ld, потеряно %ld",sv.bylo,sv.plokho); puts(""); }

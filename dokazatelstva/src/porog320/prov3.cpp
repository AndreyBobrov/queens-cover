// Независимая проверка разбора случаев porog320.md (порог 320 001): prov.cpp для porog400.md, изменённая только по тексту porog320.md.
// g++ -O3 -march=native -std=c++17 -o prov3 prov3.cpp
// ./prov3 k файл...            проверка; при пяти файлах ещё и сумма двух осей
// TOP=6 печатает худшие случаи, T3P=1 все пары (r,p) теоремы T3 с выбранным D, DUMP=1 все случаи
// ./prov3 -adv секунд зерно k файл   случайные последовательности строк проходят по дереву
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <tuple>
#include <fstream>
#include <sstream>
#include <algorithm>
#include <random>
#include <chrono>
using namespace std;
typedef long long ll; typedef double D;
const ll INF = 4e18;

// ---------- постоянные ----------
ll K; ll LIM; // floor(0.0107n)
vector<D> PSI0;       // Psi(delta,0)
D al(D d){return 2+2/d;} D al2(D d){return 2+4/d;} D kap(D d){return 4+10/d;}
D psi0_raw(ll d){
  D a=al(d),a2=al2(d),c=a2+2*a-2,best=0,dd=d,z=4.5+a/2;
  #pragma GCC ivdep
  for(ll q=1;q<=d;q++){
    D r=dd-(D)q,P=1+r*a2,cq=c*(D)q;
    D m=min(cq,P);
    D b=1.5*P+z*(D)q;
    D w0=b+2.5*r*a, w1=b+m+2.5*r*a, w2=b+P+2.5*r*(a-max(0.0,P-cq)/dd);
    D w=max(w0,max(w1,w2)); best=max(best,w);
  }
  return best;
}
inline D Psi(ll d,int p){return PSI0[d]+1.5*p;}
D CJ[5][260];
D MR[260];
void init_M(){
  for(int m=0;m<260;m++) CJ[1][m]=m;
  for(int j=2;j<=4;j++) for(int m=0;m<260;m++){ D b=CJ[j-1][m]; for(int t=1;t<m;t++) b=min(b,CJ[j-1][t]+D(m-t)/t); CJ[j][m]=b; }
  for(int R=0;R<260;R++){ D best=0;
    for(int a=0;a<=R;a++){ int b=R-a; D mn=1e300;
      for(int j=(a?1:0);j<=(a?4:0);j++) for(int jj=(b?1:0);jj<=(b?4:0);jj++){
        D ca=a?CJ[j][a]:0, cb=b?CJ[jj][b]:0; mn=min(mn,max((ca+cb)/2,1.5*(j+jj))); }
      best=max(best,mn); }
    MR[R]=best; }
  for(int R=1;R<260;R++) if(MR[R]<MR[R-1]-1e-12){printf("M(R) убывает при R=%d\n",R);exit(1);}
}
D FR(int R,ll d,int p){if(R<0||R>=260){printf("R вне таблицы\n");exit(3);} return MR[R]*(2.0*d+p+2)+3*kap(d)*R+3*R;}
int LL;                         // потерь на f_0
int Rof(int p){return p==0?LL:8+2*p-LL;}
// оценка одной пары на точном расстоянии
map<int,vector<D>> I0;          // p -> min(I, I_H) на 1..LIM
const vector<D>& Iarr(int p){
  auto it=I0.find(p); if(it!=I0.end()) return it->second;
  vector<D> v(LIM+1); int R=Rof(p);
  for(ll d=1;d<=LIM;d++){ D N0=2.0*K/d,ps=Psi(d,p); v[d]=min(R*(N0+1)+2*ps+d, R*(D)K/d+2*ps+d+FR(R,d,p)); }
  return I0[p]=v;
}
D Zfar(int q,ll d){return (2.0*(4+q)-LL)*(2.0*K/d+1);}
D Zpt(int p,int q,ll d){
  D z=Zfar(q,d); if(d>LIM) return z;
  D N0=2.0*K/d,h=min(N0/2+al(d)+2,N0+1);
  D l3= p==0 ? (8+2*q-2*LL)*h+LL*(N0+1) : 2.0*(q-p)*h+(8+2*p-LL)*(N0+1);
  return min(z,min(l3,Iarr(p)[d]));
}
struct Err{int line;string s;};
vector<Err> errs; int curline=0; int maxq=0;
void bad(const string&s){errs.push_back({curline,s});}
#define REQ(c,s) do{ if(!(c)) bad(s);}while(0)
map<tuple<int,int,ll,ll>,D> Zm;
D Zmax(int p,int q,ll lo,ll hi){ // наибольшее по всем целым расстояниям
  if(!(p>=0&&p<q)){bad("пара строк не упорядочена");return 1e18;}
  lo=max(lo,1LL); if(hi<lo){bad("пустой отрезок расстояний");return 1e18;}
  maxq=max(maxq,q);
  auto key=make_tuple(p,q,lo,hi); auto it=Zm.find(key); if(it!=Zm.end()) return it->second;
  D b=0; for(ll d=lo;d<=min(hi,LIM);d++) b=max(b,Zpt(p,q,d));
  if(hi>LIM) b=max(b,Zfar(q,max(lo,LIM+1)));
  return Zm[key]=b;
}
map<int,vector<D>> DPS; // наибольшее d*Psi(d,p) по d<=x
D dpsi(ll x,int p){ auto&v=DPS[p]; if(v.empty()){v.assign(LIM+1,0);for(ll d=1;d<=LIM;d++)v[d]=max(v[d-1],d*Psi(d,p));} return v[x]; }

// ---------- лемма 21 ----------
struct Filt{ll dap=0,hap=0,dadd=0,hadd=0; bool operator<(const Filt&o)const{return tie(dap,hap,dadd,hadd)<tie(o.dap,o.hap,o.dadd,o.hadd);} bool any()const{return dap>0||dadd>0;}};
ll n3ap(ll M,const Filt&f){ // 1 + наибольшее независимое множество на цепочках u,2u,4u,...
  if(M<0) return 0; if(f.dap<=0) return M+1;
  ll tot=1;
  for(ll u=1;u<=M;u+=2){ ll in=1,out=0; // u взят / нет
    for(ll x=u;2*x<=M;x*=2){ bool forb=(x>=f.dap&&x<=f.hap); ll ni=1+(forb?out:max(in,out)),no=max(in,out); in=ni;out=no; }
    tot+=max(in,out); }
  return tot;
}
map<pair<Filt,ll>,ll> Cm;
ll cnt(ll M,const Filt&f){ // не больше стольких строк с отступом 0..M (вместе с нулевой)
  if(M<0) return 0; auto key=make_pair(f,M); auto it=Cm.find(key); if(it!=Cm.end()) return it->second;
  ll b=n3ap(M,f);
  if(f.dadd>0&&M>=f.dadd){ ll M2=min(M,f.hadd); b=min(b,n3ap(f.dadd-1,f)+(M2+1)/2+(M-M2)); }
  return Cm[key]=b;
}
ll minr(ll j,const Filt&f){ ll m=j; while(cnt(m,f)<j+1) m++; return m; } // r_j не меньше
// --- отступы от f_0 внутри отрезка, где действует теорема T3 (раздел 2 porog320.md): трёх подряд на [0,M3] нет
ll M3=-1; map<tuple<Filt,ll,ll>,ll> Cm3;
ll cnt0(ll y,const Filt&f){ // не больше стольких отступов от f_0 в [0,y]
  if(M3<2||y<0) return cnt(y,f); auto key=make_tuple(f,M3,y); auto it=Cm3.find(key); if(it!=Cm3.end()) return it->second;
  ll b=cnt(y,f); auto miss=[&](ll top){ ll M=min(M3,top); return (M+1)/3; }; // пропущено в [0,min(M3,top)]
  if(y<=M3) b=min(b,(2*y+4)/3);
  else { ll top=f.dap>0?f.dap-1:M3; b=min(b,n3ap(y,f)-miss(top));                      // цепочки (d,2d), d>=D_ap
    if(f.dadd>0&&y>=f.dadd){ ll M2=min(y,f.hadd); b=min(b,n3ap(f.dadd-1,f)-miss(min(top,f.dadd-1))+(M2+1)/2+(y-M2)); } } // вторая оценка леммы 21: пропуски считаем только в [0,D_add-1]
  return Cm3[key]=b;
}
ll minr0(ll j,const Filt&f){ ll m=j; while(cnt0(m,f)<j+1) m++; return m; }
map<tuple<int,Filt>,D> Fc;
D filtcost(int p,const Filt&f){ // лемма 20' от строки f_p по всем запрещаемым тройкам
  if(!f.any()) return 0; auto key=make_tuple(p,f); auto it=Fc.find(key); if(it!=Fc.end()) return it->second;
  int R=Rof(p); D b=0; auto h=[&](ll d){return 2*Psi(d,p)+FR(R,d,p);}; D k=K;
  auto gen=[&](ll a,ll c){ll s=a+c; return R*(k/a+k/c+k/s)+h(a)+h(c)+h(s)+2*s+9*R;};
  if(f.dap>0){ if(!(f.dap<=f.hap&&2*f.hap<=LIM)) bad("лемма 20': 2H_ap > 0,0107n"); else { maxq=max<ll>(maxq,p+2*f.hap);
    for(ll d=f.dap;d<=f.hap;d++) b=max(b,min(1.5*R*k/d+h(d)+h(2*d)+2*d+5*R,gen(d,d))); } }
  if(f.dadd>0){ if(!(f.hadd<=LIM)) bad("лемма 20': H_add > 0,0107n"); else { maxq=max<ll>(maxq,p+f.hadd);
    for(ll a=f.dadd;2*a<=f.hadd;a++) for(ll c=a;a+c<=f.hadd;c++) b=max(b,gen(a,c)); } }
  return Fc[key]=b;
}

// ---------- дерево ----------
struct DB{int line;ll ex,lo,hi,D3,a4;};
struct Shell{int line;ll lo,hi;string kind;ll j=0,D3=0,tail_ex=0;Filt f;vector<pair<ll,ll>> casc;vector<DB> db;};
struct BC{int line;ll b;string kind;ll j=0,t=0,tlo=0,thi=0,buse=0,D3=0,a4=0,Mb=0;string le,gt;ll let=0,letlo=0,lethi=0,leD3=0,lea4=0,gtD3=0,gta4=0;vector<Shell> sh;};
struct T3c{D v;ll Dd;};
struct Iv{int line;ll lo,hi,M=-1;map<pair<ll,int>,T3c> t3;bool closed=false;vector<BC> bs;};
struct Stage{int line;ll t,H,D1;vector<Iv> iv;};
struct Tree{ll k0;int L;Filt f0;vector<pair<ll,ll>> casc;vector<Stage> st;ll Dt;int tline;vector<BC> tail;};
struct Tok{string s;int line;};
struct Parser{vector<Tok> t;size_t i=0;
  void load(const string&fn){ifstream f(fn);if(!f){printf("нет файла %s\n",fn.c_str());exit(2);}string l;int n=0;while(getline(f,l)){n++;istringstream is(l);string w;while(is>>w)t.push_back({w,n});}}
  string s(){if(i>=t.size()){printf("файл кончился\n");exit(2);}return t[i++].s;}
  int line(){return i<t.size()?t[i].line:-1;}
  ll n(){string w=s();char*e;ll v=strtoll(w.c_str(),&e,10);if(*e){printf("строка %d: не целое %s\n",t[i-1].line,w.c_str());exit(2);}return v;}
  ll a(){return llround(strtod(s().c_str(),0)*10000);}
  void ex(const char*c){int ln=line();string w=s();if(w!=c){printf("строка %d: ждал %s, вижу %s\n",ln,c,w.c_str());exit(2);}}
  vector<Shell> shells(){ex("SHELLS");int ns=n();vector<Shell> v;for(int q=0;q<ns;q++){Shell h;h.line=line();ex("SH");h.lo=n();h.hi=n();h.kind=s();
    if(h.kind=="TRIPLE_0jb")h.j=n();
    else if(h.kind=="PLAIN"){h.f=n4();h.D3=n();}
    else if(h.kind=="BASEB_GAP"){h.f=n4();h.tail_ex=n();int m=n();for(int z=0;z<m;z++){ll x=n(),y=n();h.casc.push_back({x,y});}int nd=n();for(int z=0;z<nd;z++){DB d;d.line=line();ex("DB");d.ex=n();d.lo=n();d.hi=n();d.D3=n();d.a4=a();h.db.push_back(d);}}
    else{printf("оболочка %s?\n",h.kind.c_str());exit(2);}
    v.push_back(h);}return v;}
  Filt n4(){Filt f;f.dap=n();f.hap=n();f.dadd=n();f.hadd=n();return f;}
  BC bc(){BC b;b.line=line();ex("B");b.b=n();b.kind=s();
    if(b.kind=="TRIPLE_0jt"){b.j=n();b.t=n();b.tlo=n();b.thi=n();}
    else if(b.kind=="BASE0_GAP"){b.buse=n();b.D3=n();b.a4=a();}
    else if(b.kind=="SHELLS")b.sh=shells();
    else if(b.kind=="SPLIT_MB"){b.Mb=n();b.le=s();b.let=n();b.letlo=n();b.lethi=n();b.leD3=n();b.lea4=a();b.gt=s();b.gtD3=n();b.gta4=a();if(b.gt=="SHELLS")b.sh=shells();}
    else{printf("случай %s?\n",b.kind.c_str());exit(2);}
    return b;}
  Tree tree(){Tree T;ex("CERT_V1");T.k0=n();for(int q=0;q<6;q++)s();ex("L");T.L=n();T.f0=n4();int m=n();for(int q=0;q<m;q++){ll x=n(),y=n();T.casc.push_back({x,y});}
    for(int q=0;q<m;q++){Stage S;S.line=line();ex("STAGE");S.t=n();S.H=n();S.D1=n();int c=n();for(int z=0;z<c;z++){Iv v;v.line=line();ex("D0");v.lo=n();v.hi=n();n();s();int nb=n();v.M=n();for(int y=0;y<nb;y++)v.bs.push_back(bc());S.iv.push_back(v);}T.st.push_back(S);}
    T.tline=line();ex("TAIL");T.Dt=n();int nb=n();for(int y=0;y<nb;y++)T.tail.push_back(bc());ex("END");if(i!=t.size()){printf("лишнее в конце\n");exit(2);}return T;}
};

// ---------- лемма G* ----------
const ll DG0[5]={8,8,8,7,9};
ll dG(int p){ if(p==0) return DG0[LL]; ll x=16+2*p-3*LL,y=17+4*p-2*LL; return p>=2*LL+3?x:max(x,y); }
int GR0=0;
struct Gap{bool ok;ll h,ds,small,huge;}; // Gamma<=small или Gamma>=huge
// p, t, верх для delta0, верх для h, верх для отступов r_1..r_{p-1} (Dprev-1)
ll nG=0,nC=0,maxsmall=0,minhuge=INF,maxds=0;D slackG=1e18,slackC=1e18; // сводка по лемме G*
Gap Gstar(int p,ll t,ll d0,ll h,ll Rtop,bool quiet=false){
  Gap g{true,h,0,0,0}; auto rq=[&](bool c,const char*s){ if(!c){g.ok=false; if(!quiet) bad(string("лемма G*: ")+s);} };
  ll d=dG(p); rq(t>d,"t<=d"); rq(d0<=LIM,"delta0>0,0107n"); if(!g.ok) return g;
  rq(h>=2*d0,"h<2delta0");
  if(p==0||p<2*LL+3) g.ds=d0;
  else { // нужна лемма C: t* от 2L+2 до p-1, r_{t*} <= Rtop-(p-1-t*)
    ll best=-1; D bs=0;
    for(ll ts=2*LL+2;ts<=p-1;ts++){ ll ds=(GR0&4)?Rtop:Rtop-(p-1-ts); if(ds<ts||ds>LIM) continue; D qs=dpsi(ds,0)/(D)(ts-1-2*LL);
      if(h+ds+qs+2<=(D)K&&(best<0||ds<best)) {best=ds;bs=(D)K-(h+ds+qs+2);} }
    rq(best>=0,"условие леммы C не выполнено ни для какого t*"); if(best<0) return g; g.ds=best; if(!quiet){nC++;slackC=min(slackC,bs);maxds=max(maxds,best);} }
  D q=dpsi(d0,p)/(D)(t-d);
  rq(h+g.ds+q+2<=(D)K,"h+delta*+q+2>k"); g.small=2*h+g.ds; g.huge=(ll)ceil((D)K-1-h-g.ds-q-1e-9);
  rq(g.huge>g.small,"огромный промежуток не больше 2h+delta*");
  if(!quiet&&g.ok){nG++;slackG=min(slackG,(D)K-(h+g.ds+q+2));maxsmall=max(maxsmall,g.small);minhuge=min(minhuge,g.huge);}
  return g;
}

// ---------- проверка ----------
struct Leaf{D v;int line;string s;}; vector<Leaf> leaves;
void leaf(D v,int line,const string&s){leaves.push_back({v,line,s});}
string S(ll x){return x>=INF/2?string("inf"):to_string(x);}
ll addi(ll a,ll b){return a>=INF/2?INF:a+b;}
bool STROGO=false; // STROGO: оболочки обязаны покрыть всё от Mb+1, даже если r_b >= H_i+1 уже известно
const Tree*TT; int GR=0; // GR: округления погрубее, чтобы объяснить расхождение в 4-м знаке (1: c вместо c-1 в (i) от базы 0; 2: H вместо H+1 в хвосте базы b; 4: r_t* <= D-1; 8: c в (ii) на 1 больше; 16: h = r_b+alpha*D3 без вычитания единицы)
ll Tsplit(ll a4,ll D3){return (a4*D3+9999)/10000;}

// ---------- теорема T3 ----------
map<int,vector<vector<D>>> SP; // p -> разреженная таблица для наибольшего по delta из R_s+delta(X+2)/2+I(R_s,delta,s), s=p,p+1
D b1max(int p,ll a,ll b){ // 1<=a<=b<=LIM
  auto&t=SP[p]; if(t.empty()){ D X=Rof(p)+2.0*Rof(p+1)+Rof(p+2); const auto&I=Iarr(p);const auto&J=Iarr(p+1); vector<D> v(LIM+1,0);
    for(ll d=1;d<=LIM;d++) v[d]=d*(X+2)/2+max(Rof(p)+I[d],Rof(p+1)+J[d]); t.push_back(v);
    for(ll w=1;2*w<=LIM;w*=2){ const auto&u=t.back(); vector<D> z(LIM+1,0); for(ll d=1;d+2*w-1<=LIM;d++) z[d]=max(u[d],u[d+w]); t.push_back(z);} }
  int l=63-__builtin_clzll(b-a+1); return max(t[l][a],t[l][b-(1LL<<l)+1]); }
struct T3w{bool ok;D gamma;}; 
T3w t3cond(ll t,ll d0,ll r,ll Dd){ // условия теоремы T3 для delta0=d0
  T3w w{false,0}; ll d=dG(0); if(t<=d||d0>LIM||d0<1) return w; D q=dpsi(d0,0)/(D)(t-d); ll h=r+Dd-1;
  if(Dd<2||h<2*d0) return w; w.gamma=(D)K-1-h-d0-q; w.ok= h+d0+q+2<=(D)K && w.gamma>2*h+d0 && r+2*Dd-2+d0<=LIM; return w; }
D t3b2(ll t,D z0t,int p,ll Dd,D gamma,ll d0){ D c=2.0*(4+p+Dd)-LL; return LL+z0t+c*(2.0*K/gamma+1)+c*(2.0*K/(gamma-d0)+1); }
ll nT3=0,maxD=0; map<tuple<ll,ll,ll,ll,int>,T3c> T3m;
T3c t3best(ll t,ll lo,ll hi,ll r,int p){ // наименьшее по D; r_t из [lo,hi]: условия и B1 при delta0=hi, Z_{0t} по всему отрезку
  auto key=make_tuple(t,lo,hi,r,p); auto it=T3m.find(key); if(it!=T3m.end()) return it->second; T3c b{1e18,-1}; D z=Zmax(0,t,lo,hi);
  for(ll Dd=max(2LL,2*hi-r+1);r+2*Dd-2+hi<=LIM;Dd++){ T3w w=t3cond(t,hi,r,Dd); if(!w.ok) continue; // условия с ростом D только труднее, но проверяем каждое
    D v=max(b1max(p,Dd-1,r+2*Dd-2+hi),t3b2(t,z,p,Dd,w.gamma,hi)); if(v<b.v) b={v,Dd}; }
  return T3m[key]=b; }
void t3iv(Iv&v,ll t){ curline=v.line; if(v.M<2){ REQ(v.M==-1,"M=0 или 1 не имеет смысла"); return; }
  D m=0; ll br=0,bD=0;int bp=0; v.t3.clear();
  for(ll r=0;r<=v.M-2;r++) for(int p=0;3*p<=2*r+1;p++){ T3c c=t3best(t,v.lo,v.hi,r,p); if(c.Dd<0) bad("T3: нет годного D при r="+S(r)+", p="+S(p)); else {maxq=max<ll>(maxq,p+c.Dd);maxD=max(maxD,c.Dd);} nT3++; v.t3[{r,p}]=c; if(getenv("T3P")) printf("T3P %d %lld %lld %lld %lld %lld %d %lld %.6f\n",LL,t,v.lo,v.hi,v.M,r,p,c.Dd,c.v); if(c.v>m){m=c.v;br=r;bp=p;bD=c.Dd;} }
  leaf(m,v.line,"T3 t="+S(t)+" r_t "+S(v.lo)+".."+S(v.hi)+" M="+S(v.M)+", хуже всего r="+S(br)+" p="+S(bp)+" D="+S(bD)); }
// b_use: строка с отступом в [rlo,rhi]
void base0gap(int line,ll t0,ll dlo,ll dhi,ll bu,ll rlo,ll rhi,ll D3,ll a4){
  curline=line; const Filt&f0=TT->f0; REQ(D3>=1&&a4>0&&a4<=10000,"плохие D3, alpha"); REQ(rlo<=rhi,"пустой отрезок r_b");
  ll T=Tsplit(a4,D3); Gap g=Gstar(0,t0,dhi,max(rhi+T-1+((GR&16)?1:0),2*dhi),0); if(!g.ok) {leaf(1e18,line,"G*");return;}
  D z=LL+Zmax(0,bu,rlo,rhi),v=0;
  if(T<=D3-1){ int c=min(bu+D3-1,cnt0(rhi+D3-1,f0)-1)+(GR&1); if(c>bu) v=max(v,z+Zmax(0,c,rlo+T,rhi+D3-1)+Zmax(bu,c,T,D3-1)); else REQ(false,"(i): номер c не больше b"); }
  int c=min(bu+T,cnt0(rhi+T-1,f0))+((GR&8)?1:0); if(c<=bu){bad("(ii): номер c не больше b");return;}
  if(g.small>=rlo+D3) v=max(v,z+Zmax(0,c,rlo+D3,g.small)+Zmax(bu,c,D3,g.small-rlo));
  REQ(g.huge>rhi,"огромный промежуток не выше f_b");
  v=max(v,z+Zmax(0,c,g.huge,INF)+Zmax(bu,c,g.huge-rhi,INF));
  leaf(v,line,"BASE0_GAP b="+S(bu)+" r_b "+S(rlo)+".."+S(rhi)+" D3="+S(D3));
}
void shells(const vector<Shell>&sh,int bline,ll b,ll needlo,ll needhi,ll Dprev){
  const Filt&f0=TT->f0; ll cov=needlo-1;
  for(auto&s:sh){ curline=s.line; ll lo=s.lo,hi=s.hi<0?INF:s.hi;
    REQ(lo<=cov+1,"дыра в оболочках: покрыто до "+S(cov)+", дальше с "+S(lo)); REQ(lo<=hi,"пустая оболочка"); REQ(lo>=1,"r_b<1");
    if(lo<=cov+1) cov=max(cov,hi);
    if(lo>hi||lo<1) continue;
    D z=LL+Zmax(0,b,lo,hi);
    if(s.kind=="TRIPLE_0jb"){ REQ(s.j>=1&&s.j<b,"нужно 1<=j<b"); if(!(s.j>=1&&s.j<b)) continue; REQ(lo>Dprev-1,"r_b не больше r_j");
      ll jl=min(minr0(s.j,f0),Dprev-1),jh=Dprev-1; 
      leaf(z+Zmax(0,s.j,jl,jh)+Zmax(s.j,b,lo-jh,addi(hi,-jl)),s.line,"0jb j="+S(s.j)+" b="+S(b)); continue; }
    D fc=filtcost(b,s.f);
    if(s.kind=="PLAIN"){ REQ(s.D3>=1,"D3<1"); int c=b+cnt(s.D3-1,s.f); if(hi<INF) c=min<ll>(c,cnt0(hi+s.D3-1,f0)); if(c<=b){bad("номер c");continue;}
      leaf(max(fc,z+Zmax(0,c,lo+s.D3,INF)+Zmax(b,c,s.D3,INF)),s.line,"PLAIN b="+S(b)); continue; }
    // каскад от базы b
    ll d=dG(b); map<ll,ll> H,cv,rl; ll pe=0,pH=0; REQ(!s.casc.empty(),"нет ступеней от базы b");
    for(auto&[ex,Hx]:s.casc){ REQ(ex>=1&&ex>pe&&Hx>pH&&Hx<=LIM,"ступени от базы b не растут или вне 0,0107n"); H[ex]=Hx; rl[ex]=max(d+ex,pH+1); cv[ex]=rl[ex]-1; pe=ex;pH=Hx; }
    if(!H.count(s.tail_ex)){bad("хвост: такой ступени нет");continue;}
    { int c=b+d+s.tail_ex; ll h1=H[s.tail_ex]+((GR&2)?0:1); leaf(max(fc,z+Zmax(0,c,lo+h1,INF)+Zmax(b,c,h1,INF)),s.line,"хвост базы b="+S(b)); }
    for(auto&x:s.db){ curline=x.line; if(!H.count(x.ex)){bad("DB: нет ступени");continue;} ll&c0=cv[x.ex];
      REQ(x.lo<=c0+1,"дыра в отрезках delta_b: покрыто до "+S(c0)+", дальше с "+S(x.lo)); REQ(x.lo<=x.hi&&x.lo>=1,"пустой отрезок delta_b");
      REQ(x.hi<=LIM,"delta_b вне 0,0107n"); if(x.lo>x.hi||x.lo<1||x.hi>LIM) continue;
      if(x.lo<=c0+1) c0=max(c0,x.hi);
      ll t=d+x.ex; string nm="DB b="+S(b)+" r_b "+S(lo)+".."+S(hi)+" t="+S(t)+" delta_b "+S(x.lo)+".."+S(x.hi)+" D3="+S(x.D3);
      if(x.D3==0){ int c=b+t; leaf(z+Zmax(0,c,lo+x.lo,addi(hi,x.hi))+Zmax(b,c,x.lo,x.hi),x.line,nm); continue; }
      REQ(x.D3>=1&&x.a4>0&&x.a4<=10000,"плохие D3, alpha"); ll T=Tsplit(x.a4,x.D3);
      Gap g=Gstar(b,t,x.hi,max(T-1+((GR&16)?1:0),2*x.hi),Dprev-1); if(!g.ok){leaf(1e18,x.line,nm);continue;}
      D v=0;
      if(T<=x.D3-1){ ll c=b+cnt(x.D3-1,s.f)-1; if(hi<INF) c=min(c,cnt0(hi+x.D3-1,f0)-1); if(c<=b){bad("(i): номер c");continue;}
        v=max(v,z+Zmax(0,c,lo+T,addi(hi,x.D3-1))+Zmax(b,c,T,x.D3-1)); }
      ll c=b+cnt(T-1,s.f); if(hi<INF) c=min(c,cnt0(hi+T-1,f0)); if(c<=b){bad("(ii): номер c");continue;}
      if(g.small>=x.D3) v=max(v,z+Zmax(0,c,lo+x.D3,addi(hi,g.small))+Zmax(b,c,x.D3,g.small));
      v=max(v,z+Zmax(0,c,lo+g.huge,INF)+Zmax(b,c,g.huge,INF));
      leaf(v,x.line,nm); }
    curline=s.line; for(auto&[ex,Hx]:H) if(rl[ex]<=Hx) REQ(cv[ex]>=Hx,"delta_b на ступени "+S(ex)+" покрыто до "+S(cv[ex])+" из "+S(Hx));
  }
  curline=bline; REQ(cov>=needhi,"оболочки кончились на "+S(cov)+", нужно до "+S(needhi));
}
// ступень s (или хвост, s=-1), отрезок d0
void bcase(const BC&B,int s,ll dlo,ll dhi,ll Dprev){
  const Tree&T=*TT; const Filt&f0=T.f0; curline=B.line; ll b=B.b; bool tail=s<0; ll t0=tail?-1:T.casc[s].first;
  // настоящий отрезок для r_b (без уточнений вида r_b <= r_t0-(t0-b))
  ll blo=Dprev,bhi=INF; if(!tail&&b<=t0) bhi=dhi; if(!tail&&b==t0) blo=max(blo,dlo);
  for(int i=0;i<(tail?(int)T.casc.size():s);i++) if(b>=T.casc[i].first&&!(STROGO&&B.kind=="SPLIT_MB")) blo=max(blo,T.casc[i].second+1);
  // известный отрезок для r_t
  auto known=[&](ll t,ll&lo,ll&hi){ if(!tail&&t==t0){lo=dlo;hi=dhi;return true;} for(int i=0;i<(tail?(int)T.casc.size():s);i++) if(t==T.casc[i].first){lo=T.casc[i].second+1;hi=tail?INF:dhi;return true;} return false; };
  auto chk=[&](ll t,ll lo,ll hi){ ll a,c; if(!known(t,a,c)){bad("строка t="+S(t)+" не из ступеней");return;} REQ(lo<=a&&hi>=c,"r_t: в дереве "+S(lo)+".."+S(hi)+", нужно "+S(a)+".."+S(c)); };
  if(B.kind=="TRIPLE_0jt"){ ll hi=B.thi<0?INF:B.thi; REQ(B.j>=1&&B.j<b&&B.j<B.t,"нужно 1<=j<b, j<t"); if(!(B.j>=1&&B.j<b&&B.j<B.t))return; chk(B.t,B.tlo,hi); REQ(B.tlo>Dprev-1,"r_t не больше r_j");
    ll jl=min(minr0(B.j,f0),Dprev-1),jh=Dprev-1;
    leaf(LL+Zmax(0,B.j,jl,jh)+Zmax(0,B.t,B.tlo,hi)+Zmax(B.j,B.t,B.tlo-jh,addi(hi,-jl)),B.line,"0jt j="+S(B.j)+" t="+S(B.t)); return; }
  if(B.kind=="BASE0_GAP"){ if(tail){bad("в хвосте нет delta0");return;} if(B.buse==t0) base0gap(B.line,t0,dlo,dhi,t0,dlo,dhi,B.D3,B.a4); else if(B.buse==b){ if(bhi>=INF){bad("r_b не ограничено");return;} base0gap(B.line,t0,dlo,dhi,b,blo,bhi,B.D3,B.a4);} else bad("b_use не b и не t0"); return; }
  if(B.kind=="SHELLS"){ shells(B.sh,B.line,b,blo,bhi,Dprev); return; }
  // разрез r_b <= Mb / > Mb
  REQ(B.Mb>=Dprev,"Mb<D"); 
  if(B.le=="TRIPLE_0bt"){ ll hi=B.lethi<0?INF:B.lethi; REQ(b<B.let,"нужно b<t"); if(b>=B.let) return; chk(B.let,B.letlo,hi); REQ(B.letlo>B.Mb,"r_t не больше Mb");
    leaf(LL+Zmax(0,b,Dprev,B.Mb)+Zmax(0,B.let,B.letlo,hi)+Zmax(b,B.let,B.letlo-B.Mb,addi(hi,-Dprev)),B.line,"0bt b="+S(b)+" t="+S(B.let)); }
  else if(B.le=="BASE0_GAP"){ if(tail) bad("в хвосте нет delta0"); else base0gap(B.line,t0,dlo,dhi,b,Dprev,B.Mb,B.leD3,B.lea4); }
  else bad("неизвестно: "+B.le);
  curline=B.line;
  if(B.gt=="SHELLS") shells(B.sh,B.line,b,max(blo,B.Mb+1),bhi,Dprev);
  else if(B.gt=="BASE0_GAP_T0"){ if(tail) bad("в хвосте нет delta0"); else base0gap(B.line,t0,dlo,dhi,t0,dlo,dhi,B.gtD3,B.gta4);} else bad("неизвестно: "+B.gt);
}
bool KEEP=false; // не чистить таблицы (для испорченных копий одного дерева)
ll ncl=0,ncle=0; // отрезков, закрытых счётом строк; из них без случаев в дереве
D verify(Tree&T){ ncl=ncle=0;
  TT=&T; LL=T.L; if(!KEEP){I0.clear();Zm.clear();DPS.clear();Fc.clear();SP.clear();T3m.clear();} M3=-1; leaves.clear();errs.clear();maxq=0; curline=2;
  REQ(LL>=0&&LL<=4,"L"); D fc=filtcost(0,T.f0); int m=T.casc.size(); REQ(m>=1,"нет ступеней");
  for(int i=0;i<m;i++) REQ(T.casc[i].first>dG(0)&&T.casc[i].second<=LIM&&(i==0||(T.casc[i].first>T.casc[i-1].first&&T.casc[i].second>T.casc[i-1].second)),"ступени не растут, t<=d или H>0,0107n");
  auto range=[&](const vector<BC>&bs,ll lo,ll hi,int line){ curline=line; ll e=lo; for(auto&b:bs){REQ(b.b<=e,"пропущен b="+S(e)); e=max(e,b.b+1);} REQ(e>hi,"b дошло до "+S(e-1)+", нужно до "+S(hi)); };
  for(int s=0;s<m;s++){ Stage&G=T.st[s]; curline=G.line; auto [t0,H0]=T.casc[s]; REQ(G.t==t0&&G.H==H0,"ступень не та, что в заголовке"); REQ(G.D1>=1,"D1<1");
    ll cov=max(minr(t0,T.f0),s?T.casc[s-1].second+1:0)-1; 
    for(auto&v:G.iv){ curline=v.line; REQ(v.lo<=cov+1,"дыра в d0: покрыто до "+S(cov)+", дальше с "+S(v.lo)); REQ(v.lo<=v.hi&&v.lo>=1,"пустой отрезок d0"); REQ(v.hi<=LIM,"d0>0,0107n"); if(v.lo>v.hi||v.lo<1||v.hi>LIM) continue;
      if(v.lo<=cov+1) cov=max(cov,v.hi); REQ(v.hi<G.D1||v.lo>=G.D1,"d0 пересекает D1");
      t3iv(v,t0); M3=v.M; v.closed=cnt0(v.hi,T.f0)<t0+1; if(v.closed) ncl++; // t0+1 отступов в [0,v.hi] не помещаются
      ll bm=cnt0(G.D1-1,T.f0); for(int i=0;i<s;i++) if(T.casc[i].second+1>=G.D1) bm=min(bm,T.casc[i].first);
      if(v.closed&&v.bs.empty()){ncle++;M3=-1;continue;}
      if(v.hi<G.D1) range(v.bs,t0+1,bm,v.line); else range(v.bs,1,min(bm,t0),v.line);
      for(auto&b:v.bs){ curline=b.line; if(v.hi<G.D1) REQ(b.b>t0,"b<=t0 при d0<D1"); bcase(b,s,v.lo,v.hi,G.D1);} M3=-1; }
    curline=G.line; REQ(cov>=H0,"d0 покрыто до "+S(cov)+" из "+S(H0)); }
  curline=T.tline; REQ(T.Dt>=1&&T.Dt<=T.casc[0].second+1,"D_t больше H_0+1"); range(T.tail,1,min(T.casc[0].first,cnt(T.Dt-1,T.f0)),T.tline);
  for(auto&b:T.tail) bcase(b,-1,0,0,T.Dt);
  curline=0; REQ(maxq+2<=2*K,"номер строки слишком велик");
  D w=fc; for(auto&l:leaves) w=max(w,l.v);
  if(!KEEP) printf("L=%d k=%lld: B_L=%.6f k (%.1f), случаев %zu, фильтр %.4f, номер строки до %d, отрезков закрыто счётом строк %lld (без случаев в дереве %lld), ошибок %zu\n",LL,K,w/K,w,leaves.size(),fc/K,maxq,ncl,ncle,errs.size());
  if(getenv("DUMP")) for(auto&l:leaves) printf("DUMP %d %d %.9f\n",LL,l.line,l.v/K);
  if(!KEEP) sort(leaves.begin(),leaves.end(),[](const Leaf&a,const Leaf&b){return a.v>b.v;});
  return w;
}
#include "adv3.h"
void setk(ll k){ K=k; ll n=4*k+1; LIM=107*n/10000; PSI0.assign(LIM+1,0); for(ll d=1;d<=LIM;d++) PSI0[d]=psi0_raw(d); }
int main(int ac,char**av){
  init_M(); STROGO=getenv("STROGO"); if(getenv("GR")) GR=GR0=atoi(getenv("GR")); int top=getenv("TOP")?atoi(getenv("TOP")):0;
  if(ac>1&&string(av[1])=="-adv"){ setk(atoll(av[4])); Parser P;P.load(av[5]);Tree T=P.tree(); D w=verify(T); if(!errs.empty()) return 1; adversary(T,w,atof(av[2]),atoi(av[3])); return 0; }
  if(ac>1&&string(av[1])=="-mut"){ // все отрезки дерева по очереди: lo+1, hi-1, сдвиг +1, сдвиг -1
    setk(atoll(av[2])); Parser P;P.load(av[3]);Tree T=P.tree(); verify(T); if(!errs.empty()) return 1; KEEP=true; vector<tuple<ll*,ll*,int,const char*>> v;
    for(auto&S:T.st) for(auto&i:S.iv){ v.push_back({&i.lo,&i.hi,i.line,"D0"}); for(auto&b:i.bs) for(auto&h:b.sh){v.push_back({&h.lo,&h.hi,h.line,"SH"}); for(auto&d:h.db) v.push_back({&d.lo,&d.hi,d.line,"DB"});} }
    for(auto&b:T.tail) for(auto&h:b.sh){v.push_back({&h.lo,&h.hi,h.line,"SH"}); for(auto&d:h.db) v.push_back({&d.lo,&d.hi,d.line,"DB"});}
    ll n=0,acc=0; const char*nm[4]={"lo+1","hi-1","сдвиг+1","сдвиг-1"}; int part=atoi(av[4]),parts=atoi(av[5]);
    for(size_t i=part;i<v.size();i+=parts){ auto [a,b,ln,k]=v[i]; for(int m=0;m<4;m++){ if(*b<0&&(m==1||m==3)) continue; ll x=*a,y=*b; if(m==0||m==2)++*a; if(m==1)--*b; if(m==2&&y>=0)++*b; if(m==3){--*a;--*b;} D w=verify(T); n++; if(errs.empty()&&w<1e17){ if(acc++<12) printf("  принята: строка %d %s %lld..%lld %s\n",ln,k,x,y,nm[m]); } *a=x;*b=y; } }
    printf("L=%d: отрезков %zu, порч %lld, принято %lld\n",T.L,v.size(),n,acc); return 0; }
  setk(atoll(av[1])); map<int,D> B; bool ok=true;
  for(int i=2;i<ac;i++){ Parser P;P.load(av[i]);Tree T=P.tree(); D w=verify(T); B[T.L]=w;
    for(size_t j=0;j<errs.size()&&j<3;j++) printf("  ОШИБКА %s:%d: %s\n",av[i],errs[j].line,errs[j].s.c_str());
    ok&=errs.empty(); for(int j=0;j<top;j++) printf("   %.6f строка %d %s\n",leaves[j].v/K,leaves[j].line,leaves[j].s.c_str()); }
  if(B.size()==5){ D m=0; for(int a=0;a<=4;a++) for(int b=0;a+b<=4;b++) m=max(m,B[a]+B[b]); bool g=m<K-47; ok&=g; printf("наибольшая сумма %.6f k = %.1f, нужно < k-47 = %lld: %s\n",m/K,m,K-47,g?"да":"НЕТ"); }
  printf("лемма G*: применений %lld (из них с леммой C %lld, delta* до %lld), наименьший запас k-(h+delta*+q+2) = %.0f, в лемме C %.0f; 2h+delta* до %lld, огромный промежуток от %lld; теорема T3: троек (отрезок, r, p) %lld, D до %lld\n",nG,nC,maxds,slackG,slackC,maxsmall,minhuge,nT3,maxD);
  printf(ok?"ПРИНЯТО\n":"ОТВЕРГНУТО\n"); return ok?0:1;
}

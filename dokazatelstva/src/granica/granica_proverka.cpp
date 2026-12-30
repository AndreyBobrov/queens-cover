// Проверка границы 2345 (granica.md): полный перечень наборов линий доски n=4k+1 (виды 00, 11, 10) и для каждого прямой счёт противоречия в целых числах с весами из одной формулы.
// granica_proverka n0 n1 виды(три цифры 0/1: 00,11,10) потоков [печать: 0 итоги, 1 непробитые наборы, 2 все, 3 все без счёта]
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std; typedef long long ll; typedef vector<int> V;
struct Nab{int vid; V C,R,D,S; bool operator<(const Nab&o)const{return tie(vid,C,R,D,S)<tie(o.vid,o.C,o.R,o.D,o.S);} };
static V neg(const V&a){V b;for(int x:a)b.push_back(-x);sort(b.begin(),b.end());return b;}
static Nab kan(Nab z){ for(V*v:{&z.C,&z.R,&z.D,&z.S})sort(v->begin(),v->end()); Nab best=z; Nab q=z;
  for(int t=0;t<2;t++){ for(int a=0;a<2;a++){ for(int b=0;b<2;b++){ if(q<best)best=q; 
        // y -> -y : d=y-x -> -s, s -> -d
        Nab w=q; w.R=neg(q.R); w.D=neg(q.S); w.S=neg(q.D); q=w; }
      // x -> -x : d -> s, s -> d
      Nab w=q; w.C=neg(q.C); w.D=q.S; w.S=q.D; q=w; }
    // x<->y : d -> -d
    Nab w=q; swap(w.C,w.R); w.D=neg(q.D); q=w; if(z.vid==10)break; }
  return best; }
static ll ks(ll x){ if(x<0)return -1; ll r=sqrtl((long double)x); while(r*r>x)r--; while((r+1)*(r+1)<=x)r++; return r*r==x?r:-1; }
// все неубывающие наборы из e чисел |x|<=top с суммой s и суммой квадратов q
template<class F> void razlozh(int e,ll s,ll q,int top,int lo,V&cur,F f){
  if(q<0||s*s>e*q&&e>0) return; if(e==0){ if(s==0&&q==0)f(cur); return; }
  if(e==1){ if(s*s==q&&s>=lo&&s<=top&&s>=-top){cur.push_back(s);f(cur);cur.pop_back();} return; }
  if(e==2){ ll t=ks(2*q-s*s); if(t<0||((s-t)&1))return; ll x=(s-t)/2,y=(s+t)/2; if(x<lo||x<-top||y>top)return; cur.push_back(x);cur.push_back(y);f(cur);cur.pop_back();cur.pop_back(); return; }
  for(int x=max(lo,-top);(ll)x*e<=s;x++){ if((ll)x*x>q)continue; cur.push_back(x); razlozh(e-1,s-x,q-(ll)x*x,top,x,cur,f); cur.pop_back(); } }
// класс: обязательные линии: |D|<LD кроме XD, |S|<LS кроме XS (одной чётности p), числа в половинных номерах
struct Kl{int LD,LS; V XD,XS; ll nD,nS,sD,sS,q;};
static void ryad(int p,int L,ll&n,ll&q){ n=0;q=0; for(int z=p;z<L;z+=2){ n+=z?2:1; q+=(z?2ll:1ll)*z*z; } }
struct Dos{ int k; set<Nab> out; vector<ll> cn[2],cq[2]; vector<Kl> t1[2];
  void ini(int k_){k=k_;out.clear(); for(int p=0;p<2;p++){cn[p].assign(2*k+6,0);cq[p]=cn[p]; for(int L=0;L<2*k+6;L++)if(L==0||(L&1)==p||1){ if(L>=1){cn[p][L]=cn[p][L-1];cq[p][L]=cq[p][L-1]; int z=L-1; if((z&1)==p){cn[p][L]+=z?2:1;cq[p][L]+=2ll*z*z;} } } }
    for(int p=0;p<2;p++){ t1[p].clear(); for(int d1=p;d1<=2*k+2-p;d1+=2){ Kl c; c.LD=d1;c.LS=2*k+2-d1; fin(p,c); t1[p].push_back(c);} } }
  void fin(int p,Kl&c){ c.nD=cn[p][c.LD]-c.XD.size(); c.nS=cn[p][c.LS]-c.XS.size(); c.q=cq[p][c.LD]+cq[p][c.LS]; c.sD=c.sS=0; for(int x:c.XD){c.sD-=x;c.q-=(ll)x*x;} for(int x:c.XS){c.sS-=x;c.q-=(ll)x*x;} }
  // тип II: перебор по определению: ближайшие пропуски D*,S* в закрытой клетке, остальные пропуски внутри пределов
  void t2(int p,bool eA,int A,bool eB,int B,int hm,vector<Kl>&r){ r.clear(); set<array<V,2>> seen; auto E=[&](int D,int S){return (eA&&S-D==2*A)||(eB&&S+D==2*B);};
    auto odna=[&](int D,int S){ if((D-p)&1||(S-p)&1)return; int d=abs(D),s=abs(S),hh=2*k-d-s; if(hh<0||hh>2*hm)return; if(!E(D,S))return;
      V cd,cs; for(int z=d;z<=2*k-s;z+=2)for(int x:{z,-z}){ if(E(x,S))cd.push_back(x); if(!z)break; } for(int z=s;z<=2*k-d;z+=2)for(int x:{z,-z}){ if(E(D,x))cs.push_back(x); if(!z)break; }
      for(int a=1;a<1<<cd.size();a++)for(int b=1;b<1<<cs.size();b++){ V XD,XS; bool ok1=0,ok2=0; for(size_t i=0;i<cd.size();i++)if(a>>i&1){XD.push_back(cd[i]);ok1|=cd[i]==D;} for(size_t i=0;i<cs.size();i++)if(b>>i&1){XS.push_back(cs[i]);ok2|=cs[i]==S;} if(!ok1||!ok2)continue;
        bool ok=1; for(int x:XD)for(int y:XS)if(abs(x)+abs(y)<=2*k&&!E(x,y))ok=0; if(!ok)continue; sort(XD.begin(),XD.end());sort(XS.begin(),XS.end()); if(!seen.insert({XD,XS}).second)continue;
        Kl c;c.LD=2*k-s+2;c.LS=2*k-d+2;c.XD=XD;c.XS=XS;fin(p,c);r.push_back(c);} };
    // S-D=2A или S+D=2B, |D|+|S|=2k-2h: решаем перебором знаков, на отрезке все
    auto pary=[&](int M,int sg){ // S = sg*D + 2M
      for(int h=0;h<=hm;h++){ int T=2*k-2*h; if(T<0)continue; if(2*abs(M)==T){ for(int D=-2*k;D<=2*k;D++){int S=sg*D+2*M; if(abs(D)+abs(S)==T)odna(D,S);} }
        else for(int D0:{T/2-M,-(T/2)-M,T/2+M,M-T/2}) for(int D=D0-1;D<=D0+1;D++){int S=sg*D+2*M; if(abs(D)+abs(S)==T)odna(D,S);} } };
    if(eA)pary(A,1); if(eB)pary(B,-1); }
  void linii(int p,const Kl&c,V&D,V&S){ for(int z=p;z<c.LD;z+=2)for(int x:{z,-z}){ if(find(c.XD.begin(),c.XD.end(),x)==c.XD.end())D.push_back(2*x); if(!z)break; } for(int z=p;z<c.LS;z+=2)for(int x:{z,-z}){ if(find(c.XS.begin(),c.XS.end(),x)==c.XS.end())S.push_back(2*x); if(!z)break; } }
  // чётные диагонали: M штук в каждом семействе, суммы (половинные) TD,TS, квадраты TQ; доп. нечётные линии ex
  template<class G> void sobrat(const Kl&a,const Kl&b,int M,ll TD,ll TS,ll TQ,G gotovo){ int eD=M-a.nD-b.nD,eS=M-a.nS-b.nS; if(eD<0||eS<0)return; ll q=TQ-a.q-b.q; if(q<0||q>4ll*k*k*(eD+eS))return; ll sD=TD-a.sD-b.sD,sS=TS-a.sS-b.sS; if(sD*sD>eD*q||sS*sS>eS*q)return;
    auto vyd=[&](const V&xD,const V&xS){ V D,S; linii(0,a,D,S);linii(1,b,D,S); for(int x:xD)D.push_back(2*x); for(int x:xS)S.push_back(2*x); gotovo(D,S); };
    V c1,c2; if(eD==0){ razlozh(eS,sS,q,2*k,-2*k,c1,[&](V&x){vyd({},x);}); } else if(eS==0){ razlozh(eD,sD,q,2*k,-2*k,c1,[&](V&x){vyd(x,{});}); }
    else { // перебрать сторону D целиком
      function<void(int,ll,ll,int,V&)> f=[&](int e,ll s,ll qq,int lo,V&cur){ if(qq<0)return; if(e==1){ if(s<lo||s>2*k||s<-2*k||s*s>qq)return; cur.push_back(s); V c; V sv=cur; razlozh(eS,sS,qq-s*s,2*k,-2*k,c,[&](V&x){vyd(sv,x);}); cur.pop_back(); return;} for(int x=max(lo,-2*k);(ll)x*e<=s;x++){cur.push_back(x);f(e-1,s-x,qq-(ll)x*x,x,cur);cur.pop_back();} };
      f(eD,sD,q,-2*k,c1); } }
  bool mod4(const Nab&z){ // число ферзей по чётностям и остаткам: есть ли неотрицательная раскладка
    int c[2]={0,0},r[2]={0,0},d[4]={0},s[4]={0}; for(int x:z.C)c[x&1]++; for(int x:z.R)r[x&1]++; for(int x:z.D)d[x&3]++; for(int x:z.S)s[x&3]++;
    for(int q00=0;q00<=min(c[0],r[0]);q00++){ int q01=c[0]-q00,q10=r[0]-q00,q11=c[1]-q10; if(q11<0)continue; // qXY: чётность столбца, строки
      // 00: d=s mod4 (0,0)/(2,2); 11: (0,2)/(2,0); 01 (столбец чётный, строка нечётная): s-d=2x=0: (1,1)/(3,3); 10: (1,3)/(3,1)
      for(int u=0;u<=q00;u++){ int v=d[0]-u; if(v<0||v>q11)continue; if(d[2]!=(q00-u)+(q11-v)||s[0]!=u+(q11-v)||s[2]!=(q00-u)+v)continue;
        for(int a=0;a<=q01;a++){ int b=d[1]-a; if(b<0||b>q10)continue; if(d[3]!=(q01-a)+(q10-b)||s[1]!=a+(q10-b)||s[3]!=(q01-a)+b)continue; return true; } } } return false; }
  void dob(int vid,const V&C,const V&R,const V&D,const V&S){ Nab z{vid,C,R,D,S}; if(!mod4(z))return; out.insert(kan(z)); }
  void vid00(){ V C; for(int x=-2*k;x<=2*k;x+=2)C.push_back(x); ll T=0; for(int x:C)T+=(ll)x*x; // сумма d^2+s^2 = 4T, половинные: T
    // классы: (D чёт,S нечёт) и (S чёт,D нечёт): клетки |D|+|S|<=2k-1. a: первый пропуск чётного D, c: чётного S
    for(int a=0;a<=k;a++)for(int c=max(0,a-3);c<=min(k,a+3);c++){ Kl A,B; // собрать как «класс 0»= чётные D и чётные S, «класс 1»= нечётные
        A.LD=2*a;A.LS=2*c;fin(0,A); B.LD=2*(k-c)+1;B.LS=2*(k-a)+1; if(B.LD<1)B.LD=1; if(B.LS<1)B.LS=1; fin(1,B);
        sobrat(A,B,2*k+1,0,0,T,[&](V&D,V&S){dob(0,C,C,D,S);}); } }
  void vid11(){ V O; for(int x=-2*k+1;x<=2*k-1;x+=2)O.push_back(x); ll T0=0; for(int x:O)T0+=2ll*x*x; // sum(d^2+s^2)=2(sumC2+sumR2) => половинные: (T0+al^2+be^2)/2
    auto CR=[&](int a){V c=O;c.push_back(a);return c;};
    // окно для пар типа I по квадратам
    vector<pair<int,int>> I; for(int i=0;i<(int)t1[0].size();i++)for(int j=0;j<(int)t1[1].size();j++){ auto&a=t1[0][i];auto&b=t1[1][j]; int eD=2*k+1-a.nD-b.nD,eS=2*k+1-a.nS-b.nS; if(eD<0||eS<0)continue; ll q=a.q+b.q; if(q*2>T0+8ll*k*k)continue; if(2*q+2*4ll*k*k*(eD+eS)<T0)continue; I.push_back({i,j}); }
    // оба нечётные
    for(int al=1;al<2*k;al+=2)for(int be=al;be<2*k;be+=2)for(auto&ij:I){ ll t=T0+(ll)al*al+(ll)be*be; if(t&1)continue; sobrat(t1[0][ij.first],t1[1][ij.second],2*k+1,(be-al)/2,(be+al)/2,t/2,[&](V&D,V&S){dob(11,CR(al),CR(be),D,S);}); }
    // столбец чётный, строка нечётная: r=1
    for(int A=0;A<=k;A++){ vector<Kl> g[2]; for(int p=0;p<2;p++){ t2(p,1,A,0,0,1,g[p]); }
      auto para=[&](const Kl&a,const Kl&b){ int eD=2*k-a.nD-b.nD,eS=2*k-a.nS-b.nS; if(eD<0||eS<0)return; if(eD||eS){ // не должно быть; если есть, перебрать y0
            if(2*(a.q+b.q)>T0+8ll*k*k+100)return; if(2*(a.q+b.q)+8ll*k*k*(eD+eS+2)<T0)return; fprintf(stderr,"k=%d: лишние при r=1, A=%d eD=%d eS=%d\n",k,A,eD,eS); return; }
          ll sD=a.sD+b.sD,sS=a.sS+b.sS; if(sD!=sS)return; for(int be=1;be<2*k;be+=2){ int y=be-2*sD; if(abs(y)>2*k-1)continue; ll d0=y-2*A,s0=y+2*A; if(4*(a.q+b.q)+d0*d0+s0*s0!=2*(T0+4ll*A*A+(ll)be*be))continue; V D,S; linii(0,a,D,S);linii(1,b,D,S);D.push_back(d0);S.push_back(s0);dob(11,CR(2*A),CR(be),D,S);} };
      for(auto&a:t1[0])for(auto&b:g[1])para(a,b); for(auto&a:g[0])for(auto&b:t1[1])para(a,b); for(auto&a:g[0])for(auto&b:g[1])para(a,b);
      for(int i=0;i<(int)t1[0].size();i++)for(auto&b:t1[1])if(abs(t1[0][i].nD+b.nD-2*k)<=1)para(t1[0][i],b); }
    // оба чётные
    vector<int> poD[2]; for(int p=0;p<2;p++){ poD[p].assign(2*k+5,-1); for(int i=0;i<(int)t1[p].size();i++)poD[p][t1[p][i].nD]=i; } // nD=0 у p=0 только d1=0; у p=1 d1=1
    for(int A=0;A<=k;A++)for(int B=A;B<=k;B++){ vector<Kl> g[2]; for(int p=0;p<2;p++)t2(p,1,A,1,B,3,g[p]); ll t=T0+4ll*A*A+4ll*B*B; int D0=2*(B-A),S0=2*(A+B);
      auto got=[&](V&D,V&S){ if(find(D.begin(),D.end(),D0)==D.end()||find(S.begin(),S.end(),S0)==S.end())return; dob(11,CR(2*A),CR(2*B),D,S); };
      for(auto&ij:I)sobrat(t1[0][ij.first],t1[1][ij.second],2*k+1,B-A,A+B,t/2,got);
      for(int p=0;p<2;p++)for(auto&a:g[p])for(int n=max(0ll,2*k+1-a.nD-8);n<=2*k+1-a.nD;n++){ int i=poD[1-p][n]; if(i<0)continue; const Kl&b=t1[1-p][i]; sobrat(p?b:a,p?a:b,2*k+1,B-A,A+B,t/2,got); }
      for(auto&a:g[0])for(auto&b:g[1]){ sobrat(a,b,2*k+1,B-A,A+B,t/2,got);
        // r=2: ферзи (2A,y1) и (x2,2B)
        int eD=2*k-1-a.nD-b.nD,eS=2*k-1-a.nS-b.nS; if(eD<0||eS<0)continue; auto odd=[&](int y,int x,V&D,V&S){ D.push_back(y-2*A);S.push_back(y+2*A);D.push_back(2*B-x);S.push_back(2*B+x);dob(11,CR(2*A),CR(2*B),D,S); };
        if(!eD&&!eS){ // сумма d: 2(B-A)=2sD+ y-2A+2B-x => y-x=-2sD ; сумма s: 2(A+B)=2sS+y+2A+2B+x => y+x=-2sS
          ll y=-(a.sD+b.sD)-(a.sS+b.sS),x=(a.sD+b.sD)-(a.sS+b.sS); if(!(y&1)||!(x&1)||llabs(x)>=2*k||llabs(y)>=2*k)continue; ll q=4*(a.q+b.q)+(y-2*A)*(y-2*A)+(y+2*A)*(y+2*A)+(2*B-x)*(2*B-x)+(2*B+x)*(2*B+x); if(q!=2*t)continue; V D,S;linii(0,a,D,S);linii(1,b,D,S);odd(y,x,D,S); }
        else for(int y=1-2*k;y<2*k;y+=2)for(int x=1-2*k;x<2*k;x+=2){ ll o=(ll)(y-2*A)*(y-2*A)+(ll)(y+2*A)*(y+2*A)+(ll)(2*B-x)*(2*B-x)+(ll)(2*B+x)*(2*B+x); if((2*t-o)%4)continue; ll td=2*(B-A)-(y-2*A+2*B-x),ts=2*(A+B)-(y+2*A+2*B+x); sobrat(a,b,2*k-1,td/2,ts/2,(2*t-o)/4,[&](V&D,V&S){odd(y,x,D,S);}); } } } }
  // вид 10: столбцы нечётные + al, строки чётные. Нечётные диагонали класса c: |z_i|=2i-1, z_i = c mod 4
  struct K10{ int nD,nS,xD,xS; ll sD,sS,q; };
  int mt(int c,int i){ int v=2*i-1; return ((v&3)==c)?v:-v; }
  void vid10(){ V O,Ev; for(int x=-2*k+1;x<2*k;x+=2)O.push_back(x); for(int x=-2*k;x<=2*k;x+=2)Ev.push_back(x); ll T0=0; for(int x:O)T0+=2ll*x*x; for(int x:Ev)T0+=2ll*x*x; // sum d2+s2=T0+2al^2
    vector<ll> ps[4],pq(2*k+2,0); for(int c:{1,3}){ps[c].assign(2*k+2,0);for(int i=1;i<=2*k;i++)ps[c][i]=ps[c][i-1]+mt(c,i);} for(int i=1;i<=2*k;i++)pq[i]=pq[i-1]+(ll)(2*i-1)*(2*i-1);
    auto mk=[&](int c,int nD,int nS,int xD,int xS){ K10 z{nD-(xD>0),nS-(xS>0),xD,xS,ps[c][nD],ps[c][nS],pq[nD]+pq[nS]}; if(xD){z.sD-=mt(c,xD);z.q-=(ll)(2*xD-1)*(2*xD-1);} if(xS){z.sS-=mt(c,xS);z.q-=(ll)(2*xS-1)*(2*xS-1);} return z; };
    auto lin=[&](int c,const K10&z,V&D,V&S){ for(int i=1;i<=z.nD+(z.xD>0);i++)if(i!=z.xD)D.push_back(mt(c,i)); for(int i=1;i<=z.nS+(z.xS>0);i++)if(i!=z.xS)S.push_back(mt(c,i)); };
    vector<K10> I[4]; for(int c:{1,3})for(int p=0;p<=2*k;p++)I[c].push_back(mk(c,p,2*k-p,0,0));
    auto CC=[&](int a){V c=O;c.push_back(a);return c;}; const int top=4*k-1;
    // al нечётный: 2k+1 нечётных диагоналей, лишних 2
    for(int p=0;p<=2*k;p++)for(int r=max(0,2*k-1-p);r<=min(2*k,2*k+1-p);r++){ auto&a=I[1][p];auto&b=I[3][r]; int eD=2*k+1-a.nD-b.nD,eS=2*k+1-a.nS-b.nS; if(eD<0||eS<0)continue; ll q=a.q+b.q; if(q>T0+8ll*k*k||q+(ll)(eD+eS)*top*top<T0)continue;
      for(int al=1;al<2*k;al+=2){ ll rq=T0+2ll*al*al-q,sD=-al-a.sD-b.sD,sS=al-a.sS-b.sS; if(rq<0)continue; auto em=[&](const V&xD,const V&xS){ for(int x:xD)if(!(x&1))return; for(int x:xS)if(!(x&1))return; V D,S;lin(1,a,D,S);lin(3,b,D,S);for(int x:xD)D.push_back(x);for(int x:xS)S.push_back(x);dob(10,CC(al),Ev,D,S);};
        V c; if(eD==0){ if(sD==0)razlozh(eS,sS,rq,top,-top,c,[&](V&x){em({},x);}); } else if(eS==0){ if(sS==0)razlozh(eD,sD,rq,top,-top,c,[&](V&x){em(x,{});}); } else if(eD==1&&eS==1){ if(sD*sD+sS*sS==rq&&llabs(sD)<=top&&llabs(sS)<=top)em({(int)sD},{(int)sS}); } } }
    // al=2A: 2k нечётных + ферзь (2A,2B)
    for(int A=0;A<=k;A++){ vector<K10> g[4]; for(int c:{1,3})for(int i=1;i<=2*k;i++){ int s=mt(c,i)+4*A; if(abs(s)>top)continue; int j=(abs(s)+1)/2; if(mt(c,j)!=s)continue; int h=2*k+1-i-j; if(h<0||h>2)continue; int nD=2*k+1-j,nS=2*k+1-i; g[c].push_back(mk(c,nD,nS,i,j)); }
      auto para=[&](const K10&a,const K10&b){ int eD=2*k-a.nD-b.nD,eS=2*k-a.nS-b.nS; if(eD<0||eS<0)return; ll q=a.q+b.q,Q=T0+8ll*A*A; if(q>Q||q+(ll)(eD+eS+2)*16*k*k<Q)return;
        for(int B=-k;B<=k;B++){ ll d0=2*(B-A),s0=2*(B+A),rq=Q-q-d0*d0-s0*s0; if(rq<0)continue; ll sD=-2*A-a.sD-b.sD-d0,sS=2*A-a.sS-b.sS-s0; if(eD==0&&sD)continue; if(eS==0&&sS)continue; auto em=[&](const V&xD,const V&xS){ for(int x:xD)if(!(x&1))return; for(int x:xS)if(!(x&1))return; V D,S;lin(1,a,D,S);lin(3,b,D,S);for(int x:xD)D.push_back(x);for(int x:xS)S.push_back(x);D.push_back(d0);S.push_back(s0);dob(10,CC(2*A),Ev,D,S);};
          V c; if(eD==0)razlozh(eS,sS,rq,top,-top,c,[&](V&x){em({},x);}); else if(eS==0)razlozh(eD,sD,rq,top,-top,c,[&](V&x){em(x,{});}); else if(eD==1&&eS==1){ if(sD*sD+sS*sS==rq&&llabs(sD)<=top&&llabs(sS)<=top)em({(int)sD},{(int)sS}); } else fprintf(stderr,"k=%d вид10 eD=%d eS=%d\n",k,eD,eS); } };
      for(int p=0;p<=2*k;p++)para(I[1][p],I[3][2*k-p]);
      for(auto&a:g[1])for(int r=0;r<=2*k;r++)if(abs(a.nD+r-2*k)<=3)para(a,I[3][r]);
      for(auto&b:g[3])for(int r=0;r<=2*k;r++)if(abs(b.nD+r-2*k)<=3)para(I[1][r],b);
      for(auto&a:g[1])for(auto&b:g[3])para(a,b); } }
};
// веса
static double fc(double u){ const double r1=2.1419,r2=1.2249,m=.5484,ms=.923; double p0=r1*u*u,pH=.25-r2*(u-m)*(u-m),ps=.1376+r1*(u-ms)*(u-ms); if(u<.2)return p0; if(u<.4)return min(p0,pH); return min(pH,ps); }
static double fL(double t){ const double r1=2.1419,r2=1.2249,m=.5484,ms=.923; double a=.0898+r2/2*t*t,b=.4312-r1/2*(t-ms)*(t-ms),c=.4102+r2/2*(t-2*m)*(t-2*m); if(t<.6)return a; if(t<.75)return min(a,b); if(t<1)return min(b,c); return c; }
static double fS(double t){ const double r1=2.1419,r2=1.2249,m=.5484; double g=.5-r1/2*t*t; if(t>=2*m)return r2/2*(t-2*m)*(t-2*m); return max(0.,g); }
static ll zapas(const Nab&z,int k){ const double M=1e7; int o=4*k; vector<int> wC(4*k+1,INT_MIN),wR=wC,wD(8*k+1,INT_MIN),wS=wD; auto W=[&](double w){return (int)floor(M*w)-2500000;};
  int gl=z.vid==0?0:1; // главная чётность столбцов
  int pc=z.vid==0?0:1, pr=z.vid==11?1:0; (void)gl;
  for(int x:z.C)wC[x+2*k]=W((x&1)==pc?fc(abs(x)/(2.*k)):0); for(int x:z.R)wR[x+2*k]=W((x&1)==pr?fc(abs(x)/(2.*k)):0);
  // классы диагоналей
  auto kl=[&](int d){ if(z.vid==10)return (d&1)?((d&3)==1?0:1):-1; return (d&1)?-1:((d>>1)&1); }; int c[2]={0,0}; for(int d:z.D){int q=kl(d);if(q>=0)c[q]++;} int sh=c[0]<c[1]?0:1, shS=z.vid==0?sh:1-sh;
  for(int d:z.D){int q=kl(d);double t=abs(d)/(2.*k);wD[d+o]=W(q<0?0:q==sh?fS(t):fL(t));} for(int s:z.S){int q=kl(s);double t=abs(s)/(2.*k);wS[s+o]=W(q<0?0:q==shS?fS(t):fL(t));}
  ll L=0; for(int x:z.C)L+=wC[x+2*k]; for(int x:z.R)L+=wR[x+2*k]; for(int x:z.D)L+=wD[x+o]; for(int x:z.S)L+=wS[x+o]; ll Rr=0;
  for(int y=-2*k;y<=2*k;y++)if(wR[y+2*k]!=INT_MIN)for(int x=-2*k;x<=2*k;x++)if(wC[x+2*k]!=INT_MIN){ int a=wD[y-x+o],b=wS[y+x+o]; if(a==INT_MIN||b==INT_MIN)continue; ll w=(ll)a+b+wC[x+2*k]+wR[y+2*k]; if(w>0)Rr+=w; }
  return L-Rr; }
int main(int c,char**v){ int n0=atoi(v[1]),n1=atoi(v[2]); string vd=v[3]; int nt=atoi(v[4]),pech=c>5?atoi(v[5]):0; atomic<int> nx{n0}; mutex mu; ll vs[3]={0},pl[3]={0}; map<int,string> res;
  vector<thread> th; for(int i=0;i<nt;i++)th.emplace_back([&]{ for(;;){ int n=nx.fetch_add(4); if(n>n1)return; Dos d; d.ini((n-1)/4); if(vd[0]=='1')d.vid00(); if(vd[1]=='1')d.vid11(); if(vd[2]=='1')d.vid10(); int a[3]={0},b[3]={0}; ll mn[3]={LLONG_MAX,LLONG_MAX,LLONG_MAX}; string s;
      for(auto&z:d.out){ int q=z.vid==0?0:z.vid==11?1:2; a[q]++; ll zz=pech==3?1:zapas(z,d.k); mn[q]=min(mn[q],zz); if(zz<=0)b[q]++; if(pech==2||pech==3||(pech==1&&zz<=0)){ ostringstream os; os<<"S "<<n<<" "<<z.vid; auto pr=[&](const V&x){os<<" |";for(int y:x)os<<" "<<y;}; pr(z.C);pr(z.R);pr(z.D);pr(z.S); s+=os.str()+"\n"; } }
      char u[300]; auto f=[&](ll x){return x==LLONG_MAX?99.:x/1e7;}; snprintf(u,300,"n=%d 00: %d непробитых %d запас %.4f | 11: %d непр %d запас %.4f | 10: %d непр %d запас %.4f\n",n,a[0],b[0],f(mn[0]),a[1],b[1],f(mn[1]),a[2],b[2],f(mn[2]));
      lock_guard<mutex> g(mu); for(int q=0;q<3;q++){vs[q]+=a[q];pl[q]+=b[q];} res[n]=s+u; } }); for(auto&t:th)t.join();
  for(auto&r:res)fputs(r.second.c_str(),stdout); printf("ИТОГО %d..%d наборов: 00 %lld, 11 %lld, 10 %lld; непробитых формулой: %lld, %lld, %lld\n",n0,n1,vs[0],vs[1],vs[2],pl[0],pl[1],pl[2]); }

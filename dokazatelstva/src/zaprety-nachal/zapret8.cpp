// Рецензент 8. Третья программа для раздела 4 (и, с GG/ML/MR, для классов раздела 5). Написана по тексту лемм 34-37, чужой код не взят.
// Узел = (состояние, пара потерь). Сначала столбцы 0..b отдельно, дальше установившаяся часть. Состояние: Q бит i = q(x-1-i), F бит i: r(x+i) вынуждена.
// ./zapret8 lm sm a,b ...   окружение: GG=g ML=1 MR=1 (класс без a1, без a2), VERB=1
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long U; typedef vector<int> VI;
int a,b,lm,sm,G=1,ML=0,MR=0,verb=0; const int K0=587; int NC; int Cl[16],Cs[16],cod[5][6]; u TT,MSK;
double E1[40]; // E(m) одного класса, точные дроби e8.py, при m > 13 только вместе с леммой 10 и m*m <= k
void tablE(){ for(double&z:E1)z=1e9; double t[]={16,193/6.,43/2.,169/10.,85/3.,321/14.,103/4.,521/18.,144/5.,769/22.,205/6.,1065/26.,244/7.,1409/30.,613/16.,1801/34.,368/9.,58.98,887/20.,64.99,516/11.,70.99,403/8.}; for(int i=0;i<23;i++)E1[i+2]=t[i]; }
struct Arc{int to; unsigned char o;};
bool hod(u st,int o,u&s2){ u Q=st&MSK,F=st>>b; int q=o&1,r=o>>1&1,e=o>>2; if((F&1)&&!r)return false; if(e&&!q&&!r)return false; F>>=1; if(e)F|=TT&~Q; s2=(((Q<<1)|q)&MSK)|(F<<b); return true; }
int cena(int o){return (o&1)+(o>>1&1)-(o>>2);}
u sdvig(u m,int dl,int ds){ if(!dl&&!ds)return m; u r=0; for(int i=0;i<NC;i++)if(m>>i&1){int l=Cl[i]+dl,s=Cs[i]+ds;if(l<=lm&&l+s<=sm)r|=1u<<cod[l][s];} return r; }
bool sovm(int c,u bw){ for(int i=0;i<NC;i++)if(bw>>i&1){ if(Cl[c]+Cl[i]<=lm&&Cl[c]+Cs[c]+Cl[i]+Cs[i]<=sm)return true;} return false; }
struct Gr{ int n=0,n0=0; VI xs,code; vector<u> ap; vector<Arc> ar; vector<pair<int,int>> kon; /*узел, ход (или -1: MR)*/ VI beg,cyc; VI nach; // компоненты: beg[c]..beg[c+1], узлы по порядку цикла
  VI vid; vector<VI> sym; VI lim; vector<char> sred; } g;
// вид: 0 нет цикла, 1 пустой, 2 сплошной, 3+i семейство i
int md[3]; int chet=-1;
bool postr(){ g=Gr(); MSK=(1u<<b)-1; TT=(1u<<(a-1))|(1u<<(b-1)); NC=0; memset(cod,-1,sizeof cod); for(int l=0;l<=lm;l++)for(int s=0;l+s<=sm&&s<6;s++){Cl[NC]=l;Cs[NC]=s;cod[l][s]=NC++;}
  size_t R=(size_t)1<<(2*b); vector<unsigned short> fw(R,0),bw(R,0);
  // начало
  int x0=ML?1:0; vector<map<U,u>> L(b+2); for(u Q=0;Q<=MSK;Q++){ int s=ML?__builtin_popcount(Q):__builtin_popcount(Q&~TT); if(s>sm||s>5)continue; U fl=ML?0:((Q>>(a-1)&1)|((Q>>(b-1)&1)<<1)); L[x0][(U)Q|fl<<32]|=1u<<cod[0][s]; }
  auto shag0=[&](int x,U key,int o,U&k2,int&ds)->bool{ u st=(u)key; U fl=key>>32; u s2; if(x==0&&!(o>>2))return false; if(!hod(st,o,s2))return false; int r=o>>1&1; ds=0; if(x>=1){ if(ML)ds=r; else if(x==a||x==b){ ds=(int)(x==a?fl&1:fl>>1&1)+r-1; if(ds<0)return false; } else ds=r; } if(x>=a)fl&=2; if(x>=b)fl=0; k2=s2|fl<<32; return true; };
  for(int x=x0;x<=b;x++)for(auto&p:L[x])for(int o=0;o<8;o++){U k2;int ds;if(!shag0(x,p.first,o,k2,ds))continue;u m=sdvig(p.second,cena(o),ds);if(m)L[x+1][k2]|=m;}
  vector<u> q; for(auto&p:L[b+1]){ fw[(u)p.first]|=p.second; q.push_back((u)p.first);} 
  while(!q.empty()){ u s=q.back(); q.pop_back(); u m=fw[s]; for(int o=0;o<8;o++){u s2;if(!hod(s,o,s2))continue;u r=sdvig(m,cena(o),0);if(r&~fw[s2]){fw[s2]|=r;q.push_back(s2);}} }
  // конец: сколько потерь стоит последний ход
  auto konec=[&](u s,int o,int&cl,int&cs)->bool{ if(MR){ if(o)return false; cl=0; cs=__builtin_popcount(s&MSK)+__builtin_popcount(s>>b); return cs<=5&&cs<=sm; } if(!(o>>2))return false; u s2; if(!hod(s,o,s2))return false; cl=cena(o); cs=0; u Q=s&MSK,F2=s2>>b; for(int y=1;y<=b;y++)cs+=(Q>>(y-1)&1)+(F2>>(y-1)&1)-(TT>>(y-1)&1); return cl<=lm&&cs<=5&&cl+cs<=sm; };
  // назад: простая итерация до неподвижной точки по достижимым
  vector<u> sp; for(size_t s=0;s<R;s++)if(fw[s]){ sp.push_back(s); for(int o=0;o<8;o++){int cl,cs; if(konec(s,o,cl,cs))bw[s]|=1u<<cod[cl][cs];} }
  // предки: s -> s2; строим список предков явно
  { vector<u> deg(R+1,0); for(u s:sp)for(int o=0;o<8;o++){u s2;if(hod(s,o,s2)&&cena(o)<=lm&&fw[s2])deg[s2+1]++;} for(size_t i=0;i<R;i++)deg[i+1]+=deg[i]; vector<u> pr(deg[R]); vector<u> p(deg.begin(),deg.end()-1); for(u s:sp)for(int o=0;o<8;o++){u s2;if(hod(s,o,s2)&&cena(o)<=lm&&fw[s2])pr[p[s2]++]=s<<3|o;} // b<=12: 24+3 бит
    vector<u> w; for(u s:sp)if(bw[s])w.push_back(s); while(!w.empty()){u s=w.back();w.pop_back();u m=bw[s];for(u t=deg[s];t<deg[s+1];t++){u s0=pr[t]>>3;u r=sdvig(m,cena(pr[t]&7),0);if(r&~bw[s0]){bw[s0]|=r;w.push_back(s0);}}} }
  vector<map<U,u>> Lb(b+2); for(auto&p:L[b+1])Lb[b+1][p.first]=bw[(u)p.first]; for(int x=b;x>=x0;x--)for(auto&p:L[x]){u m=0;for(int o=0;o<8;o++){U k2;int ds;if(!shag0(x,p.first,o,k2,ds))continue;auto it=Lb[x+1].find(k2);if(it!=Lb[x+1].end())m|=sdvig(it->second,cena(o),ds);}Lb[x][p.first]=m;}
  // узлы установившейся части
  VI of(sp.size()+1,0); vector<unsigned short> jv(sp.size()); vector<int> nom(R,-1); for(size_t i=0;i<sp.size();i++){u s=sp[i],m=0;nom[s]=i;for(int c=0;c<NC;c++)if((fw[s]>>c&1)&&sovm(c,bw[s]))m|=1u<<c;jv[i]=m;of[i+1]=of[i]+__builtin_popcount(m);} int N=of[sp.size()];
  auto id=[&](u s,int c)->int{int i=nom[s];if(i<0||!(jv[i]>>c&1))return -1;return of[i]+__builtin_popcount(jv[i]&((1u<<c)-1));};
  VI sst(N),sc(N); for(size_t i=0;i<sp.size();i++)for(int c=0;c<NC;c++)if(jv[i]>>c&1){int j=id(sp[i],c);sst[j]=sp[i];sc[j]=c;}
  // Тарьян по ходам цены 0 (код не меняется)
  VI num(N,0),low(N),cmp(N,-1),st; vector<char> it(N,0); vector<VI> cs; int cnt=0; VI stk; for(int r=0;r<N;r++)if(!num[r]){stk.push_back(r);num[r]=low[r]=++cnt;st.push_back(r);while(!stk.empty()){int v=stk.back();if(it[v]<8){int o=it[v]++;if(cena(o))continue;u s2;if(!hod(sst[v],o,s2))continue;int w=id(s2,sc[v]);if(w<0)continue;if(!num[w]){num[w]=low[w]=++cnt;st.push_back(w);stk.push_back(w);}else if(cmp[w]<0)low[v]=min(low[v],num[w]);}else{stk.pop_back();if(low[v]==num[v]){VI c;int w;do{w=st.back();st.pop_back();cmp[w]=cs.size();c.push_back(w);}while(w!=v);cs.push_back(c);}if(!stk.empty())low[stk.back()]=min(low[stk.back()],low[v]);}}}
  // порядок: по l, внутри обратный порядок Тарьяна
  VI ord; for(int l=0;l<=lm;l++)for(int c=(int)cs.size()-1;c>=0;c--)if(Cl[sc[cs[c][0]]]==l)ord.push_back(c);
  // начальные узлы первыми
  map<pair<int,U>,VI> ini; for(int x=x0;x<=b;x++)for(auto&p:L[x]){VI v(NC,-1);for(int c=0;c<NC;c++)if((p.second>>c&1)&&sovm(c,Lb[x][p.first])){v[c]=g.n++;g.xs.push_back(x);g.code.push_back(c);if(x==x0)g.nach.push_back(v[c]);}ini[{x,p.first}]=v;} g.n0=g.n;
  VI nn(N,-1); g.beg.push_back(g.n); for(int c:ord){auto&C=cs[c]; // цикл?
      VI sy; int L_=0; int first=C[0]; bool est=false; for(int v:C){int k=0;for(int o=0;o<8;o++)if(!cena(o)){u s2;if(hod(sst[v],o,s2)){int w=id(s2,sc[v]);if(w>=0&&cmp[w]==c)k++;}} if(k>1){printf("  !! есть не простой цикл\n");return false;} if(k)est=true;}
      VI po; if(est){int v=first;do{po.push_back(v);int nx=-1;for(int o=0;o<8;o++)if(!cena(o)){u s2;if(hod(sst[v],o,s2)){int w=id(s2,sc[v]);if(w>=0&&cmp[w]==c){nx=w;sy.push_back(o);}}}v=nx;}while(v!=first); if(po.size()!=C.size()){puts("!! странно");return false;} L_=po.size();} else po=C;
      for(int v:po){nn[v]=g.n++;g.code.push_back(sc[v]);} g.beg.push_back(g.n);g.cyc.push_back(L_);g.sym.push_back(sy);
      int vd=0; if(L_){int D=0,S=0,F=0;for(int o:sy){D+=o&1;S+=o>>1&1;F+=o>>2;} if(!F)vd=1;else if(F==L_){ if(L_!=2||D!=1){printf("  !! сплошной не через один: D=%d S=%d период %d\n",D,S,L_);return false;} vd=2; } else { if(D!=S){printf("  !! D != S в узоре\n");return false;} for(int i=0;i<3;i++)if(md[i]%L_==0)vd=3+i; if(!vd){printf("  !! период %d чужой\n",L_);return false;} } } g.vid.push_back(vd); }
  // дуги
  for(int x=x0;x<=b;x++)for(auto&p:L[x]){auto&v=ini[{x,p.first}];for(int c=0;c<NC;c++)if(v[c]>=0){ g.ap.push_back(g.ar.size()); for(int o=0;o<8;o++){U k2;int ds;if(!shag0(x,p.first,o,k2,ds))continue;int l=Cl[c]+cena(o),s=Cs[c]+ds;if(l>lm||l+s>sm||s>5)continue;int t;if(x<b){auto q2=ini.find({x+1,k2});t=q2==ini.end()?-1:q2->second[cod[l][s]];}else{t=id((u)k2,cod[l][s]);if(t>=0)t=nn[t];}if(t>=0)g.ar.push_back({t,(unsigned char)o});}}}
  VI ob(N);for(int i=0;i<N;i++)ob[nn[i]-g.n0]=i; for(int j=0;j<N;j++){int v=ob[j];g.ap.push_back(g.ar.size());int c=sc[v];for(int o=0;o<8;o++){u s2;if(!hod(sst[v],o,s2))continue;int l=Cl[c]+cena(o);if(l>lm||l+Cs[c]>sm)continue;int w=id(s2,cod[l][Cs[c]]);if(w>=0){ if(cmp[w]==cmp[v]&&!cena(o))continue; /* ход внутри цикла хранится в sym */ if(nn[w]<=j+g.n0){puts("!! порядок");exit(1);} g.ar.push_back({nn[w],(unsigned char)o});}} for(int o=0;o<8;o++){int cl,ce;if(konec(sst[v],o,cl,ce)&&Cl[c]+cl<=lm&&Cl[c]+Cs[c]+cl+ce<=sm)g.kon.push_back({j+g.n0,MR?0:o});}} g.ap.push_back(g.ar.size());
  // сплошные куски: сколько свободных до начала нынешнего сплошного ряда (gl) и после его конца (gr), с обрезкой на 26
  int C=g.cyc.size(); g.lim.assign(C,-1); g.sred.assign(C,0); if(G==1&&!ML&&!MR){ vector<signed char> f(g.n,-1),h(g.n,-1); VI gl(C,-1),gr(C,-1); auto mx=[](signed char&x,int y){if(y>x)x=min(y,26);};
      for(int i:g.nach){f[i]=0;h[i]=0;} auto idt=[&](int i){for(u t=g.ap[i];t<g.ap[i+1];t++){int e=g.ar[t].o>>2,w=g.ar[t].to;mx(f[w],f[i]+e);mx(h[w],e?h[i]:f[i]);}};
      for(int i=0;i<g.n0;i++)if(f[i]>=0)idt(i);
      auto posle=[&](int v,int&F,int&H){ if(v==1)H=max(H,F); else if(v>=3)F=H=26; else if(v==2)F=max(F,H>=26?26:min(26,H+20+4*H)); };
      for(int c=0;c<C;c++){ if(g.cyc[c]){int F=-1,H=-1;for(int i=g.beg[c];i<g.beg[c+1];i++){F=max<int>(F,f[i]);H=max<int>(H,h[i]);} if(F<0)continue; gl[c]=H; posle(g.vid[c],F,H); for(int i=g.beg[c];i<g.beg[c+1];i++){f[i]=F;h[i]=H;}} for(int i=g.beg[c];i<g.beg[c+1];i++)if(f[i]>=0)idt(i); }
      fill(f.begin(),f.end(),-1);fill(h.begin(),h.end(),-1); for(auto&k:g.kon){f[k.first]=1;h[k.first]=0;}
      for(int c=C-1;c>=0;c--){ for(int i=g.beg[c];i<g.beg[c+1];i++)for(u t=g.ap[i];t<g.ap[i+1];t++){int e=g.ar[t].o>>2,w=g.ar[t].to;if(f[w]<0)continue;mx(f[i],f[w]+e);mx(h[i],e?h[w]:f[w]);} if(g.cyc[c]){int F=-1,H=-1;for(int i=g.beg[c];i<g.beg[c+1];i++){F=max<int>(F,f[i]);H=max<int>(H,h[i]);}gr[c]=H;posle(g.vid[c],F,H);for(int i=g.beg[c];i<g.beg[c+1];i++){f[i]=F;h[i]=H;}} }
      for(int c=0;c<C;c++)if(g.vid[c]==2){int m=min(gl[c],gr[c]); if(m>=26)g.sred[c]=1; else g.lim[c]=20+4*max(m,0);} }
  else for(int c=0;c<C;c++)if(g.vid[c]==2)g.sred[c]=1;
  return true; }
// тип пути: F маска семейств, sp чётность столбцов с разностями в серединном сплошном (0 нет, 1 чётные, 2 нечётные, 3 обе)
struct Met{int c,o;}; // цикл и сдвиг: столбец = место + o по модулю L* = НОД(L, M)
int chSpl(int c,int o){ int p=(g.sym[c][0]&1)?0:1; return ((p+o)&1)?2:1; }
void masks(int c,int o,int m,u&D,u&S){ int L=g.cyc[c]; for(int i=0;i<L;i++)for(int x=(i+o)%L;x<m;x+=L){ if(g.sym[c][i]&1)D|=1u<<x; if(g.sym[c][i]>>1&1)S|=1u<<x; } }
bool metka(int c){ return g.vid[c]>=3||(g.vid[c]==2&&g.sred[c]); }
// все (тип, UD, US) для семейства f
set<array<int,4>> obed(int f){ int m=md[f],M=m%2?2*m:m,C=g.cyc.size(); u vse=(M==32)?~0u:(1u<<M)-1; auto rot=[&](u x){return ((x<<1)|(x>>(M-1)))&vse;};
  vector<u> w(g.n); vector<char> konU(g.n,0); for(auto&k:g.kon)konU[k.first]=1;
  auto volna=[&](int c0,set<pair<int,int>>&out,bool&kon){ kon=false; if(c0<0){ fill(w.begin(),w.end(),0); for(int i:g.nach)w[i]=1u<<(g.xs[i]%M); for(int i=0;i<g.n0;i++)if(w[i]){u r=rot(w[i]);for(u t=g.ap[i];t<g.ap[i+1];t++)w[g.ar[t].to]|=r;} } else { fill(w.begin()+g.beg[c0],w.end(),0); int L=g.cyc[c0],q=__gcd(L,M); for(int p=0;p<L;p++)for(int r=0;r<M;r++)if((r-p+L*M)%q==0)w[g.beg[c0]+p]|=1u<<r; }
    for(int c=max(c0,0);c<C;c++){ int B=g.beg[c],L=g.cyc[c]; if(L){ bool est=false;for(int p=0;p<L;p++)est|=w[B+p]!=0; if(!est)continue; if(metka(c)&&c!=c0){ int q=__gcd(L,M); for(int p=0;p<L;p++)for(u t=w[B+p];t;t&=t-1)out.insert({c,((__builtin_ctz(t)-p)%q+q)%q}); for(int p=0;p<L;p++)w[B+p]=0; continue; } if(c!=c0){bool iz=true;while(iz){iz=false;for(int p=0;p<L;p++){u y=rot(w[B+p]);u&h=w[B+(p+1)%L];if(y&~h){h|=y;iz=true;}}}} }
      for(int i=B;i<g.beg[c+1];i++)if(w[i]){ if(konU[i])kon=true; u r=rot(w[i]);for(u t=g.ap[i];t<g.ap[i+1];t++)w[g.ar[t].to]|=r; } } };
  vector<int> et(C,0); vector<set<pair<int,int>>> sl(C); vector<char> kn(C,0); set<pair<int,int>> s0; bool k0; volna(-1,s0,k0);
  set<array<int,4>> otv; if(k0)otv.insert({0,0,0,0}); typedef array<int,6> T; set<T> vis; vector<T> st; auto dob=[&](int c,int o,int F,int sp,int D,int S){ int q=__gcd(g.cyc[c],M); o=((o%q)+q)%q; if(g.vid[c]==2)sp|=chSpl(c,o); else {F|=1<<(g.vid[c]-3); if(g.vid[c]==3+f){u d=D,s=S;masks(c,o,m,d,s);D=d;S=s;}} T t={c,o,F,sp,D,S}; if(vis.insert(t).second)st.push_back(t); };
  for(auto&z:s0)dob(z.first,z.second,0,0,0,0); while(!st.empty()){T t=st.back();st.pop_back();int c=t[0]; if(!et[c]){bool k;volna(c,sl[c],k);kn[c]=k;et[c]=1;} if(kn[c])otv.insert({t[2],t[3],t[4],t[5]}); for(auto&z:sl[c])dob(z.first,z.second+t[1],t[2],t[3],t[4],t[5]);}
  return otv; }
// наибольший вес пути данного типа; W[вид дуги][ход][место]: вид 0 вне узоров, 1 свой узор, 2 чужой
const int NEG=-1000000000,INF=1000000000,POL=NEG/2; vector<int> val;
int omega(int M,int F,int sp,int f,u UD,u US,const vector<int>&W){ int C=g.cyc.size(); val.assign((size_t)g.n*M,NEG); auto w=[&](int k,int o,int r){return W[(k*8+o)*M+r];}; for(int i:g.nach)val[(size_t)i*M+g.xs[i]%M]=0;
  for(int i=0;i<g.n0;i++){int r=g.xs[i]%M;int t=val[(size_t)i*M+r];if(t<POL)continue;for(u j=g.ap[i];j<g.ap[i+1];j++){int&h=val[(size_t)g.ar[j].to*M+(r+1)%M];h=max(h,t+w(0,g.ar[j].o,r));}}
  int m=f>=0?md[f]:1; vector<int> cu,nx,lu; for(int c=0;c<C;c++){ int B=g.beg[c],L=g.cyc[c]; int*p0=&val[(size_t)B*M]; if(L){ bool est=false; int vd=g.vid[c];
        for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(p0[p*M+r]>POL){ bool mo=true; if(vd==2&&g.sred[c])mo=sp&&(chSpl(c,((r-p)%2+2)%2)==sp); else if(vd>=3){ if(!(F>>(vd-3)&1))mo=false; else if(vd==3+f){u D=0,S=0;masks(c,((r-p)%L+L)%L,m,D,S);mo=!(D&~UD)&&!(S&~US);} } if(!mo)p0[p*M+r]=NEG; else est=true; } if(!est)continue;
        if(vd==2&&!g.sred[c]){ cu.assign(p0,p0+L*M);lu=cu; for(int i=0;i<g.lim[c];i++){nx.assign(L*M,NEG);for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(cu[p*M+r]>POL)nx[((p+1)%L)*M+(r+1)%M]=max(nx[((p+1)%L)*M+(r+1)%M],cu[p*M+r]+w(0,g.sym[c][p],r));cu=nx;for(int j=0;j<L*M;j++)lu[j]=max(lu[j],cu[j]);} copy(lu.begin(),lu.end(),p0); }
        else { int k=vd==3+f?1:2; int kr=L/__gcd(L,M)*M; bool iz=true; for(int i=0;i<=2*kr+2&&iz;i++){ iz=false; for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(p0[p*M+r]>POL){int y=p0[p*M+r]+w(k,g.sym[c][p],r);int&h=p0[((p+1)%L)*M+(r+1)%M];if(y>h){h=y;iz=true;}} } if(iz)return INF; } }
    for(int i=B;i<g.beg[c+1];i++){const int*__restrict s=&val[(size_t)i*M];int mx=NEG;for(int r=0;r<M;r++)mx=max(mx,s[r]);if(mx<POL)continue;for(u j=g.ap[i];j<g.ap[i+1];j++){int*__restrict h=&val[(size_t)g.ar[j].to*M];const int*ww=&W[g.ar[j].o*M];for(int r=0;r<M-1;r++){int y=s[r]+ww[r];h[r+1]=h[r+1]>y?h[r+1]:y;}int y=s[M-1]+ww[M-1];if(y>h[0])h[0]=y;}} }
  int best=NEG; for(auto&k:g.kon)for(int r=0;r<M;r++){int t=val[(size_t)k.first*M+r];if(t>POL)best=max(best,t+w(0,k.second,r));} return best; }
int omega2(int,int,int,int,u,u,const vector<int>&,const vector<int>&);
double EE(int m,u VD,u VS){ double e=(__builtin_popcount(VD)+__builtin_popcount(VS))*E1[m*G]; if(m%2==0){u c=0,n=0;for(int i=0;i<m;i++)(i&1?n:c)|=1u<<i; if((VD==n&&VS==c)||(VD==c&&VS==n))e=min(e,G==1?17.0:2*E1[2*G]);} return e; }
int main(int ac,char**av){ tablE(); auto env=[](const char*s,int d){return getenv(s)?atoi(getenv(s)):d;}; G=env("GG",1);ML=env("ML",0);MR=env("MR",0);verb=env("VERB",0); const int BEZ35=env("BEZ35",99); /* лемму 35 не считать при m не меньше этого, если годится лемма 34 */ lm=atoi(av[1]);sm=atoi(av[2]); const double de=(G-1)*(2+2.0/G);
  for(int ai=3;ai<ac;ai++){ sscanf(av[ai],"%d,%d",&a,&b); auto t0=clock(); md[0]=a;md[1]=b-a;md[2]=b; chet=-1;for(int i=0;i<3;i++)if(md[i]%2==0)chet=i; printf("0,%d,%d (%d,%d)%s: ",a,b,lm,sm,G>1?(" g="+to_string(G)+" ML="+to_string(ML)+" MR="+to_string(MR)).c_str():"");fflush(stdout); if(!postr())continue;
    int ns=0;for(char c:g.sred)ns+=c; bool zap=true; string pr; double hS=0,hO=0; 
    map<pair<int,int>,vector<pair<u,u>>> ob[3]; set<pair<int,int>> tip[3]; for(int f=0;f<3;f++){ auto z=obed(f); for(auto&t:z)tip[f].insert({t[0],t[1]}); for(auto&t:z){ bool nb=true; for(auto&y:z)if(y!=t&&y[0]==t[0]&&y[1]==t[1]&&(y[2]&t[2])==t[2]&&(y[3]&t[3])==t[3]){nb=false;break;} if(nb)ob[f][{t[0],t[1]}].push_back({(u)t[2],(u)t[3]}); } } if(tip[0]!=tip[1]||tip[1]!=tip[2]){puts("!! типы по разным модулям не совпали");exit(1);} if(tip[0].empty()){puts("путей нет совсем");continue;}
    double need=2.0*K0/G-de; for(auto&t:tip[0]){ int F=t.first,sp=t.second; if(sp==3){zap=false;pr+=" [обе чётности сплошных]";continue;} double sum=0; string op;
      for(int f=0;f<3;f++)if((F>>f&1)&&!(sp&&f==chet)){ int m=md[f],M=sp&&m%2?2*m:m; double hu=0; for(auto&U_:ob[f][t]){ u vs=(1u<<m)-1,VD=vs&~U_.first,VS=vs&~U_.second,VF=VD&VS; double lu=1e9; 
            if(VF){int v=__builtin_popcount(VF),q=m-v; vector<int> W(3*8*M,0);for(int o=4;o<8;o++)for(int r=0;r<M;r++){int z=(VF>>(r%m)&1)?m:0;W[o*M+r]=z;W[(8+o)*M+r]=z;W[(16+o)*M+r]=z-v;} int w=omega(M,F,sp,f,U_.first,U_.second,W); if(w<POL){puts("!! нет пути");exit(1);} if(w<INF)lu=min(lu,(double)m/v*(q*(de/m+2+2.0/(m*G))+(double)w/m)); else pr+=" [INF34]";}
            if((VD|VS)&&m*G<=24&&(m*G<=13||G>1)&&(!VF||m<BEZ35)){int v=__builtin_popcount(VD)+__builtin_popcount(VS); vector<int> W(3*8*M,0);for(int o=0;o<8;o++)for(int r=0;r<M;r++){int z=2*m*(((o&1)&&(VD>>(r%m)&1))+((o>>1&1)&&(VS>>(r%m)&1)));W[o*M+r]=z;W[(8+o)*M+r]=z;W[(16+o)*M+r]=z-((o>>2)?v:0);} int w=omega(M,F,sp,f,U_.first,U_.second,W); if(w<POL){puts("!! нет пути");exit(1);} if(w<INF)lu=min(lu,2+2.0/G+2.0*m/v*(EE(m,VD,VS)+(double)w/(2*m))); else pr+=" [INF35]";}
            hu=max(hu,lu);} sum+=hu; op+=" C"+to_string(m)+"="+to_string((int)hu); }
      if(!sp){ if(!F){vector<int> W(3*8,0);for(int o=4;o<8;o++)W[o]=W[8+o]=W[16+o]=1;sum=omega(1,0,0,-1,0,0,W);} hS=max(hS,sum/need*1174); if(!(sum<need)){zap=false;pr+=" [свободных]";} if(verb)printf("\n   F=%d без сплошных: %.1f%s",F,sum,op.c_str()); }
      else { int m=md[chet]; u ch=0,ne=0;for(int i=0;i<m;i++)(i&1?ne:ch)|=1u<<i; if(sp==2)swap(ch,ne); for(auto&U_:ob[chet][t]){ u VD=ne&~U_.first,VS=ch&~U_.second; int v=__builtin_popcount(VD)+__builtin_popcount(VS); if(!v){zap=false;pr+=" [нет видов]";continue;} vector<int> W(3*8*m,0); int M=m; for(int o=0;o<8;o++)for(int r=0;r<M;r++){int z=2*m*(((o&1)&&(VD>>r&1))+((o>>1&1)&&(VS>>r&1)));W[o*M+r]=z;W[(8+o)*M+r]=z;W[(16+o)*M+r]=z;} 
            // за свободный столбец нечётного семейства вычитается v; серединный сплошной в эти виды ничего не ставит, у него вычитания нет (omega2)
            vector<int> W2=W; for(int o=4;o<8;o++)for(int r=0;r<M;r++)W2[(16+o)*M+r]-=v;
            int w=omega2(M,F,sp,chet,U_.first,U_.second,W2,W);
            if(w<POL){puts("!! нет пути");exit(1);} double ver=w>=INF?1e9:(double)w/(2*m)+(double)v/(2*m)*sum, niz=(double)v*K0/(m*G)-EE(m,VD,VS); if(niz<=0){zap=false;pr+=" [низ<0]";} hO=max(hO,ver/niz); if(!(ver<niz)){zap=false;pr+=" [сплошной]";} if(verb)printf("\n   F=%d сплошной %d: верх %.1f низ %.1f%s",F,sp,ver,niz,op.c_str()); } } }
    printf("%s %s; свободных %.0f из 1174, сплошной %s; узлов %d, типов %zu, %.1f с%s\n",verb?"\n ":"",zap?"ЗАПРЕЩЕНО":"НЕ закрыто",hS,hO>0?to_string(hO).substr(0,4).c_str():"нет",g.n,tip[0].size(),(clock()-t0)/1e6,pr.substr(0,200).c_str()); fflush(stdout); } }
// как omega, но у серединного сплошного веса из Wspl
int omega2(int M,int F,int sp,int f,u UD,u US,const vector<int>&W,const vector<int>&Wspl){ int C=g.cyc.size(); val.assign((size_t)g.n*M,NEG); for(int i:g.nach)val[(size_t)i*M+g.xs[i]%M]=0; auto w=[&](int k,int o,int r){return W[(k*8+o)*M+r];};
  for(int i=0;i<g.n0;i++){int r=g.xs[i]%M;int t=val[(size_t)i*M+r];if(t<POL)continue;for(u j=g.ap[i];j<g.ap[i+1];j++){int&h=val[(size_t)g.ar[j].to*M+(r+1)%M];h=max(h,t+w(0,g.ar[j].o,r));}}
  int m=md[f]; vector<int> cu,nx,lu; for(int c=0;c<C;c++){ int B=g.beg[c],L=g.cyc[c]; int*p0=&val[(size_t)B*M]; if(L){ bool est=false; int vd=g.vid[c]; for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(p0[p*M+r]>POL){ bool mo=true; if(vd==2&&g.sred[c])mo=chSpl(c,((r-p)%2+2)%2)==sp; else if(vd>=3){ if(!(F>>(vd-3)&1))mo=false; else if(vd==3+f){u D=0,S=0;masks(c,((r-p)%L+L)%L,m,D,S);mo=!(D&~UD)&&!(S&~US);} } if(!mo)p0[p*M+r]=NEG; else est=true; } if(!est)continue;
        if(vd==2&&!g.sred[c]){ cu.assign(p0,p0+L*M);lu=cu; for(int i=0;i<g.lim[c];i++){nx.assign(L*M,NEG);for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(cu[p*M+r]>POL)nx[((p+1)%L)*M+(r+1)%M]=max(nx[((p+1)%L)*M+(r+1)%M],cu[p*M+r]+w(0,g.sym[c][p],r));cu=nx;for(int j=0;j<L*M;j++)lu[j]=max(lu[j],cu[j]);} copy(lu.begin(),lu.end(),p0); }
        else { const vector<int>&WW=vd==2?Wspl:W; int k=vd==3+f?1:2; int kr=L/__gcd(L,M)*M; bool iz=true; for(int i=0;i<=2*kr+2&&iz;i++){ iz=false; for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(p0[p*M+r]>POL){int y=p0[p*M+r]+WW[(k*8+g.sym[c][p])*M+r];int&h=p0[((p+1)%L)*M+(r+1)%M];if(y>h){h=y;iz=true;}} } if(iz)return INF; } }
    for(int i=B;i<g.beg[c+1];i++){const int*__restrict s=&val[(size_t)i*M];int mx=NEG;for(int r=0;r<M;r++)mx=max(mx,s[r]);if(mx<POL)continue;for(u j=g.ap[i];j<g.ap[i+1];j++){int*__restrict h=&val[(size_t)g.ar[j].to*M];const int*ww=&W[g.ar[j].o*M];for(int r=0;r<M-1;r++){int y=s[r]+ww[r];h[r+1]=h[r+1]>y?h[r+1]:y;}int y=s[M-1]+ww[M-1];if(y>h[0])h[0]=y;}} }
  int best=NEG; for(auto&k:g.kon)for(int r=0;r<M;r++){int t=val[(size_t)k.first*M+r];if(t>POL)best=max(best,t+w(0,k.second,r));} return best; }

// Рецензент 7. Запрет начала {0,a,b} при всех k >= 587. Оценки: точный наибольший вес пути по парам (узел, место по модулю M).
// Запуск: ./zapret7 lm sm a,b ...   PORCHA=1|2|3, E_FILE=файл со строками "m maskaD maskaS E" (совместные ошибки), VERB=1
#include "avt7.h"
const int INF=1000000000, NEG=-INF; const int K0=587;
static double Eodin[14]={0,0,16.0,32.2,21.5,16.9,28.4,23.0,25.8,29.0,28.8,1e9,34.2,1e9}; // ITOG5, E(m) на один класс; 11 и 13 добавляются из файла
map<tuple<int,int,int>,double> Efile; int verb=0,porcha=0;
enum{PUST=0,SPL=1,S0=2,S1=3,S2=4,VNE=5}; // вид дуги: пустой цикл, сплошной в середине, семейства a, d, b, вне
struct Prog{
  Avt A; int mod[3]; int chet; vector<int> vid; vector<vector<int>> gL,gR; vector<vector<int>> lims; // lims[c][код]: -1 середина, иначе предел
  vector<vector<int>> kodl; // коды по l
  void start(int a,int b,int lm,int sm){ A.porcha=porcha; A.postroit(a,b,lm,sm); mod[0]=a;mod[1]=b-a;mod[2]=b; for(int i=0;i<3;i++)for(int j=0;j<i;j++)if(__gcd(mod[i],mod[j])!=1){puts("не взаимно просты");exit(4);}
    chet=-1;for(int i=0;i<3;i++)if(mod[i]%2==0)chet=i;
    vid.assign(A.scc.size(),-1); for(size_t c=0;c<A.scc.size();c++)if(int L=A.cyc[c]){int D=0,P=0,F=0;for(int u:A.scc[c]){auto&d=A.g[u][A.nxt[u]];D+=d.q;P+=d.r;F+=d.e;}
      if(F!=D+P){puts("!! F");exit(4);} if(!F)vid[c]=PUST;else if(L==2&&D==1&&P==1)vid[c]=SPL;else{ if(D!=P){puts("!! D != P");exit(4);} for(int i=0;i<3;i++)if(mod[i]%L==0)vid[c]=S0+i; if(vid[c]<0||L<2){printf("!! неизвестный цикл %s\n",A.risunok(c).c_str());exit(4);}}}
    kodl.resize(lm+1);for(int k=0;k<A.K;k++)kodl[A.kl[k]].push_back(k); kuski(); razvernut();}
  // наибольшее число свободных до/после узла; сплошной кусок короче правила net_kuska
  void kuski(){ int K=A.K,n=A.n; vector<int> L((size_t)n*K,NEG),R((size_t)n*K,NEG); gL.assign(A.scc.size(),vector<int>(K,NEG));gR=gL; auto pl=[](int a,int b){return a>=100000?100000:min(100000,a+b);};
    auto per=[&](int u){for(auto&d:A.g[u])for(int k=0;k<K;k++)if(L[(size_t)u*K+k]>=0){int l=A.kl[k]+d.cl,s=A.ks[k]+d.cs;if(l>A.lm||l+s>A.sm)continue;int&t=L[(size_t)d.to*K+A.kod[l][s]];t=max(t,pl(L[(size_t)u*K+k],d.e));}};
    auto per_k=[&](int u,int k){for(auto&d:A.g[u])if(L[(size_t)u*K+k]>=0){if(A.comp[u]==A.comp[d.to]&&d.cl==0)continue;int l=A.kl[k]+d.cl,s=A.ks[k]+d.cs;if(l>A.lm||l+s>A.sm)continue;int&t=L[(size_t)d.to*K+A.kod[l][s]];t=max(t,pl(L[(size_t)u*K+k],d.e));}};
    for(int u=0;u<A.nst;u++){if(A.xs[u]==0)for(int k=0;k<K;k++)if(A.fw[u]>>k&1)L[(size_t)u*K+k]=0;per(u);}
    auto posle=[&](int g,int v){ if(g<0)return g; if(v==PUST)return g; if(v==SPL){if(porcha==2)return 100000;return g<=25?g+20+4*g:100000;} return 100000;};
    for(int l=0;l<=A.lm;l++)for(int c:A.order)for(int k:kodl[l]){ if(A.cyc[c]){int g=NEG;for(int u:A.scc[c])g=max(g,L[(size_t)u*K+k]);gL[c][k]=g;int p=posle(g,vid[c]);for(int u:A.scc[c])L[(size_t)u*K+k]=p;} for(int u:A.scc[c])per_k(u,k);}
    // справа: R[u][k] наибольшее число свободных начиная с узла u, если уже израсходовано k
    for(int l=A.lm;l>=0;l--)for(int t=(int)A.order.size()-1;t>=0;t--){int c=A.order[t];for(int k:kodl[l]){ int g=NEG; for(int u:A.scc[c]){int&x=R[(size_t)u*K+k]; for(auto&d:A.kon[u]){int l2=l+d.cl,s2=A.ks[k]+d.cs;if(l2<=A.lm&&l2+s2<=A.sm)x=max(x,1);} for(auto&d:A.g[u]){ if(A.comp[d.to]==c&&!d.cl)continue; int l2=l+d.cl;if(l2>A.lm||l2+A.ks[k]>A.sm)continue;int v=R[(size_t)d.to*K+A.kod[l2][A.ks[k]]];if(v>=0)x=max(x,pl(v,d.e));} g=max(g,x);}
        if(A.cyc[c]){gR[c][k]=g;int p=posle(g,vid[c]);for(int u:A.scc[c])R[(size_t)u*K+k]=p;}}}
    lims.assign(A.scc.size(),vector<int>(K,-1)); for(size_t c=0;c<A.scc.size();c++)if(A.cyc[c]&&vid[c]==SPL)for(int k=0;k<K;k++){int g=min(gL[c][k],gR[c][k]); if(g<0)lims[c][k]=0; else if(g<=25&&porcha!=2)lims[c][k]=20+4*g;}
  }
  // Какие циклы разрешены
  struct Razr{int F=7; int spl=0; /*маска чётностей разностей сплошного в середине*/ int fam=-1; int UD=0,US=0; bool anyspl=false;};
  bool mozhno(const Razr&z,int c,int p,int res,int M,int k){ int v=vid[c]; if(v==PUST)return true; int L=A.cyc[c];
    if(v==SPL){ if(lims[c][k]>=0)return true; if(z.anyspl)return true; if(!z.spl)return false; /* чётность места, где разность */ int pd=A.g[A.scc[c][0]][A.nxt[A.scc[c][0]]].q?0:1; int o=((res-p+pd)%2+2)%2; return z.spl>>o&1;}
    int f=v-S0; if(!(z.F>>f&1))return false; if(f!=z.fam)return true; int m=mod[f]; // все места узора по модулю m
    int o=((res-p)%L+L)%L; for(int i=0;i<L;i++){auto&d=A.g[A.scc[c][i]][A.nxt[A.scc[c][i]]]; if(d.q||d.r)for(int x=(i+o)%L;x<m;x+=L)if(!((d.q?z.UD:z.US)>>x&1))return false;} return true;}
  // --- развёрнутый граф
  struct Blok{int pr,L,c,k;}; vector<Blok> bl; vector<vector<int>> blok_ck; int N=0,Ns=0; vector<u32> ap; struct D2{int to;unsigned char w;}; vector<D2> du; vector<unsigned char> cw; vector<int> xN,nachN; vector<pair<int,unsigned char>> konN; 
  void razvernut(){ int K=A.K,n=A.n; vector<u32> ziv(n); vector<int> off(n+1,0); auto jiv=[&](int u,int k){return A.sdv(A.bw[u],A.kl[k],A.ks[k])!=0;};
    for(int u=0;u<n;u++){u32 m=0;for(int k=0;k<K;k++)if((A.fw[u]>>k&1)&&jiv(u,k))m|=1u<<k;ziv[u]=m;off[u+1]=off[u]+__builtin_popcount(m);}
    // в цикле живость по кругу одинакова (ходы бесплатны)
    N=off[n]; vector<int> nom(N,-1); auto ix=[&](int u,int k){return off[u]+__builtin_popcount(ziv[u]&((1u<<k)-1));}; vector<pair<int,int>> ob; 
    for(int u=0;u<A.nst;u++)for(int k=0;k<K;k++)if(ziv[u]>>k&1){nom[ix(u,k)]=ob.size();ob.push_back({u,k});xN.push_back(A.xs[u]);if(A.xs[u]==0)nachN.push_back(ob.size()-1);} Ns=ob.size();
    blok_ck.assign(A.scc.size(),vector<int>(K,-1));
    for(int l=0;l<=A.lm;l++)for(int c:A.order)for(int k:kodl[l]){auto&C=A.scc[c];int z=0;for(int u:C)z+=ziv[u]>>k&1; if(!z)continue; if(z!=(int)C.size()){puts("!! живость по кругу");exit(5);} blok_ck[c][k]=bl.size();bl.push_back({(int)ob.size(),A.cyc[c],c,k});for(int u:C){nom[ix(u,k)]=ob.size();ob.push_back({u,k});}}
    ap.assign(N+1,0);cw.assign(N,0); for(int i=0;i<N;i++){auto[u,k]=ob[i];ap[i]=du.size(); for(size_t j=0;j<A.g[u].size();j++){auto&d=A.g[u][j];unsigned char w=d.q|d.r<<1|d.e<<2; if(u>=A.nst&&A.cyc[A.comp[u]]&&(int)j==A.nxt[u]){cw[i]=w;continue;} int l=A.kl[k]+d.cl,s=A.ks[k]+d.cs;if(l>A.lm||l+s>A.sm)continue;int k2=A.kod[l][s];if(!(ziv[d.to]>>k2&1))continue;int t=nom[ix(d.to,k2)];if(t<=i){puts("!! порядок");exit(5);}du.push_back({t,w});}
      for(auto&d:A.kon[u]){int l=A.kl[k]+d.cl,s=A.ks[k]+d.cs;if(l<=A.lm&&l+s<=A.sm)konN.push_back({i,(unsigned char)(d.q|d.r<<1|d.e<<2)});}} ap[N]=du.size(); }
  // наибольший вес. ves(вид, q, r, e, место по модулю M). INF, если есть прибыльный бесплатный цикл
  template<class V> int put(int M,const Razr&z,V ves){ const int MIN=NEG/2; vector<int> v((size_t)N*M,NEG); int best=NEG; vector<int> W(6*8*2*M); for(int vd=0;vd<6;vd++)for(int w=0;w<8;w++)for(int r=0;r<M;r++)W[(vd*8+w)*M+r]=ves(vd,w&1,w>>1&1,w>>2&1,r);
    const int*WV=&W[VNE*8*M]; for(int i:nachN)v[(size_t)i*M]=0;
    for(int i=0;i<Ns;i++){int r=xN[i]%M,t=v[(size_t)i*M+r];if(t<MIN)continue;int r2=r+1==M?0:r+1;for(u32 j=ap[i];j<ap[i+1];j++){int&h=v[(size_t)du[j].to*M+r2];h=max(h,t+WV[du[j].w*M+r]);}}
    vector<int> cur,nx,bs;
    for(auto&B:bl){int L=B.L,c=B.c,k=B.k,sz=L?L:1; int*p0=&v[(size_t)B.pr*M];
      if(L){ bool est=false;for(int p=0;p<L;p++)for(int r=0;r<M;r++){int&t=p0[p*M+r];if(t>MIN){if(!mozhno(z,c,p,r,M,k))t=NEG;else est=true;}else t=NEG;} if(!est)continue;
        int lim=vid[c]==SPL?lims[c][k]:-1;
        if(lim<0){int vd=vid[c],kr=L*M/__gcd(L,M);for(int r0=0;r0<M;r0++){int p=0,r=r0;for(int i=0;i<3*kr;i++){int p2=p+1==L?0:p+1,r2=r+1==M?0:r+1,t=p0[p*M+r];if(t>MIN){int y=t+W[(vd*8+cw[B.pr+p])*M+r];int&h=p0[p2*M+r2];if(y>h){if(i>=2*kr)return INF;h=y;}}p=p2;r=r2;}}}
        else{cur.assign(p0,p0+L*M);bs=cur;for(int i=0;i<lim;i++){nx.assign(L*M,NEG);for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(cur[p*M+r]>MIN){int q=((p+1)%L)*M+(r+1)%M;nx[q]=max(nx[q],cur[p*M+r]+WV[cw[B.pr+p]*M+r]);}cur.swap(nx);for(int j=0;j<L*M;j++)bs[j]=max(bs[j],cur[j]);}copy(bs.begin(),bs.end(),p0);}}
      for(int p=0;p<sz;p++){const int*__restrict s=p0+p*M;int mx=NEG;for(int r=0;r<M;r++)mx=max(mx,s[r]);if(mx<MIN)continue;for(u32 j=ap[B.pr+p];j<ap[B.pr+p+1];j++){int*__restrict h=&v[(size_t)du[j].to*M];const int*w=WV+du[j].w*M;for(int r=0;r<M-1;r++){int y=s[r]+w[r];h[r+1]=h[r+1]>y?h[r+1]:y;}h[0]=max(h[0],s[M-1]+w[M-1]);}}}
    for(auto&x:konN)for(int r=0;r<M;r++){int t=v[(size_t)x.first*M+r];if(t>MIN)best=max(best,t+WV[x.second*M+r]);}
    return best;}
  // достижимые наборы признаков: биты 0-2 семейства, 3-4 чётность разностей сплошного куска в середине. Ответ: множество из 32 значений
  u32 nabory(){ int K=A.K,n=A.n,M=2; vector<u32> v((size_t)n*K*M,0); u32 kon=0; auto at=[&](int u,int r,int k)->u32&{return v[((size_t)u*M+r)*K+k];};
    auto dob=[](u32 s,int b){u32 o=0;for(u32 t=s;t;t&=t-1)o|=1u<<(__builtin_ctz(t)|b);return o;};
    for(int u=0;u<A.nst;u++){int x=A.xs[u]%2;for(int k=0;k<K;k++){if(A.xs[u]==0&&(A.fw[u]>>k&1))at(u,0,k)|=1;u32 w=at(u,x,k);if(w)for(auto&d:A.g[u]){int l=A.kl[k]+d.cl,s=A.ks[k]+d.cs;if(l<=A.lm&&l+s<=A.sm)at(d.to,1-x,A.kod[l][s])|=w;}}}
    for(int l=0;l<=A.lm;l++)for(int c:A.order)for(int k:kodl[l]){auto&C=A.scc[c];int L=A.cyc[c];
      if(L){for(int p=0;p<L;p++)for(int r=0;r<2;r++){u32&t=at(C[p],r,k);if(!t||vid[c]==PUST)continue; if(vid[c]>=S0)t=dob(t,1<<(vid[c]-S0));else if(lims[c][k]<0){int pd=A.g[C[0]][A.nxt[C[0]]].q?0:1;int o=((r-p+pd)%2+2)%2;t=dob(t,8<<o);}}
        for(int r0=0;r0<2;r0++){int p=0,r=r0;for(int i=0;i<4*L;i++){int p2=(p+1)%L,r2=1-r;at(C[p2],r2,k)|=at(C[p],r,k);p=p2;r=r2;}}}
      for(int u:C)for(int r=0;r<2;r++){u32 w=at(u,r,k);if(!w)continue;for(size_t i=0;i<A.g[u].size();i++){if(L&&(int)i==A.nxt[u])continue;auto&d=A.g[u][i];int l2=l+d.cl,s=A.ks[k];if(l2<=A.lm&&l2+s<=A.sm)at(d.to,1-r,A.kod[l2][s])|=w;}for(auto&d:A.kon[u]){int l2=l+d.cl,s=A.ks[k]+d.cs;if(l2<=A.lm&&l2+s<=A.sm)kon|=w;}}}
    return kon;}
  // наибольшие объединения классов семейства f на пути (с признаком: был ли сплошной кусок в середине). Ответ: маски UD | US<<m | был<<2m
  vector<u64> obed(int f,const Razr&z0){ int m=mod[f],K=A.K,n=A.n,M=z0.spl&&m%2?2*m:m; typedef u32 B; B vse=M==32?~0u:(1u<<M)-1; auto rot=[&](B x){return ((x<<1)|(x>>(M-1)))&vse;};
    vector<int> it; for(size_t c=0;c<A.scc.size();c++)if(A.cyc[c]&&(vid[c]==S0+f||(vid[c]==SPL&&z0.spl)))it.push_back(c);
    for(size_t c=0;c<A.scc.size();c++)if(A.cyc[c]&&vid[c]>=S0&&vid[c]!=S0+f&&(z0.F>>(vid[c]-S0)&1))it.push_back(c);
    map<int,int> ni;for(size_t i=0;i<it.size();i++)ni[it[i]]=i;
    // метка: (цикл, код, сдвиг o = res-p по модулю L*) ; L* = L для семейства, 2 для сплошного
    typedef array<int,3> T; 
    auto rasp=[&](vector<B>&v,int c0,int k0,bool from,set<T>&out){ // распространить маски мест; встретив меченый цикл, записать его и дальше не идти (кроме источника)
      if(!from){for(int i:nachN)v[i]=1;for(int i=0;i<Ns;i++)if(v[i]){B w=rot(v[i]);for(u32 j=ap[i];j<ap[i+1];j++)v[du[j].to]|=w;}}
      for(int bi=from?blok_ck[c0][k0]:0;bi<(int)bl.size();bi++){auto&Q=bl[bi];int L=Q.L,c=Q.c,k=Q.k,sz=L?L:1;B*w=&v[Q.pr];
        if(L){bool est=false;for(int p=0;p<L;p++)if(w[p]){est=true;break;}if(!est)continue;bool ist=from&&c==c0&&k==k0;
          for(int p=0;p<L;p++){B o=0;for(B t=w[p];t;t&=t-1){int r=__builtin_ctz(t);if(mozhno(z0,c,p,r,M,k))o|=1u<<r;}w[p]=o;}
          bool mech=ni.count(c)&&!(vid[c]==SPL&&lims[c][k]>=0);
          if(mech&&!ist){int Ls=__gcd(L,M);for(int p=0;p<L;p++){for(B t=w[p];t;t&=t-1){int r=__builtin_ctz(t);out.insert({c,k,((r-p)%Ls+Ls)%Ls});}w[p]=0;}continue;}
          bool iz=true;while(iz){iz=false;for(int p=0;p<L;p++){B&h=w[(p+1)%L];B y=h|rot(w[p]);if(y!=h){h=y;iz=true;}}}}
        for(int p=0;p<sz;p++)if(w[p]){B y=rot(w[p]);for(u32 j=ap[Q.pr+p];j<ap[Q.pr+p+1];j++)v[du[j].to]|=y;}}
    };
    set<T> nch;{vector<B> v(N,0);rasp(v,-1,0,false,nch);}
    map<T,vector<T>> per; 
    auto sled=[&](T t)->vector<T>&{auto q=per.find(t);if(q!=per.end())return q->second; vector<B> v(N,0);int c=t[0],L=A.cyc[c],Ls=__gcd(L,M);for(int p=0;p<L;p++)for(int r=0;r<M;r++)if(((r-p-t[2])%Ls+Ls)%Ls==0)v[bl[blok_ck[c][t[1]]].pr+p]|=1u<<r;set<T> o;rasp(v,c,t[1],true,o);return per[t]=vector<T>(o.begin(),o.end());};
    auto mask=[&](T t)->u64{int c=t[0],L=A.cyc[c];if(vid[c]==SPL)return 1ull<<(2*m);u64 o=1ull<<(2*m+1+vid[c]-S0);if(vid[c]!=S0+f)return o;for(int i=0;i<L;i++){auto&d=A.g[A.scc[c][i]][A.nxt[A.scc[c][i]]];if(d.q||d.r)for(int x=(i+t[2])%L;x<m;x+=L)o|=1ull<<(d.q?x:x+m);}return o;};
    set<pair<T,u64>> vis;vector<pair<T,u64>> st;set<u64> all;all.insert(0);for(auto&t:nch)st.push_back({t,mask(t)});
    while(!st.empty()){auto x=st.back();st.pop_back();if(!vis.insert(x).second)continue;all.insert(x.second);for(auto&t:sled(x.first))st.push_back({t,x.second|mask(t)});}
    vector<u64> o;u64 hv=((u64)z0.F<<1|(z0.spl?1:0))<<(2*m),hm=15ull<<(2*m);for(u64 x:all){if((x&hm)!=hv)continue;bool nb=true;for(u64 y:all)if((y&hm)==hv)if(y!=x&&(y&x)==x){nb=false;break;}if(nb)o.push_back(x);} return o;}
};
double Esov(int m,int VD,int VS){ int nd=__builtin_popcount(VD),ns=__builtin_popcount(VS); double e=1e9; auto it=Efile.find({m,VD,VS});if(it!=Efile.end())e=it->second; if(m<14&&Eodin[m]<1e8)e=min(e,(nd+ns)*Eodin[m]);
  if(m%2==0){int ch=0,nc=0;for(int i=0;i<m;i++)(i&1?nc:ch)|=1<<i; if((VD==nc&&VS==ch)||(VD==ch&&VS==nc))e=min(e,17.0);} return e;}
#ifndef BEZ_MAIN
int main(int ac,char**av){ if(getenv("PORCHA"))porcha=atoi(getenv("PORCHA")); if(getenv("VERB"))verb=atoi(getenv("VERB")); if(getenv("E_FILE")){ifstream f(getenv("E_FILE"));int m,d,s;double e;while(f>>m>>d>>s>>e)Efile[{m,d,s}]=e;}
  int lm=atoi(av[1]),sm=atoi(av[2]); int lish=porcha==3?1:0;
  for(int ai=3;ai<ac;ai++){int a,b;sscanf(av[ai],"%d,%d",&a,&b);auto t0=chrono::steady_clock::now(); Prog P;P.start(a,b,lm,sm);Avt&A=P.A;
    u32 nb=P.nabory(); vector<int> nab;for(int i=0;i<32;i++)if(nb>>i&1)nab.push_back(i); vector<int> mx;for(int x:nab){mx.push_back(x);}
    bool zapr=true; double hud=0; double hud0=0; string prich; int vne=0;
    for(int x:mx){int F=x&7,sp=x>>3; if(sp==3){zapr=false;prich+=" [обе чётности сплошного в середине]";continue;}
      Prog::Razr z;z.F=F;z.spl=sp; double sum=0;string op; map<int,double> Cm;
      auto odin=[&](int f,int vf_only)->double{ int m=P.mod[f];auto ob=P.obed(f,z);if(ob.empty()){puts("!! пустой набор объединений");exit(6);} double hm=0; for(u64 u:ob){int UD=u&((1<<m)-1),US=(u>>m)&((1<<m)-1),VF=((1<<m)-1)&~(UD|US),VD=((1<<m)-1)&~UD,VS=((1<<m)-1)&~US; Prog::Razr y=z;y.fam=f;y.UD=UD;y.US=US;int M=(sp&&m%2)?2*m:m; double best=1e9;
            if(VF){int v=__builtin_popcount(VF);int w=P.put(M,y,[&](int vd,int q,int r,int e,int res){int i=res%m;return (e&&(VF>>i&1)?m:0)-((e&&vd!=VNE&&vd!=S0+f)?v:0);}); if(w<INF)best=min(best,(double)m/v*((double)w/m+(m-v)*(2+2.0/m+lish)));}
            if((VD|VS)&&!(sp&&m%2==0)){int v=__builtin_popcount(VD)+__builtin_popcount(VS);double E=Esov(m,VD,VS);if(E<1e8){int w=P.put(M,y,[&](int vd,int q,int r,int e,int res){int i=res%m;return 2*m*((q&&(VD>>i&1))+(r&&(VS>>i&1)))-((e&&vd!=VNE&&vd!=S0+f)?v:0);}); if(w<INF)best=min(best,4+2.0*m/v*(E+(double)w/(2*m)));}
              else if(!VF)printf("   нужно E: %d %d %d\n",m,VD,VS);}
            if(verb>1)printf("     мод %d: UD %x US %x: %.1f\n",m,UD,US,best); hm=max(hm,best);} if(verb)printf("   F=%d сплошной=%d мод %d: наибольших объединений %zu, S+вне <= %.1f\n",F,sp,m,ob.size(),hm);return hm;};
      if(!sp){ if(!F){int w=P.put(1,z,[&](int vd,int q,int r,int e,int res){return e;});sum=w;} else for(int f=0;f<3;f++)if(F>>f&1)sum+=odin(f,0);
        if(verb)printf("   корзина F=%d без сплошного: свободных <= %.1f, нужно %d\n",F,sum,2*K0); hud0=max(hud0,sum); if(!(sum<2*K0)){zapr=false;prich+=" [F="+to_string(F)+" без сплошного]";} }
      else { int p=sp==1?0:1; // разности сплошного на чётности p
        for(int f=0;f<3;f++)if((F>>f&1)&&f!=P.chet)sum+=odin(f,0);
        int f=P.chet,m=P.mod[f]; int ch[2]={0,0};for(int i=0;i<m;i++)ch[i&1]|=1<<i; vector<u64> ob=P.obed(f,z); if(ob.empty()){puts("!! пустой набор объединений");exit(6);} 
        for(u64 u:ob){int UD=u&((1<<m)-1),US=(u>>m)&((1<<m)-1),VD=ch[1-p]&~UD,VS=ch[p]&~US;int v=__builtin_popcount(VD)+__builtin_popcount(VS); if(!v){zapr=false;prich+=" [нет свободных видов]";continue;} Prog::Razr y=z;y.fam=f;y.UD=UD;y.US=US;
          int w=P.put(m,y,[&](int vd,int q,int r,int e,int res){return 2*m*((q&&(VD>>res&1))+(r&&(VS>>res&1)))-((e&&vd>=S0&&vd<=S2&&vd!=S0+f)?v:0);}); double E=Esov(m,VD,VS); if(E>1e8)printf("   нужно E: %d %d %d\n",m,VD,VS);
          double verh=w>=INF?1e9:(double)w/(2*m)+v*sum/(2*m),niz=(double)v*K0/m-E; if(verb)printf("   корзина F=%d, сплошной %d, мод %d UD %x US %x: верх %.1f, низ %.1f\n",F,p,m,UD,US,verh,niz); hud=max(hud,verh/niz); if(!(verh<niz)){zapr=false;prich+=" [F="+to_string(F)+" сплошной]";}}}
    }
    double sek=chrono::duration<double>(chrono::steady_clock::now()-t0).count();
    printf("{0,%d,%d} (%d,%d): %s; без сплошного свободных <= %.0f из 1174, со сплошным верх/низ %.2f; живых %d, циклов",a,b,lm,sm,zapr?"ЗАПРЕЩЕНО":"НЕ ЗАПРЕЩЕНО",hud0,hud,A.n); int nc=0;for(int c:A.cyc)nc+=c>0;printf(" %d, %.0f с%s\n",nc,sek,prich.c_str());fflush(stdout);}
}
#endif

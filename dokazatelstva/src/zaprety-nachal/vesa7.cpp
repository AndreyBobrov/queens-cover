// Попытка контрпримера: строка с как можно большим числом свободных столбцов, где при некотором k' (2k' <= |A| <= 2k'+4) соблюдены
// все посылки Ф2, Ф3 (поодиночке и совместные из E7.txt) и net_kuska. Оценки от k не зависят, поэтому строка с |A| больше оценки их опровергает.
// Проверка строки по определению, без автомата. ./primer7 lm sm a,b секунд зерно
#define BEZ_MAIN
#include "zapret7.cpp"
int a,b,lm,sm; Prog PR; Avt&A=PR.A; struct Kl{char q,r,e;}; map<array<int,3>,double> EE; double Ed[14]={0,0,16.0,32.17,21.5,16.9,28.34,22.93,25.8,29.0,28.8,1e9,34.2,1e9}; bool bez_kuska=false; vector<int> ML;
struct Kus{int poz,L,t;}; // цикл: место, где вставлять периоды
struct Str{vector<Kl> v; vector<int> q0; vector<int> rk; vector<Kus> c;};
bool godna(const vector<int>&q0,const vector<Kl>&v,int&l,int&s){ int W=v.size()-1; auto q=[&](int z){return z<0?q0[-z]:z<=W?(int)v[z].q:0;}; vector<int> r(W+b+1,0);for(int i=0;i<=W;i++)r[i]=v[i].r; l=s=0; if(!v[0].e||!v[W].e)return false;
  for(int x=0;x<=W;x++)if(v[x].e)for(int y:{0,a,b})if(!q(x-y)&&!(x+y<=W+b&&r[x+y])){ if(x+y>W)r[x+y]=1;else return false;} 
  for(int x=0;x<=W;x++)l+=v[x].q+v[x].r-v[x].e; for(int y=1;y<=b;y++){int f=y==a||y==b;int p=q(-y)+r[y]-f,t=q(W-y)+r[W+y]-f;if(p<0||t<0)return false;s+=p+t;} return l<=lm&&l+s<=sm;}
double narush(const vector<Kl>&v,int&nA){ int W=v.size()-1; nA=0;for(auto&x:v)nA+=x.e; double lu=1e18; 
  double kv=0; if(!bez_kuska)for(int st=0;st<2;st++){int pr=0,i=0;while(i<=W){ if(!v[st?W-i:i].e){i++;continue;} int j=i;while(j<=W&&v[st?W-j:j].e)j++; if(pr<=25)kv+=max(0,j-i-(20+4*pr)); pr+=j-i;i=j;}}
  static int C[14][14],D[14][14],S[14][14]; for(int m:ML)for(int i=0;i<m;i++)C[m][i]=D[m][i]=S[m][i]=0; for(int m:ML)for(int x=0,i=0;x<=W;x++,i=i+1==m?0:i+1){C[m][i]+=v[x].e;D[m][i]+=v[x].q;S[m][i]+=v[x].r;}
  for(int k=max(0,(nA-4+1)/2);k<=nA/2;k++){double z=kv; for(int m:ML)for(int i=0;i<m;i++){z+=max(0.0,C[m][i]-(2.0*k/m+2+2.0/m)); if(Ed[m]<1e8)z+=max(0.0,(double)k/m-Ed[m]-D[m][i])+max(0.0,(double)k/m-Ed[m]-S[m][i]);}
    for(auto&p:EE){int m=p.first[0],d=p.first[1],s=p.first[2],c=0,n=0;for(int i=0;i<m;i++){if(d>>i&1)c+=D[m][i],n++;if(s>>i&1)c+=S[m][i],n++;}z+=max(0.0,(double)n*k/m-p.second-c);} lu=min(lu,z);} return lu;}
int main(int ac,char**av){lm=atoi(av[1]);sm=atoi(av[2]);sscanf(av[3],"%d,%d",&a,&b);double T=atof(av[4]);mt19937 g(atoi(av[5]));bez_kuska=getenv("BEZ")!=0;
  {ifstream f("E7.txt");int m,d,s;double e;while(f>>m>>d>>s>>e)if((m==a||m==b||m==b-a)&&m<=6)EE[{m,d,s}]=e;EE[{2,2,1}]=17;EE[{2,1,2}]=17;}
  {set<int> q={2,a,b-a,b};ML.assign(q.begin(),q.end());}
  PR.start(a,b,lm,sm); auto t0=chrono::steady_clock::now(); auto sek=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto sl=[&](int n){return (int)(g()%n);}; int best=0;double bestN=0;vector<Kl> bv;long long sk=0,hod=0; int luchnar=0;
  auto jiv=[&](int u,int k){return A.sdv(A.bw[u],A.kl[k],A.ks[k])!=0;};
  vector<int> ns;for(int u:A.nach)ns.push_back(u);
  int N=PR.N; vector<int> val(N),bk(N),bd(N),uN(N); { // узел развёрнутого графа -> состояние
    int i=0; for(int u=0;u<A.nst;u++)for(int k=0;k<A.K;k++)if((A.fw[u]>>k&1)&&jiv(u,k))uN[i++]=u; for(auto&B:PR.bl)for(int p=0;p<(B.L?B.L:1);p++)uN[B.pr+p]=A.scc[B.c][p]; }
  while(sek()<T){ // остов: лучший путь при случайных наградах за циклы и шуме на дугах
    fill(val.begin(),val.end(),-1000000000); u32 zer=g(); auto sh=[&](u32 x){x^=zer;x*=2654435761u;x^=x>>15;x*=2246822519u;x^=x>>13;return (int)(x%100);}; int ce=sl(60),ng=(sl(3)==0?3000:sl(2)?700:250);
    map<int,int> nag; for(size_t c=0;c<A.scc.size();c++)if(A.cyc[c]>1)nag[c]=sl(3)?-500:sl(ng);
    for(int i:PR.nachN){val[i]=sh(i);bk[i]=-1;}
    auto rel=[&](int i){for(u32 j=PR.ap[i];j<PR.ap[i+1];j++){int t=PR.du[j].to,y=val[i]+sh(j*7+3)-50+((PR.du[j].w>>2)?ce:0);if(y>val[t]){val[t]=y;bk[t]=i;bd[t]=PR.du[j].w;}}};
    for(int i=0;i<PR.Ns;i++)if(val[i]>-900000000)rel(i);
    vector<int> vhod(PR.bl.size(),-1),blN(N,-1); for(size_t q=0;q<PR.bl.size();q++){auto&B=PR.bl[q];int sz=B.L?B.L:1; for(int p=0;p<sz;p++)blN[B.pr+p]=q; if(B.L){int m=B.pr;for(int p=0;p<sz;p++)if(val[B.pr+p]>val[m])m=B.pr+p; if(val[m]<-900000000)continue; vhod[q]=m;int y=val[m]+(nag.count(B.c)?nag[B.c]:-100);for(int p=0;p<sz;p++)val[B.pr+p]=y;} for(int p=0;p<sz;p++)if(val[B.pr+p]>-900000000)rel(B.pr+p);}
    int bi=-1,bw=0,by=-1000000000;for(auto&x:PR.konN){int y=val[x.first]+sh(x.first*5+x.second);if(val[x.first]>-900000000&&y>by){by=y;bi=x.first;bw=x.second;}} if(bi<0)continue;
    // назад: список (узел, дуга в него), цикл проходится не меньше одного полного круга
    vector<Kl> v;vector<Kus> c; vector<Kl> ob; vector<pair<int,int>> ko; vector<int> ov; auto kl_=[&](int w){return Kl{(char)(w&1),(char)(w>>1&1),(char)(w>>2&1)};}; ob.push_back(kl_(bw));ov.push_back(VNE); int i=bi; int n0=-1;
    while(true){ int q=blN[i]; if(q>=0&&PR.bl[q].L){auto&B=PR.bl[q];int e=vhod[q]-B.pr,p=i-B.pr; int vi=PR.vid[B.c]==SPL&&PR.lims[B.c][B.k]>=0?VNE:PR.vid[B.c]; while(p!=e){p=(p+B.L-1)%B.L;ob.push_back(kl_(PR.cw[B.pr+p]));ov.push_back(vi);} if(B.L>1){for(int t=0;t<B.L;t++){p=(p+B.L-1)%B.L;ob.push_back(kl_(PR.cw[B.pr+p]));ov.push_back(vi);} ko.push_back({(int)ob.size(),B.L});} i=vhod[q];} if(bk[i]<0){n0=i;break;} ob.push_back(kl_(bd[i]));ov.push_back(VNE);i=bk[i];}
    v.assign(ob.rbegin(),ob.rend()); vector<int> vdv(ov.rbegin(),ov.rend()); for(auto it=ko.rbegin();it!=ko.rend();++it)c.push_back({(int)v.size()-it->first,it->second,0}); bool ok=(int)v.size()>b+1; int u0=uN[n0]; vector<int> q0(b+1,0);for(int y=1;y<=b;y++)q0[y]=A.key[u0]>>(y-1)&1;
    if(!ok||c.empty())continue; sk++; static map<string,pair<int,int>> ST; string nm;{for(auto&x:c){string r;for(int i=0;i<x.L;i++){auto&d=v[x.poz+i];r+=d.q?'D':d.r?'P':'.';}string m=r;for(int i=0;i<x.L;i++){rotate(r.begin(),r.begin()+1,r.end());m=min(m,r);}nm+=m+" ";}} struct Z{string n;int*m;~Z(){ST[n].first++;ST[n].second=max(ST[n].second,*m);}}; int mest=0; Z zz{nm,&mest}; if(sek()>T-0.5){static bool was=false;if(!was){was=true;for(auto&p:ST)fprintf(stderr,"%s: %d раз, лучшее %d\n",p.first.c_str(),p.second.first,p.second.second);}}
    // вид каждого столбца (по остову): vdN хранит вид дуги
    { int nc=c.size(); int f=sl(3),m=PR.mod[f]; static map<array<int,4>,int> kesh; static long long pr=0; static double zmin=1e18; static map<int,double> bliz;
      for(int pov=0;pov<20;pov++){ for(auto&x:c)x.t=sl(3)?sl(60):0; vector<Kl> w;vector<int> wd; int p=0; auto dob=[&](int l,int r){for(int i=l;i<r;i++){w.push_back(v[i]);wd.push_back(vdv[i]);}}; for(auto&x:c){dob(p,x.poz);for(int i=0;i<x.t;i++)dob(x.poz,x.poz+x.L);p=x.poz;}dob(p,v.size());
        int l,ss;if(!godna(q0,w,l,ss)){printf("!! не годна\n");return 1;}
        // net_kuska по определению
        int W=w.size()-1;bool kus=true;for(int st=0;st<2;st++){int pr_=0,i=0;while(i<=W){if(!w[st?W-i:i].e){i++;continue;}int j=i;while(j<=W&&w[st?W-j:j].e)j++;if(pr_<=25&&j-i>20+4*pr_)kus=false;pr_+=j-i;i=j;}} if(!kus)continue;
        int UD=0,US=0; for(int x=0;x<=W;x++)if(wd[x]==S0+f){if(w[x].q)UD|=1<<x%m;if(w[x].r)US|=1<<x%m;} int vse=(1<<m)-1,VF=vse&~(UD|US),VD=vse&~UD,VS=vse&~US;
        // сплошной, который автомат считает коротким, идёт как «вне»: вид уже такой в vdv
        for(int tip=0;tip<2;tip++){ if(tip==0&&!VF)continue; if(tip==1&&!(VD|VS))continue; if(tip==1&&m%2==0){bool s=false;for(int x:wd)if(x==SPL)s=true;if(s)continue;}
          int vt=tip?__builtin_popcount(VD)+__builtin_popcount(VS):__builtin_popcount(VF); long long z=0; for(int x=0;x<=W;x++){int i=x%m;int e=w[x].e,o=(e&&wd[x]!=VNE&&wd[x]!=S0+f)?vt:0; z+=tip?2*m*((w[x].q&&(VD>>i&1))+(w[x].r&&(VS>>i&1)))-o:(e&&(VF>>i&1)?m:0)-o;}
          array<int,4> kl={tip,f,UD,US}; auto it=kesh.find(kl); if(it==kesh.end()){Prog::Razr y;y.F=7;y.anyspl=tip==0||m%2;y.fam=f;y.UD=UD;y.US=US; int q=PR.put(m,y,[&](int vd,int q,int r,int e,int i){int o=(e&&vd!=VNE&&vd!=S0+f)?vt:0;return tip?2*m*((q&&(VD>>i&1))+(r&&(VS>>i&1)))-o:(e&&(VF>>i&1)?m:0)-o;});it=kesh.insert({kl,q}).first;}
          pr++; if(z>it->second){printf("!! вес строки %lld больше наибольшего %d: тип %d мод %d UD %x US %x\n",z,it->second,tip,m,UD,US);return 1;} double d=(double)(it->second-z)/(tip?2*m:m); zmin=min(zmin,d); if(!bliz.count(m*10+tip)||bliz[m*10+tip]>d)bliz[m*10+tip]=d; } }
      static double ot=0; if(sek()>T-0.3&&ot==0){ot=1;printf("{0,%d,%d}: сверено весов %lld, наборов классов %zu, нарушений 0; наименьший зазор:",a,b,pr,kesh.size());for(auto&x:bliz)printf(" мод %d тип %d: %.1f;",x.first/10,x.first%10,x.second);puts("");} }
  }
  return 0;
  printf("{0,%d,%d} (%d,%d): лучшая строка %d свободных; остовов %lld, ходов %lld\n",a,b,lm,sm,best,sk,hod);for(auto&x:bv)putchar(x.q&&x.r?'#':x.q?(x.e?'D':'d'):x.r?(x.e?'P':'p'):'.');puts("");}

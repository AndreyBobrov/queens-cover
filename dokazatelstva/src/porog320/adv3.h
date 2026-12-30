// Случайная последовательность строк r_0=0<r_1<... проходит по дереву; оценка по НАСТОЯЩИМ расстояниям и номерам не должна превышать обещанную в случае.
struct Seq{vector<ll> r;};
bool badtriple(const vector<ll>&r,int b,const Filt&f){ // есть ли запрещённая тройка от строки b
  static vector<char> in; ll top=max(f.dap?2*f.hap:0,f.hadd); if(!f.any()) return false; in.assign(top+1,0); vector<ll> v;
  for(size_t i=b+1;i<r.size();i++){ ll x=r[i]-r[b]; if(x>top) break; in[x]=1; v.push_back(x); }
  if(f.dap) for(ll d=f.dap;d<=f.hap;d++) if(in[d]&&in[2*d]) return true;
  if(f.dadd) for(size_t i=0;i<v.size();i++) if(v[i]>=f.dadd) for(size_t j=i;j<v.size()&&v[i]+v[j]<=f.hadd;j++) if(in[v[i]+v[j]]) return true;
  return false; }
void adversary(const Tree&T,double w,double sec,int seed){
  TT=&T; map<int,D> lv; for(auto&l:leaves){ auto it=lv.find(l.line); if(it==lv.end()) lv[l.line]=l.v; else it->second=max(it->second,l.v); }
  mt19937_64 g(seed*1000+T.L); auto U=[&](ll a,ll b){return a+(ll)(g()%(unsigned long long)(b-a+1));}; auto Rr=[&](){return (g()>>11)*0x1p-53;};
  ll n=0,nf=0,ng=0,miss=0,over=0,nfb=0,nt3=0,nt3g=0,nt3far=0,ntgt=0,nohit=0; D wt3=0; vector<pair<const Stage*,const Iv*>> t3v; for(auto&G:T.st) for(auto&v:G.iv) if(v.M>=2) t3v.push_back({&G,&v}); set<pair<const Iv*,pair<ll,int>>> t3seen; D worst=0; map<string,ll> kinds; const int NR=2000; set<int> seen;
  auto t0c=chrono::steady_clock::now(); const Filt&f0=T.f0; int m=T.casc.size();
  while(true){
    if((n&255)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0c).count()>sec) break; n++;
    // --- построение
    vector<ll> r={0}; const Iv*goal=0; ll top0=max(f0.dap?2*f0.hap:0,f0.hadd); static vector<char> in; in.assign(top0+1,0); vector<ll> small;
    double dens=pow(10,-Rr()*2.5); int mode=U(0,5); ll x=0; ll jumpat=U(0,3)?-1:(ll)pow(10,Rr()*2.6); ll seg=0;
    if(!t3v.empty()&&U(0,3)==0){ // начало нарочно плотное: ровно t-1 отступов ниже r_t, r_t на отрезке с теоремой T3, запрет от f_0 соблюдён (или, изредка, нет)
      auto [G,v]=t3v[U(0,t3v.size()-1)]; ll d0=U(v->lo,v->hi); vector<char> h(d0+1,0); h[d0]=1; vector<ll> o; for(ll y=1;y<d0;y++) o.push_back(y); shuffle(o.begin(),o.end(),g);
      if(U(0,1)){ ll a=U(1,3); stable_sort(o.begin(),o.end(),[&](ll x,ll y){return (x%3==a%3)<(y%3==a%3);}); } // чаще без трёх подряд
      auto okx=[&](ll y){ if(f0.dap){ if(2*y<=d0&&h[2*y]&&y>=f0.dap&&y<=f0.hap) return false; if(y%2==0&&h[y/2]&&y/2>=f0.dap&&y/2<=f0.hap) return false; }
        if(f0.dadd){ for(ll a=f0.dadd;a<=d0;a++) if(h[a]){ if(y>=f0.dadd&&a+y<=min(d0,f0.hadd)&&h[a+y]) return false; if(y-a>=f0.dadd&&y<=f0.hadd&&(h[y-a]||y-a==a)) return false; } if(y>=f0.dadd&&2*y<=min(d0,f0.hadd)&&h[2*y]) return false; } return true; };
      ll c=1; for(ll y:o) if(c<G->t&&okx(y)){h[y]=1;c++;}
      if(c==G->t){ goal=v; ntgt++; for(ll y=1;y<=d0;y++) if(h[y]){r.push_back(y);if(y<=top0){in[y]=1;small.push_back(y);}} x=d0; } else nohit++; }
    ll mod=U(2,7),res=U(1,6)%mod; if(!res)res=1;
    while((int)r.size()<NR){
      ll y;
      if((ll)r.size()==jumpat) { int z=U(0,3); y= z==0? x+(ll)(K*(0.8+0.25*Rr())) : z==1? x+U(1,60) : z==2? 3*x+U(0,60) : x+(ll)pow(10,1+Rr()*4); }
      else { if(seg--<=0){ seg=(ll)pow(10,Rr()*2.2); dens=pow(10,-Rr()*(mode==0?1.0:2.5)); if(mode==1) dens=1; }
        double u=Rr(); ll st= dens>=0.999?1:1+(ll)(log(1-u)/log(1-dens)); y=x+max(1LL,st);
        if(mode==2&&y<=top0) while(y%mod!=res&&y%mod!=mod-res) y++; }
      y=max(y,x+1);
      if(y<=top0){ bool okk=true; // не создавать запрещённых троек (почти всегда)
        if(f0.dap&&y%2==0&&y/2>=f0.dap&&y/2<=f0.hap&&in[y/2]) okk=false;
        if(okk&&f0.dadd&&y<=f0.hadd) for(ll a:small) if(a>=f0.dadd){ if(2*a>y) break; if(in[y-a]) {okk=false;break;} }
        if(!okk&&U(0,3000)){ x=y; if(false) continue; continue; }
        in[y]=1; small.push_back(y); }
      r.push_back(y); x=y; }
    if(badtriple(r,0,f0)){nf++;continue;}
    // --- обход дерева
    auto first=[&](ll v,int from){int j=from;while(j<NR&&r[j]<v)j++;return j;};
    int s=-1; for(int i=0;i<m;i++) if(r[T.casc[i].first]<=T.casc[i].second){s=i;break;}
    const vector<BC>*bs=0; const Iv*V=0; ll Dp,d0=0; int t0=-1;
    if(s>=0){ t0=T.casc[s].first; d0=r[t0]; Dp=T.st[s].D1; for(auto&v:T.st[s].iv) if(v.lo<=d0&&d0<=v.hi){bs=&v.bs;V=&v;break;} } else {Dp=T.Dt;bs=&T.tail;}
    auto miss1=[&](const char*q,int line){ if(miss++<5){ printf("  НЕ ПОКРЫТО %s, строка %d: r=",q,line); for(int i=0;i<40;i++)printf("%lld ",r[i]); puts(""); } };
    if(!bs){miss1("d0",0);continue;}
    if(V&&V->M>=2){ int p=-1; for(int i=0;i+2<NR&&r[i+2]<=V->M;i++) if(r[i+2]==r[i]+2){p=i;break;} // первые три подряд на [0,M]
      if(p>=0){ auto it=V->t3.find({r[p],p}); if(it==V->t3.end()){miss1("T3: пара (r,p)",V->line);continue;} t3seen.insert({V,{r[p],p}}); nt3++; const T3c&c=it->second; ll Dd=c.Dd; T3w w=t3cond(t0,d0,r[p],Dd); if(!w.ok){miss1("T3: условия",V->line);continue;}
        int q=first(r[p]+Dd,p); ll Ga=r[q],h=r[p]+Dd-1; if(q>p+Dd){miss1("T3: номер q",V->line);continue;} D val;
        if(Ga<=2*h+d0){ ll del=r[q]-r[p]; int s=p; if(del%2){s=p+1;del--;} D X=Rof(p)+2*Rof(p+1)+Rof(p+2); val=Rof(s)+del*(X+2)/2+Iarr(s)[del]; }
        else if(Ga<w.gamma){nt3g++;continue;} else { nt3far++; val=LL+Zpt(0,t0,d0)+Zfar(q,Ga)+Zfar(q,Ga-d0); }
        wt3=max(wt3,val); if(val>c.v+1e-6||val>lv[V->line]+1e-6){ if(over++<5) printf("  ПРЕВЫШЕНО T3 строка %d r=%lld p=%d: %.6f > %.6f\n",V->line,r[p],p,val/K,c.v/K); } continue; }
      if(V->closed){miss1("закрыто счётом строк, а последовательность есть",V->line);continue;} } int b=first(Dp,1); const BC*B=0; for(auto&z:*bs) if(z.b==b){B=&z;break;} if(!B){miss1("b",0);continue;}
    int line=0,p=0,q=0,fc=0; string kd; bool forb=false,viaf=false;
    auto gap=[&](int bu,ll t,ll D3,ll a4,int pg){ // pg: от какой строки лемма G*
      int c=bu+1; while(c<NR&&r[c]-r[bu]<D3) c++; ll TT_=Tsplit(a4,D3); p=bu; if(r[c-1]-r[bu]>=TT_){q=c-1;return;} q=c;
      ll dd=r[pg+t]-r[pg],h=max(r[c-1]-r[pg],2*dd); Gap G=Gstar(pg,t,dd,h,pg?r[pg-1]:0,true); if(!G.ok){miss1("условие G*",line);return;} ll Ga=r[c]-r[pg]; if(Ga>G.small&&Ga<G.huge) forb=true; };
    auto shell=[&](const vector<Shell>&sh){ const Shell*S=0; for(auto&z:sh) if(z.lo<=r[b]&&(z.hi<0||r[b]<=z.hi)){S=&z;break;} if(!S){miss1("оболочка",line);return;} line=S->line; kd=S->kind;
      if(S->kind=="TRIPLE_0jb"){p=S->j;q=b;return;}
      if(badtriple(r,b,S->f)){viaf=true;return;}
      if(S->kind=="PLAIN"){p=b;q=first(r[b]+S->D3,b+1);return;}
      ll d=dG(b); for(auto&[ex,H]:S->casc) if(r[b+d+ex]-r[b]<=H){ ll db=r[b+d+ex]-r[b]; for(auto&y:S->db) if(y.ex==ex&&y.lo<=db&&db<=y.hi){ line=y.line; if(y.D3==0){p=b;q=b+d+ex;kd="DB";} else {kd="DB_G"; gap(b,d+ex,y.D3,y.a4,b);} return; } miss1("DB",line); return; }
      p=b;q=b+d+S->tail_ex; kd="хвост b"; };
    line=B->line; kd=B->kind;
    if(kd=="TRIPLE_0jt"){p=B->j;q=B->t;} else if(kd=="BASE0_GAP") gap(B->buse,t0,B->D3,B->a4,0); else if(kd=="SHELLS") shell(B->sh);
    else if(r[b]<=B->Mb){ kd="<=Mb "+B->le; if(B->le=="TRIPLE_0bt"){p=b;q=B->let;} else gap(b,t0,B->leD3,B->lea4,0); } else shell(B->sh);
    (void)fc; if(forb){ng++;continue;} if(viaf){nfb++;continue;} if(q==0) continue;
    if(q>=NR){printf("мало строк\n");continue;}
    D v=LL+Zpt(0,p,r[p])+Zpt(0,q,r[q])+Zpt(p,q,r[q]-r[p]); kinds[kd]++; seen.insert(line);
    if(v>lv[line]+1e-6){ if(over++<5) printf("  ПРЕВЫШЕНО строка %d %s: %.6f > %.6f, p=%d q=%d r=%lld %lld\n",line,kd.c_str(),v/K,lv[line]/K,p,q,r[p],r[q]); }
    worst=max(worst,v);
  }
  printf("L=%d: последовательностей %lld, запрет от f_0 %lld, запрет от f_b %lld, исключено леммой G* %lld, НЕ ПОКРЫТО %lld, ПРЕВЫШЕНО %lld, худшее %.4f при обещанных %.4f, посещено узлов %zu из %zu;",T.L,n,nf,nfb,ng,miss,over,worst/K,w/K,seen.size(),lv.size());
  for(auto&[a,c]:kinds) printf(" %s:%lld",a.c_str(),c); printf("\n     T3: плотных начал %lld (не построено %lld), закрыто теоремой T3 %lld (пар (отрезок,r,p) %zu), из них исключено леммой G* %lld, далёкая строка %lld, худшая цена %.4f\n",ntgt,nohit,nt3,t3seen.size(),nt3g,nt3far,wt3/K);
}

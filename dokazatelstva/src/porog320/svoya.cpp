// Вторая программа: полнота разбора и оценка каждого случая по тексту porog320.md. запуск: ./svoya k derevo_ [L]
// Чтение дерева и проверка полноты из porog960/svoya.cpp, постоянные в tab.h написаны заново по тексту. Печатает худший случай.
#include "tab.h"
mt19937 rn; double u01(){return rn()/4294967296.0;} int U(int a){return rn()%a;}
struct DBs{int ex,lo,hi,D3;double al;}; struct Sh{int lo,hi;string k;int j=0;int f[4]={0,0,0,0};int D3=0;int te=0;vector<pair<int,int>> cas;vector<DBs> db;};
struct Bc{int b;string k;int j,t,tlo,thi,bu,D3;double al;int Mb;string le,gt;int leD3,gtD3;double leal,gtal;vector<Sh> sh;};
struct D0s{int lo,hi;int m3;vector<Bc> b;}; struct St{int t,H,D1;vector<D0s> d;}; struct Tr{int L;int f[4];vector<pair<int,int>> cas;vector<St> st;int Dt;vector<Bc> tail;};
ifstream F; string w(){string s;F>>s;return s;} int in(){return stoi(w());} double re(){return stod(w());}
vector<Sh> rs(){assert(w()=="SHELLS");int n=in();vector<Sh> v;while(n--){assert(w()=="SH");Sh s;s.lo=in();s.hi=in();s.k=w();if(s.k=="TRIPLE_0jb")s.j=in();else if(s.k=="PLAIN"){for(int&x:s.f)x=in();s.D3=in();}else if(s.k=="BASEB_GAP"){for(int&x:s.f)x=in();s.te=in();int c=in();while(c--){int a=in(),b=in();s.cas.push_back({a,b});}int m=in();while(m--){assert(w()=="DB");DBs d;d.ex=in();d.lo=in();d.hi=in();d.D3=in();d.al=re();s.db.push_back(d);}}else assert(0);v.push_back(s);}return v;}
Bc rb(){assert(w()=="B");Bc b;b.b=in();b.k=w();if(b.k=="TRIPLE_0jt"){b.j=in();b.t=in();b.tlo=in();b.thi=in();}else if(b.k=="BASE0_GAP"){b.bu=in();b.D3=in();b.al=re();}else if(b.k=="SHELLS")b.sh=rs();else if(b.k=="SPLIT_MB"){b.Mb=in();b.le=w();b.t=in();b.tlo=in();b.thi=in();b.leD3=in();b.leal=re();b.gt=w();b.gtD3=in();b.gtal=re();if(b.gt=="SHELLS")b.sh=rs();}else assert(0);return b;}
Tr rt(string f){F.open(f);Tr t;assert(w()=="CERT_V1");for(int i=0;i<7;i++)w();assert(w()=="L");t.L=in();for(int&x:t.f)x=in();int c=in();while(c--){int a=in(),b=in();t.cas.push_back({a,b});}for(size_t i=0;i<t.cas.size();i++){assert(w()=="STAGE");St s;s.t=in();s.H=in();s.D1=in();int n=in();while(n--){assert(w()=="D0");D0s d;d.lo=in();d.hi=in();w();w();int m=in();d.m3=in();while(m--)d.b.push_back(rb());s.d.push_back(d);}t.st.push_back(s);}assert(w()=="TAIL");t.Dt=in();int n=in();while(n--)t.tail.push_back(rb());assert(w()=="END");F.close();return t;}

// Моя собственная оценка каждого случая: верх по отрезкам, свои счётчики леммы 21, своя проверка полноты.
Tab*T;Tr tr;int L;double k; const long BIG=1000000000;
int LD=0;string LW="";
double sup(int R,int p,int q,long lo,long hi){assert(lo>=1&&hi>=lo&&q>p&&q<2*k-2);double b=0;LD=0;if(hi>T->M2){LD=max<long>(lo,T->M2+1);b=T->IIn(R,p,q,LD);LW="II";}for(long d=max<long>(lo,T->M+1);d<=min<long>(hi,T->M2);d++){double x=T->IIn(R,p,q,d);if(x>b){b=x;LD=d;LW="II'";}}if(lo<=T->M){auto&I=T->I(R,p);for(int d=lo;d<=min<long>(hi,T->M);d++){double x=T->IIn(R,p,q,d),v=min(I[d],x);if(v>b){b=v;LD=d;LW=x<I[d]?"II'":"I";}}}return b;}
double WM=0;string WD; string TR; double SP(int R,int p,int q,long lo,long hi){double v=sup(R,p,q,lo,hi);char s[160];snprintf(s,160," [строки %d,%d расст %ld..%ld: %.4f при %d %s]",p,q,lo,hi>=BIG?-1:hi,v/k,LD,LW.c_str());TR+=s;return v;}
double Q(const char*n,double v){if(v>WM){WM=v;WD=string(n)+TR;}TR="";return v;}
int dv(int p){int o=17+4*p-2*L,nn=16+2*p-3*L;if(!p){return L<=2?8:L==3?7:9;}return p>=2*L+3?nn:max(nn,o);} // вычитаемое в G*
bool lemC(int b,int D,double h){int tm=b-1;static map<int,double> mx;auto&s=T->Ps(0);for(int t=2*L+2;t<=tm;t++){int ds=D-1-(tm-t);if(ds<t)ds=t;double q=0;for(int d=1;d<=ds;d++)q=max(q,d*s[d]);if(h+ds+q/(t-1-2*L)+2<=k)return true;}return false;}
// наибольшее число элементов в [0,M] при запрете (d,2d), d из [a,h]: прямой счёт по цепочкам; плюс оценка по суммам
map<array<int,5>,int> mc; int ap3(int M,int a,int h){if(a<=0)return M+1;int t=1;for(int u=1;u<=M;u+=2){int f0=0,f1=-1000000;long prev=0;for(long x=u;x<=M;x*=2){bool z=prev>=a&&prev<=h;int g1=1+(z?f0:max(f0,f1)),g0=max(f0,f1);f0=g0;f1=g1;prev=x;}t+=max(f0,f1);}return t;}
int cnt(int M,const int*f){if(M<0)return 0;array<int,5>q{M,f[0],f[1],f[2],f[3]};auto it=mc.find(q);if(it!=mc.end())return it->second;int r=ap3(M,f[0],f[1]);if(f[2]>0&&M>=f[2]){int m=min(M,f[3]);r=min(r,ap3(f[2]-1,f[0],f[1])+(m+1)/2+M-m);}return mc[q]=r;}
int rmin(int j,const int*f){int m=j;while(cnt(m,f)<j+1)m++;return m;}
int m3=-1; // три строки подряд запрещены на [0,m3]
int odin(int M,const int*f){if(M<0)return 0;int r=ap3(M,f[0],f[1]);if(m3>=2){int e=min(M,m3);if(f[0]>0)e=min(e,f[0]-1);r-=(e+1)/3;r=min(r,M+1-(min(M,m3)+1)/3);} return r;} // среди e+1 чисел подряд пропущено не меньше (e+1)/3; цепочки d,2d с d>=f[0] теряют другие числа; без цепочек верно и просто по [0,min(M,m3)]
int c0(int M){if(m3<2)return cnt(M,tr.f);if(M<0)return 0;const int*f=tr.f;int r=odin(M,f);if(f[2]>0&&M>=f[2]){int m=min(M,f[3]);r=min(r,odin(f[2]-1,f)+(m+1)/2+M-m);}return r;}
int r0(int j){int m=j;while(c0(m)<j+1)m++;return m;}
map<array<int,6>,double> mf; double fcost(int R,int p,const int*f){array<int,6>q{R,p,f[0],f[1],f[2],f[3]};auto it=mf.find(q);if(it!=mf.end())return it->second;double v=0;if(f[0]>0)for(int d=f[0];d<=f[1];d++)v=max(v,T->ap(R,p,d));if(f[2]>0)for(int a=f[2];2*a<=f[3];a++)for(int b=a;a+b<=f[3];b++)v=max(v,T->ad(R,p,a,b));return mf[q]=v;}
double qG(int p,int dlo,int dhi,int t){int dp=dv(p);assert(t>dp&&dhi<=T->M);double q=0;auto&s=T->Ps(p);for(int d=dlo;d<=dhi;d++)q=max(q,d*s[d]);return q/(t-dp);} // честный отрезок [dlo,dhi]
int leaves=0;
// строка b2 с отступом [l2,h2] от f_0; лемма G от базы p (отступ базы [bl,bh], для p=0 нули), шаг [dlo,dhi]
double gapv(int p,long bl,long bh,int t,int dlo,int dhi,int b2,long l2,long h2,int D3,double al,const int*fb,double z0,int DP=0,string zt=""){ leaves++; bool C=p&&p>=2*L+3; long ds=C?DP-1:dhi; TR=""; int R2=8+2*b2-L; double aD=al*D3; double q=qG(p,dlo,dhi,t); double h=max((double)(p?0:h2)+aD,2.*dhi); assert(h+ds+q+2<=k); if(C)assert(lemC(p,DP,h)); double gm=k-h-ds-q-1; assert(gm>2*h+ds);
 int cA=b2+D3-1; int w=(int)ceil(aD)-1; int cB=b2+w+1; static int nof[4]={0,0,0,0}; if(p){cA=min(cA,b2+cnt(D3-1,fb)-1);cB=min(cB,b2+cnt((int)floor(aD),fb));} if(h2<BIG){cA=min(cA,c0(h2+D3-1)-1);cB=min(cB,c0(h2+(int)floor(aD)));}
 double v=0; if(al<.999)v=Q("G близко",L+z0+SP(L,0,cA,l2+(long)floor(aD),h2<BIG?h2+D3:BIG)+SP(R2,b2,cA,max(1L,(long)floor(aD)),D3)); long top=(long)ceil(2*h+ds);
 double v2= p? L+z0+SP(L,0,cB,l2+D3,h2<BIG?h2+top:BIG)+SP(R2,b2,cB,D3,top) : L+z0+SP(L,0,cB,l2+D3,top)+SP(R2,b2,cB,D3,top-l2);
 v2=Q("G до 2h",v2); double v3= p? L+z0+(2.*(4+cB)-L)*(2*k/(l2+gm)+1)+(2.*(4+cB)-L)*(2*k/gm+1) : L+z0+(2.*(4+cB)-L)*(2*k/gm+1)+(2.*(4+cB)-L)*(2*k/(gm-h2)+1);
 v3=Q("G огромный",v3); return max({v,v2,v3});}
double shells(int b,long lo,long hi,int D,const vector<Sh>&S){ long c=lo-1;double W=0; for(auto&s:S){assert(s.lo<=c+1);long sh=s.hi<0?BIG:s.hi;assert(sh>=s.lo);c=max(c,sh);double z0=SP(L,0,b,s.lo,sh);double v=0;int R=8+2*b-L; if(s.k=="TRIPLE_0jb"){leaves++;assert(s.j>=1&&s.j<b&&s.lo>=D);int rj=min(D-1,r0(s.j));v=L+z0+SP(L,0,s.j,rj,D-1)+SP(8+2*s.j-L,s.j,b,s.lo-(D-1),sh<BIG?sh-rj:BIG);}
  else {v=fcost(R,b,s.f); if(s.k=="PLAIN"){leaves++;int cc=b+cnt(s.D3-1,s.f);if(sh<BIG)cc=min(cc,c0(sh+s.D3-1));v=max(v,L+z0+SP(L,0,cc,s.lo+s.D3,BIG)+SP(R,b,cc,s.D3,BIG));}
   else {int pH=0;bool tl=false;for(auto[ex,H]:s.cas){int t=dv(b)+ex;assert(H>pH&&H<=T->M);long need=max(t,pH+1),cc=need-1; for(auto&q:s.db)if(q.ex==ex){assert(q.lo<=cc+1&&q.lo<=q.hi);cc=max<long>(cc,q.hi); if(q.D3==0){leaves++;v=max(v,L+z0+SP(L,0,b+t,s.lo+q.lo,sh<BIG?sh+q.hi:BIG)+SP(R,b,b+t,q.lo,q.hi));} else v=max(v,gapv(b,s.lo,sh,t,q.lo,q.hi,b,s.lo,sh,q.D3,q.al,s.f,z0,D));} assert(cc>=H||need>H); pH=H; if(ex==s.te){tl=true;leaves++;v=max(v,L+z0+SP(L,0,b+t,s.lo+H,BIG)+SP(R,b,b+t,H,BIG));} } assert(tl);} }
  W=max(W,v);} assert(c>=min(hi,BIG));return W;}
double bcase(const Bc&B,int b,int D,int ti,int dlo,int dhi,const vector<pair<int,int>>&kn){ assert(B.b==b); bool tail=ti<0; static int no[4]={0,0,0,0};
 auto rt_=[&](int t){pair<long,long> r{0,0};if(!tail&&t==ti)return pair<long,long>{dlo,dhi};for(auto[x,H]:kn)if(x==t)r={H+1,tail?BIG:dhi};assert(r.first>0);return r;};
 auto rj=[&](int j){return pair<long,long>{min(D-1,r0(j)),D-1};};
 bool small=!tail&&dhi<D; // тогда b>ti
 long rbhi=(tail||small)?BIG:dhi;
 if(B.k=="TRIPLE_0jt"){leaves++;auto[l,h]=rt_(B.t);auto[a,c]=rj(B.j);assert(B.j<b&&B.j<B.t&&l>c);return L+SP(L,0,B.j,a,c)+SP(L,0,B.t,l,h)+SP(8+2*B.j-L,B.j,B.t,l-c,h<BIG?h-a:BIG);}
 if(B.k=="BASE0_GAP"){assert(!tail);long l,h;if(B.bu==ti){l=dlo;h=dhi;}else{assert(B.bu==b&&!small);l=D;h=dhi;}return gapv(0,0,0,ti,dlo,dhi,B.bu,l,h,B.D3,B.al,no,SP(L,0,B.bu,l,h));}
 if(B.k=="SHELLS"){if(tail){assert(b==kn[0].first);return shells(b,kn[0].second+1,BIG,D,B.sh);}assert(b==ti&&!small);return shells(b,dlo,dhi,D,B.sh);}
 double v; if(B.le=="TRIPLE_0bt"){leaves++;auto[l,h]=rt_(B.t);assert(b<B.t&&l>B.Mb);v=L+SP(L,0,b,D,B.Mb)+SP(L,0,B.t,l,h)+SP(8+2*b-L,b,B.t,l-B.Mb,h<BIG?h-D:BIG);} else {assert(!tail);v=gapv(0,0,0,ti,dlo,dhi,b,D,B.Mb,B.leD3,B.leal,no,SP(L,0,b,D,B.Mb));}
 if(B.gt=="BASE0_GAP_T0"){assert(!tail);v=max(v,gapv(0,0,0,ti,dlo,dhi,ti,dlo,dhi,B.gtD3,B.gtal,no,SP(L,0,ti,dlo,dhi)));} else v=max(v,shells(b,B.Mb+1,rbhi,D,B.sh)); return v;}


// теорема T3: если на [0,m] есть три строки подряд, то m_A не больше этого
map<array<int,4>,double> mt; double cT3(int t,int lo,int hi,int m){array<int,4> key{t,lo,hi,m};auto it=mt.find(key);if(it!=mt.end())return it->second; auto Rr=[&](int p){return p?8+2*p-L:L;}; double q=qG(0,1,hi,t),z0=sup(L,0,t,lo,hi),W=0;
 for(int r=0;r+2<=m;r++)for(int p=0;3*p<=2*r+1;p++){double X=Rr(p)+2*Rr(p+1)+Rr(p+2),be=1e300;for(int D=max(2*hi+1-r,6);D<=max(2*hi+1-r,6)+220;D+=3){double h=r+D-1,gm=k-1-h-hi-q;int top=r+2*D-2+hi;if(h<2*hi||gm<=2*h+hi||h+hi+q+2>k||top>T->M)continue;double b1=0;for(int s=p;s<=p+1;s++){auto&I=T->I(Rr(s),s);for(int d=D-1;d<=top;d++)b1=max(b1,Rr(s)+d*(X+2)/2+I[d]);}
  double b2=L+z0+(2.*(4+p+D)-L)*(2*k/gm+1)+(2.*(4+p+D)-L)*(2*k/(gm-hi)+1); be=min(be,max(b1,b2));} W=max(W,be);} return mt[key]=W;}
int main(int c,char**a){k=atof(a[1]);string pre=a[2];T=new Tab(k);double BB[5]={0,0,0,0,0};int l0=c>3?atoi(a[3]):0,l1=c>3?l0:4;for(L=l0;L<=l1;L++){T->L=L;T->II.clear();tr=rt(pre+to_string(L)+".txt");assert(tr.L==L);mc.clear();mf.clear();mt.clear();m3=-1;leaves=0;WM=0;WD="";double W=fcost(L,0,tr.f);double fil=W;
 vector<pair<int,int>> kn;int pH=0;for(size_t i=0;i<tr.st.size();i++){auto&s=tr.st[i];assert(s.t==tr.cas[i].first&&s.H==tr.cas[i].second&&s.H>pH);long cov=max(r0(s.t),pH+1)-1;for(auto&d:s.d){m3=d.m3;if(m3>=2)W=max(W,cT3(s.t,d.lo,d.hi,m3));int bm=c0(s.D1-1);for(auto[x,H]:kn)if(H+1>=s.D1)bm=min(bm,x);bool pust=c0(d.hi)<s.t+1;if(pust){cov=max<long>(cov,d.lo<=cov+1?d.hi:cov);assert(d.lo<=cov+1);m3=-1;continue;}assert(d.lo<=cov+1);cov=max<long>(cov,d.hi);assert(d.hi<s.D1||d.lo>=s.D1);int lo=d.hi<s.D1?s.t+1:1,hi=d.hi<s.D1?bm:min(bm,s.t);assert((int)d.b.size()>=max(0,hi-lo+1));for(int b=lo;b<=hi;b++)W=max(W,bcase(d.b[b-lo],b,s.D1,s.t,d.lo,d.hi,kn));m3=-1;}assert(cov>=s.H);kn.push_back({s.t,s.H});pH=s.H;}
 double st=W; int bm=c0(tr.Dt-1);for(auto[x,H]:kn)if(H+1>=tr.Dt)bm=min(bm,x);assert((int)tr.tail.size()>=bm);for(int b=1;b<=bm;b++)W=max(W,bcase(tr.tail[b-1],b,tr.Dt,-1,0,0,kn));BB[L]=W;printf("L=%d: %.6f k = %.1f, случаев %d; фильтр %.4f, ступени %.4f\n   G: %.4f %s\n",L,W/k,W,leaves,fil/k,st/k,WM/k,WD.c_str());fflush(stdout);}
 if(c<=3){double s=0;for(int i=0;i<5;i++)s=max(s,BB[i]+BB[4-i]);printf("наибольшая сумма %.6f k = %.1f, нужно <= %.0f\n",s/k,s,k-47);}}

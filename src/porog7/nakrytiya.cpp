// Проверка лемм 1-19 (stroenie.md, kraya.md, porog7.md) на случайных накрытиях с запасом g <= 4. Написана отдельно от текста, чтобы его опровергнуть.
// запуск: ./nakrytiya зерно k секунд      или по спискам:  ./nakrytiya зерно 0 0 доля n41.txt n61.txt
#include <bits/stdc++.h>
using namespace std; typedef vector<char> VC;
int O; // сдвиг
struct Cf{int k; vector<int>A,B; VC a,b,S,D;};
mt19937 rn;
map<string,array<double,3>> st; // имя: число, нарушений, наибольшая доля
long prn=0;
void chk(const char*nm,double fact,double bound,const Cf&c,string ex=""){auto&t=st[nm];t[0]++; double r=bound>0?fact/bound:(fact>bound?9:1); if(fact>bound+1e-9){t[1]++; if(prn++<15){printf("НАРУШЕНИЕ %s: %g > %g k=%d %s A:",nm,fact,bound,c.k,ex.c_str()); for(int x:c.A)printf(" %d",x); printf(" B:");for(int x:c.B)printf(" %d",x);puts("");}} if(fact>0&&r>t[2])t[2]=r;}
Cf refl(const Cf&c,int m){Cf r=c; int Z=c.S.size(); auto neg=[&](const VC&v){VC w(Z,0);for(int i=0;i<Z;i++)w[Z-1-i]=v[i];return w;}; // Z нечётно, центр O
 auto nl=[](vector<int>v){for(int&x:v)x=-x;reverse(v.begin(),v.end());return v;};
 if(m&1){r.A=nl(r.A);r.a=neg(r.a);swap(r.S,r.D);} // x->-x: s'=y-x=d, d'=y+x=s
 if(m&2){r.B=nl(r.B);r.b=neg(r.b);VC s=r.S,d=r.D;r.S=neg(d);r.D=neg(s);} // y->-y: s'=x-y=-d, d'=-y-x=-s
 if(m&4){swap(r.A,r.B);swap(r.a,r.b);r.D=neg(r.D);} return r;}
int cnt(const VC&v){int s=0;for(char x:v)s+=x;return s;}
void test1(const Cf&c){ // одна ориентация
 int k=c.k; auto&A=c.A;auto&B=c.B; int a1=A[0],a2=A.back(),b1=B[0],b2=B.back(),W=a2-a1,H=b2-b1; int nS=cnt(c.S),nD=cnt(c.D),g=nS+nD+2-(int)A.size()-(int)B.size();
 auto S=[&](int s){return (int)c.S[s+O];};auto D=[&](int d){return (int)c.D[d+O];}; auto iA=[&](int x){return (int)c.a[x+O];};auto iB=[&](int x){return (int)c.b[x+O];};
 int par=0; for(int q=0;q<2;q++){int s=0,d=0;for(int i=-4*k;i<=4*k;i++)if((i&1)==q){s+=S(i);d+=D(i);}par=max({par,s,d});}
 // стороны, углы дважды
 auto N=[&](int x,int y){return S(x+y)+D(y-x)-(iA(x)&&iB(y));};
 int Lb=0,Lt=0,Ll=0,Lr=0; for(int x=a1;x<=a2;x++){Lb+=N(x,b1);Lt+=N(x,b2);} for(int y=b1;y<=b2;y++){Ll+=N(a1,y);Lr+=N(a2,y);}
 chk("потери 4 сторон, углы дважды <= 2g",Lb+Lt+Ll+Lr,2*g,c);
 // E
 int E=0,mA=0,mB=0; for(int i=0;i<=k;i++)E+=!iA(a1+i)+!iA(a2-i)+!iB(b1+i)+!iB(b2-i); for(int x=a1+k+1;x<a2-k;x++)mA+=iA(x);for(int x=b1+k+1;x<b2-k;x++)mB+=iB(x);
 chk("E<=4+mA+mB",E,4+mA+mB,c);
 if(H>W){int t=0;for(int s=a2+b1+1;s<a1+b2;s++)t+=S(s);for(int d=b1-a1+1;d<b2-a2;d++)t+=D(d);chk("лемма6",t,2,c);
  int G=H-W-1; // лемма 7: число разностей одной чётности
  if(G>=3){ if(G<=7){for(int u=1;u<=G;u++)if(!S(a2+b1+u)&&k>=G) chk("лемма7 малый G: 2k+2-(G+1)-E<=чётность D",2*k+2-(G+1)-E,par,c);} else if(k>=8) chk("лемма7 большой G",2*k-6-E,par,c);} }
 if(abs(W-H)<=3){ // лемма 8 без условия на E: неравенство
  int cS=a1+a2+b1+b2,cD=b1+b2-a1-a2; int rs=1e9,rd=1e9; for(int s=-6*k;s<=6*k;s++){if(!S(s))rs=min(rs,abs(2*s-cS)); if(!D(s))rd=min(rd,abs(2*s-cD));} int r2=min(rs,rd); // 2*rho
  chk("лемма8: 2k+2-max(2r,3)-E+r-7 <= чётность",2*k+2-max(r2,3)-E+r2/2.0-7,par,c);
  if(E<=k-20){ chk("лемма8 итог: k-E-7<=rho",k-E-7,r2/2.0,c);}
  // лемма 9 с настоящим rho: прямые с отступом < rho-1.5, при условии (W+H)/2-rho>rho-1.5
  double rho=min(r2/2.0,(W+H)/4.0); int t=0; for(int s=-4*k;s<=4*k;s++){ if(S(s)&&min(s-a1-b1,a2+b2-s)<rho-1.5)t++; if(D(s)&&min(s-b1+a2,b2-a1-s)<rho-1.5)t++; } chk("лемма9: лишних <= g",t,g,c);
  if(W+H>6*k+4){int f=0;for(int s=-4*k;s<=4*k;s++){if(S(s)&&abs(2*s-cS)>2*k+4)f++;if(D(s)&&abs(2*s-cD)>2*k+4)f++;}chk("лемма10",f,2*E+4,c);}
  // лемма 11: Q <= оценка, при E<=k-20
  if(E<=k-20){ double Q=0;for(int s=-4*k;s<=4*k;s++){if(S(s))Q+=pow(s-cS/2.0,2);if(D(s))Q+=pow(s-cD/2.0,2);} double ro=k-E-7,Qb; if(W+H>6*k+4)Qb=4/3.*pow(ro+.5,3)+(2*E+28.)*pow(k+2,2)+2.*E*pow(3*k+E+9,2)+8*pow(5*k,2); else Qb=4/3.*pow(ro+.5,3)+(4*E+32.)*pow(2*k+E+11,2)+8*pow(6*k+1,2); chk(W+H>6*k+4?"лемма11 широкий":"лемма11 узкий",Q,Qb,c);}
 }
 // лемма 13-14 с окном T: (1) при |t|<=T
 {int T=-1; while(T<80&&T+1<W&&T+1<H&&D(b1-a1-(T+1))&&D(b1-a1+(T+1))&&S(a2+b1+T+1)&&S(a2+b1-(T+1)))T++;
  if(T>=2&&D(b1-a1)&&S(a2+b1)) for(int t=2;t<=T;t++){ int h=0;for(int i=0;i<=t;i++)h+=!iB(b1+i); chk("лемма13",Lb+2*h,2*g,c);
   // промежутки длиной >=t, t/2>3h+4L
   if(t/2>3*h+4*Lb) for(size_t j=0;j+1<A.size();j++) if(A[j+1]-A[j]-1>=t){int v=A[j]-a1,e=0,on=0;for(int p=0;p<v;p++){e+=!D(b1-a1-p);on+=D(b1-a1-p);} chk("лемма14: исключений<=h+L",e,h+Lb,c,"v="+to_string(v)); chk("лемма14: v<=k+5+h+L",v,k+5+h+Lb,c);
    if(v>=t) chk("лемма14, v>=окна",e,h+Lb,c); } } }
 { auto aa=[&](int u){return S(a1+b1+u);}; auto bb=[&](int u){return D(b1-a1-u);}; int gm=0; for(size_t j=0;j+1<A.size();j++)gm=max(gm,A[j+1]-A[j]-1); int h=0;for(int i=0;i<=14;i++)h+=!iB(b1+i);
  int emp=W+1-(int)A.size();
  if(h<=4&&Lb+2*h<=2*g){ int l=0; int seg=0; for(int u=0;u<=W;u++){ bool br=u==W; if(!br&&u+1-2>=l) br=aa(u+1)!=aa(u-1)||bb(u+1)!=bb(u-1); if(br){ seg++; if(u-l+1>=gm+1+18){int un=0;for(int x=l;x<=u;x++)un+=!(aa(x)||bb(x));chk("лемма15: в длинном отрезке всё накрыто",un,0,c);
      int em=0;for(int x=l;x<=u;x++)em+=!iA(a1+x);chk("лемма15: пустые в отрезке это потери",em,Lb,c);} l=u+1; } }
   int s0=-1;for(int s=0;s<5&&s0<0;s++)if(iB(b1+3*s)&&iB(b1+3*s+1)&&iB(b1+3*s+2))s0=s; chk("лемма15: тройка есть",s0<0,0,c);
   if(s0>=0){int ca=0,cb=0;for(int q=0;q+2<=W;q++){ca+=aa(q)!=aa(q+2);cb+=bb(q)!=bb(q+2);}chk("лемма15: сломов",max(ca,cb),286,c); chk("лемма15: отрезков",seg,573,c);} }
  if(E<=k-90){ int gB=0;for(size_t j=0;j+1<B.size();j++)gB=max(gB,B[j+1]-B[j]-1); int eB=H+1-(int)B.size(); bool la=gm>=80,lb=gB>=80; if(la&&lb)chk("K: обе оси с промежутком, E<=56",E,56,c); else {chk("K: E<=2(пустые A+пустые B)",E,2*(emp+eB),c); if(!la)chk("K: пустых B <= пустых A+7",eB,emp+7,c); auto&t=st["K: одна ось без промежутка, наиб. пустых (доля=число)"];t[0]++;t[2]=max(t[2],(double)(!la?emp:eB));} } }
 // лемма 2, 5, 17, 18, 19
 int nB=B.size();
 vector<vector<int>> R; int P=min(8,nB-2); 
 for(int p=0;p<P;p++){ int f=B[p]; int sum=0;for(int x=a1;x<=a2;x++){int r=S(x+f)+D(f-x)-iA(x); if(r<0)chk("накрытие",1,0,c); sum+=r;} chk("лемма1",sum,2*(g+p),c);
  int nF=nB-p,gp=g+p; int V=0,mm=0;for(int d=-4*k;d<=f-a1;d++){V+=D(d);} chk("лемма5 с m'",V,(nD+max(0,(int)A.size()-nF))/2.0+gp+1,c); chk("лемма5 точная",V,(nD+max(0,(int)A.size()-nF))/2.0+gp+.5+ (0.5),c);
  if(p+2<nB-1&&B[p+1]==f+1&&B[p+2]==f+2){int ca=0,cb=0;for(int x=a1;x<=a2;x++){ca+=S(x+f+2)!=S(x+f);cb+=D(f+2-x)!=D(f-x);}chk("лемма2 S",ca,16*(g+p)+18,c);chk("лемма2 D",cb,16*(g+p)+18,c);} }
 for(int rep=0;rep<2;rep++){ int p=rn()%P,q=p+1+rn()%6; if(rep>8){p=0;q=1+rn()%(nB/2);} if(q>nB-2)continue; int fp=B[p],fq=B[q],de=fq-fp; if(de>=k)continue;
  auto G=[&](int x){return S(x+fq)-D(fp-x);};
  auto md=[&](int x){return ((x%de)+de)%de;};
  vector<char>bad(de,0); int sr=0; for(int x=a1;x<=a2;x++){int r=S(x+fp)+D(fp-x)-iA(x);if(r){bad[md(x)]=1;sr+=r;}} int nb=0;for(char z:bad)nb+=z;
  int z1=0,z2=0,om=0,op=0; for(int x=a1+k+1;x<a2-k;x++){z1+=G(x)!=0;z2+=G(x-de)!=0;} 
  vector<int>ell(de,0),far(de,0); for(int x=a1;x<=a2;x++)if(!bad[md(x)]){ if(G(x)==-1){ if(x-de>=a1&&G(x-de)!=-1)chk("G не убывает",1,0,c); if(!iA(x))chk("x' из A",1,0,c); ell[md(x)]++; if(x>a1+k){om++;far[md(x)]=1;} } if(x<a2-k&&G(x-de)==1)op++; }
  double per=2.0*k/de+1; chk("лемма18 II",max(z1,z2),2*(g+q)*per,c); if(2*(g+q)<de)chk("лемма18 II (2(g+q)<d)",max(z1,z2),2*(g+q)*per,c); chk("лемма18 I с настоящим переливом",max(z1,z2),nb*per+om+op+de,c,"p="+to_string(p)+" q="+to_string(q));
  // классы
  vector<int>cA(de,0),cB(de,0),cBp(de,0),cS(de,0),cD(de,0),mnA(de,1e9),mnB(de,1e9); for(int x:A){cA[md(x)]++;mnA[md(x)]=min(mnA[md(x)],x);} for(int y:B){cB[md(y)]++;if(y>=fp){cBp[md(y)]++;mnB[md(y)]=min(mnB[md(y)],y);}} for(int s=-4*k;s<=4*k;s++){if(S(s))cS[md(s)]++;if(D(s))cD[md(s)]++;}
  int eA=0,eB=0;for(int i=0;i<de;i++){eA+=!cA[i];eB+=!cB[i];}
  double N0=2.0*k/de; int J=de-eB,I=de-eA;
  // лемма 16 с настоящими долями пустых классов
  if(J&&I){ double aA=0,exA=0,dfA=0,exD=0,mnD=1e9; for(int i=0;i<de;i++){ if(cA[i])aA=max(aA,cA[i]-N0); dfA+=max(0.0,N0-cA[i]); exD+=max(0.0,cD[i]-N0); mnD=min(mnD,(double)cD[i]);}
    double al=(2.0*k+2)/J+2-N0; chk("лемма16 |A_i|",aA+N0,al+N0,c); chk("лемма16 недостачи",dfA,de*al,c); double bb=0;for(int i=0;i<de;i++)bb=max(bb,(double)cB[i]); double aa=N0+aA; double a2_=N0-(4.0*k-eB*aa-eA*bb-2*k-4-2*de)/de; if(par<=k+2){chk("лемма16 |D_l| снизу",N0-mnD,a2_,c); chk("лемма16 избытки D",exD,de*a2_+1,c);} }
  // лемма 17 по парам
  vector<int>Is;for(int i=0;i<de;i++)if(far[i])Is.push_back(i); int j0=md(fp);
  for(int i:Is){int l=md(j0-i); for(int i2:Is){int j2=md(i2+l); if(cBp[j2]<2||cA[i2]<2)continue; int gg=cS[md(i2+j2)]+cD[l]+2-cA[i2]-cBp[j2]; chk("лемма17: участок по паре",ell[i],(cD[l]+max(0,cA[i2]-cBp[j2]))/2.0+gg+2,c); chk("запас класса >=0",-gg,0,c);} }
  if(om){ auto&t=st["перелив/ (d) наибольший"]; t[0]++; t[2]=max(t[2],om/(double)de);} 
 }
 for(int rep=0;rep<1;rep++){ int b=1+rn()%6,cc=b+1+rn()%(rep<3?8:nB/2); if(cc>nB-2)continue; int f0=B[0],fb=B[b],fc=B[cc]; int z0b=0,z0c=0,zbc=0,l=0; for(int x=a1+k+1;x<a2-k;x++){z0b+=S(x+f0)!=D(fb-x);z0c+=S(x+fc)!=D(f0-x);zbc+=S(x+fc)!=D(fb-x);} chk("лемма19",mA,Lb+z0b+z0c+zbc,c); }
}
void test(const Cf&c){for(int m=0;m<8;m++)test1(refl(c,m));}
// наименьшее накрытие
struct HK{int nl,nr;vector<vector<int>>ad;vector<int>ml,mr,d; bool bfs(){queue<int>q;d.assign(nl,-1);for(int i=0;i<nl;i++)if(ml[i]<0){d[i]=0;q.push(i);}bool f=false;while(!q.empty()){int u=q.front();q.pop();for(int v:ad[u]){int w=mr[v];if(w<0)f=true;else if(d[w]<0){d[w]=d[u]+1;q.push(w);}}}return f;} bool dfs(int u){for(int v:ad[u]){int w=mr[v];if(w<0||(d[w]==d[u]+1&&dfs(w))){ml[u]=v;mr[v]=u;return true;}}d[u]=-1;return false;} int run(){ml.assign(nl,-1);mr.assign(nr,-1);int r=0;while(bfs())for(int i=0;i<nl;i++)if(ml[i]<0&&dfs(i))r++;return r;}};
bool cover(Cf&c,int gmax,int mode){ int k=c.k; int Z=2*O+1; c.a.assign(Z,0);c.b.assign(Z,0);c.S.assign(Z,0);c.D.assign(Z,0);for(int x:c.A)c.a[x+O]=1;for(int y:c.B)c.b[y+O]=1; HK h;h.nl=8*k+1;h.nr=8*k+1;h.ad.resize(h.nl);for(int x:c.A)for(int y:c.B)h.ad[x+y+4*k].push_back(y-x+4*k); for(auto&v:h.ad)shuffle(v.begin(),v.end(),rn); int m=h.run(); int g=m+2-c.A.size()-c.B.size(); if(g>gmax)return false;
 // случайное накрытие: каждая пара (l,r) паросочетания: выбрать l или r; условие замкнутости: если l не выбран, все соседи r выбраны => их l не выбраны
 int n=h.nl; vector<int> sel(n,-1); // 1: l в накрытии, 0: нет
 function<void(int)> off=[&](int s){vector<int>q{s};while(!q.empty()){int u=q.back();q.pop_back();if(sel[u]==0)continue;sel[u]=0;for(int v:h.ad[u]){int w=h.mr[v];if(w>=0&&sel[w]!=0)q.push_back(w);}}};
 for(int i=0;i<n;i++)if(h.ad[i].size()&&h.ml[i]<0)off(i);
 vector<vector<int>> back(n); for(int u=0;u<n;u++)for(int v:h.ad[u])back[v].push_back(u);
 auto on=[&](int s){vector<int>q{s};while(!q.empty()){int w=q.back();q.pop_back();if(sel[w]==1)continue;sel[w]=1;int r=h.ml[w];if(r<0)continue;for(int u:back[r])if(sel[u]!=1)q.push_back(u);}}; // r не выбран => все его соседи l выбраны
 for(int r=0;r<n;r++)if(back[r].size()&&h.mr[r]<0)for(int u:back[r])on(u);
 vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rn); if(mode==3)sort(o.begin(),o.end(),[&](int x,int y){return abs(x-4*k)<abs(y-4*k);}); for(int i:o)if(h.ad[i].size()&&sel[i]<0){ int w=mode==0?1:mode==1?0:mode==2?rn()%2:1; if(w)on(i);else off(i);} 
 for(int i=0;i<n;i++)if(h.ad[i].size()){ if(sel[i]==1)c.S[i-4*k+O]=1; else if(h.ml[i]>=0)c.D[h.ml[i]-4*k+O]=1;} for(int r=0;r<n;r++)if(0)c.D[r]=0;
 for(int x:c.A)for(int y:c.B)if(!c.S[x+y+O]&&!c.D[y-x+O]){puts("ошибка накрытия");exit(1);} return true;}
bool okq(const Cf&c){int s=cnt(c.S),d=cnt(c.D);if(s>2*c.k+1||d>2*c.k+1)return false;for(int q=0;q<2;q++){int u=0,v=0;for(int i=-4*c.k;i<=4*c.k;i++)if((i&1)==q){u+=c.S[i+O];v+=c.D[i+O];}if(max(u,v)>c.k+2)return false;}return true;}
int main(int ac,char**av){ rn.seed(atoi(av[1])); int k=atoi(av[2]); double sek=atof(av[3]); O=16*k+50; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long nt=0,nq=0,nK=0;
 if(ac>4){ // файлы
  double dol=atof(av[4]); for(int z=5;z<ac;z++){ifstream f(av[z]);string l;while(getline(f,l)){ if(l[0]!='L'||rn()%100000>=dol*100000)continue; stringstream ss(l);string t,x,y,d,s;ss>>t>>x>>y>>d>>s; int h=(x.size()-1)/2;k=h/2; O=16*k+50; for(int mode=0;mode<2;mode++){Cf c;c.k=k;int Z=2*O+1;c.a.assign(Z,0);c.b.assign(Z,0);c.S.assign(Z,0);c.D.assign(Z,0); for(int i=0;i<(int)x.size();i++){if(x[i]=='.'||(mode&&x[i]=='?')){c.A.push_back(i-h);c.a[i-h+O]=1;} if(y[i]=='.'||(mode&&y[i]=='?')){c.B.push_back(i-h);c.b[i-h+O]=1;}} for(int i=0;i<(int)s.size();i++){if(s[i]=='#')c.S[i-2*h+O]=1;if(d[i]=='#')c.D[2*h-i+O]=1;} if((int)c.A.size()<2*k||(int)c.B.size()<2*k||!okq(c))continue; test(c);nt++; }}}
 } else while(el()<sek){ // блуждание
  Cf c;c.k=k; int fam=rn()%7; auto two=[&](int m,int w){vector<int>v;int l=w,r=2*k-w;int L=-(w+m+r)/2;for(int i=0;i<l;i++)v.push_back(L+i);for(int i=0;i<r;i++)v.push_back(L+l+m+i);return v;};
  if(fam<=2){int m=rn()%(2*k);if(rn()%4==0)m=rn()%6;c.A=two(m,k);c.B=two(m,k);} else if(fam==3){c.A=two(0,k);c.B=two(0,k);} else if(fam==4){for(int i=0;(int)c.A.size()<2*k;i++)if(i%3!=1){c.A.push_back(i-3*k/2);}c.B=c.A;} else if(fam==5){int r=rn()%k;for(int i=0;i<k-r;i++){c.A.push_back(-(k+r)+2*r-r+ i - 0);} c.A.clear(); int m=2*(rn()%(k/2));for(int i=0;i<2*k-m;i++)c.A.push_back(i-k+m/2);for(int i=0;i<m/2;i++){c.A.push_back(-k+m/2-2-2*i);c.A.push_back(k-m/2+1+2*i);}sort(c.A.begin(),c.A.end());c.B=c.A;} else {for(int i=0;(int)c.A.size()<2*k;i++)if(i%4!=0&&i%4!=1||rn()%8==0)c.A.push_back(i-2*k);c.B=c.A;}
  auto norm=[&](vector<int>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());return v.front()>=-2*k&&v.back()<=2*k&&(int)v.size()>=2*k&&(int)v.size()<=2*k+4;};
  if(!norm(c.A)||!norm(c.B))continue; if(!cover(c,4,rn()%4))continue; int steps=k>60?60:300; int stag=0;
  for(int s=0;s<steps&&el()<sek;s++){ Cf d=c; int w=1+rn()%3; for(int j=0;j<w;j++){vector<int>&v=rn()%2?d.A:d.B; int m=rn()%4; if(m==0){v.erase(v.begin()+rn()%v.size());} else if(m==1){v.push_back(v[rn()%v.size()]+(int)(rn()%7)-3);} else if(m==2){v[rn()%v.size()]+=(int)(rn()%5)-2;} else {int i=rn()%2?rn()%min<int>(6,v.size()):v.size()-1-rn()%6; v[i]+=(int)(rn()%9)-4;} }
   if(rn()%3==0){d.B=d.A;} if(!norm(d.A)||!norm(d.B))continue; if(!cover(d,4,rn()%4)){ if(++stag>50)break; continue;} stag=0; int g=cnt(d.S)+cnt(d.D)+2-d.A.size()-d.B.size(); Cf e=d; // добавить лишние прямые до g<=4
   while(g<4&&rn()%2){int p=rn()%(8*k+1)-4*k;VC&v=rn()%2?e.S:e.D;if(!v[p+O]){v[p+O]=1;g++;}}
   c=d; nt++; bool q=okq(e); 
   if(q){nq++; test(e);} }
 }
 printf("k=%d проверено наборов %ld (блуждание: всего %ld)\n",k,ac>4?nt:nq,nt); for(auto&p:st)printf("  %-62s %10.0f наруш %4.0f  наиб. доля %.3f\n",p.first.c_str(),p.second[0],p.second[1],p.second[2]); }

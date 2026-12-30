// Все накрывающие расстановки 2k+1 ферзей на доске n = 4k+1 БЕЗ условия чётности. Перебор по линиям: каждая линия неизвестна, занята или свободна;
// у клетки обязана быть занята хотя бы одна из четырёх линий. Отсев: (1) на край прямоугольника свободных строк и столбцов каждая диагональ попадает не больше двух раз,
// поэтому повторов на всех линиях вместе не больше 4, и такое же неравенство верно для каждой пары чётностей; (2) закон параллелограмма.
// запуск: bez_chetnosti n режим потоков [глубина]   режим 0: все расстановки; 1: только нарушители условия чётности (n >= 17, свободные строки и столбцы обеих чётностей)
#include <bits/stdc++.h>
#include <thread>
#include <atomic>
#include <mutex>
using namespace std; typedef uint64_t u64; typedef long long ll;
int n,k,m,md,NL[4]; u64 P[2],AL[4]; int sq[4][64];
struct St{ u64 o[4],f[4]; }; mutex mx;
struct Case{ int c[4][2],pb[2][2],n[2][2]; bool pv[2][2]; int w; };
#define pc __builtin_popcountll
#define tz __builtin_ctzll
static inline u64 sh(const u64*z,int f,int y){ return f==2? z[2]>>(n-1-y) : z[3]>>y; }
static int EX=getenv("EX")?atoi(getenv("EX")):1, KR=getenv("KR")?atoi(getenv("KR")):1, NP=getenv("NP")?1:0, NM=getenv("NM")?1:0; // NP=1: без закона параллелограмма, печатать виды линий вместо ферзей
// Потери на крае прямоугольника A x B: диагональ, попавшая в край меньше двух раз, и клетка края, закрытая дважды. Крайние свободные линии должны быть уже известны, иначе -1.
static int loss(const St&s,u64 pa,u64 pb,u64 pd,int&x1,int&x2,int&y1,int&y2){ u64 A=AL[0]&pa&~s.o[0],B=AL[1]&pb&~s.o[1]; if(!A||!B)return -1; x1=tz(A);x2=63-__builtin_clzll(A);y1=tz(B);y2=63-__builtin_clzll(B);
  if(x1==x2||y1==y2||!(s.f[0]>>x1&1)||!(s.f[0]>>x2&1)||!(s.f[1]>>y1&1)||!(s.f[1]>>y2&1))return -1; int L=0;
  for(u64 z=s.o[2]&pd;z;z&=z-1){ int e=(int)tz(z)-(n-1),h=0,y; y=x1-e; if(y>=y1&&y<=y2&&(B>>y&1))h++; y=x2-e; if(y>=y1&&y<=y2&&(B>>y&1))h++; int x=y1+e; if(x>x1&&x<x2&&(A>>x&1))h++; x=y2+e; if(x>x1&&x<x2&&(A>>x&1))h++; L+=2-h; }
  for(u64 z=s.o[3]&pd;z;z&=z-1){ int e=tz(z),h=0,y; y=e-x1; if(y>=y1&&y<=y2&&(B>>y&1))h++; y=e-x2; if(y>=y1&&y<=y2&&(B>>y&1))h++; int x=e-y1; if(x>x1&&x<x2&&(A>>x&1))h++; x=e-y2; if(x>x1&&x<x2&&(A>>x&1))h++; L+=2-h; }
  L+=pc(A&sh(s.o,2,y1)&sh(s.o,3,y1))+pc(A&sh(s.o,2,y2)&sh(s.o,3,y2)); for(u64 z=B&~(1ull<<y1)&~(1ull<<y2);z;z&=z-1){ int y=tz(z); u64 q=sh(s.o,2,y)&sh(s.o,3,y); L+=(q>>x1&1)+(q>>x2&1); } return L; }
bool prop(St&s,const Case&c){
  for(;;){ bool ch=false; int L[4][2],av[4][2],oc[4][2],tot=0;
    for(int f=0;f<4;f++)for(int p=0;p<2;p++){ u64 A=AL[f]&P[p]; if(s.o[f]&s.f[f])return false; oc[f][p]=pc(s.o[f]&A); av[f][p]=pc(A&~s.f[f]); if(oc[f][p]>c.c[f][p])return false; L[f][p]=max(0,c.c[f][p]-av[f][p]); tot+=L[f][p]; }
    if(tot>4)return false; int ps[2][2],ls[2][2]={{0,0},{0,0}},l0=0; if(KR){ int a,b,d,e; l0=max(0,loss(s,~0ull,~0ull,~0ull,a,b,d,e)); if(l0+2*tot>8)return false; for(int p=0;p<2;p++)for(int q=0;q<2;q++)if(c.pv[p][q])ls[p][q]=(max(0,loss(s,P[p],P[q],P[p^q],a,b,d,e))+1)/2; } l0=(l0+1)/2; for(int p=0;p<2;p++)for(int q=0;q<2;q++){ int r=p^q; ps[p][q]=L[0][p]+L[1][q]+L[2][r]+L[3][r]; if(c.pv[p][q]&&ps[p][q]+ls[p][q]>c.pb[p][q])return false; }
    for(int f=0;f<4;f++)for(int p=0;p<2;p++){ int b=4-l0-(tot-L[f][p]); for(int e=0;e<2;e++){ int P1,Q1; if(f==0){P1=p;Q1=e;} else if(f==1){P1=e;Q1=p;} else {P1=e;Q1=e^p;} if(c.pv[P1][Q1])b=min(b,c.pb[P1][Q1]-ls[P1][Q1]-(ps[P1][Q1]-L[f][p])); }
      int mn=c.c[f][p]-b; if(av[f][p]<mn)return false; u64 un=AL[f]&P[p]&~s.f[f]&~s.o[f]; if(md==1&&f<2){ int N=p?2*k:2*k+1; if(oc[f][p]==N)return false; if(oc[f][p]==N-1&&un){ s.f[f]|=un; ch=true; continue; } }
      if(!un)continue; if(oc[f][p]==c.c[f][p]){ s.f[f]|=un; ch=true; } else if(av[f][p]==mn){ s.o[f]|=un; ch=true; } }
    if(ch)continue;
    { ll raz=0; int gain=0,used=0; // закон параллелограмма: 2(сумма x^2 + сумма y^2) = сумма d^2 + сумма s^2; повторов на всех четырёх семействах вместе не больше 4 (без уже неизбежных)
      for(int f=0;f<4;f++){ int t=m-pc(s.o[f]); ll a=0; for(u64 z=s.o[f];z;z&=z-1)a+=sq[f][tz(z)]; int h=NL[f]/2; u64 nf=AL[f]&~s.f[f],un=nf&~s.o[f]; if(!nf)return false; int nu=pc(un),r=max(0,t-nu); used+=r; t-=r;
        if(f<2){ int i=h; while(!((nf>>(h+i)|nf>>(h-i))&1))i--; int M=i*i,last=M; a+=(ll)r*M; for(i=h;i>=0&&t;i--){ if(un>>(h+i)&1){a+=i*i;t--;last=i*i;} if(i&&t&&(un>>(h-i)&1)){a+=i*i;t--;last=i*i;} } raz+=2*a; gain=max(gain,2*(M-last)); }
        else { int i=0; while(!((nf>>(h+i)|nf>>(h-i))&1))i++; int M=i*i,last=M; a+=(ll)r*M; for(i=0;i<=h&&t;i++){ if(un>>(h+i)&1){a+=i*i;t--;last=i*i;} if(i&&t&&(un>>(h-i)&1)){a+=i*i;t--;last=i*i;} } raz-=a; gain=max(gain,last-M); } }
      if(4-l0-tot<0)return false; int fre=4-l0-used; if(fre<0)return false; if(!NP&&raz+(ll)fre*gain<0)return false; }
    if(!NM){ int lo[4],hi[4]; // первые суммы: сумма (x-y) = сумма x - сумма y, сумма (x+y) = сумма x + сумма y
      for(int f=0;f<4;f++){ int h=NL[f]/2,t=m-pc(s.o[f]),a=0; for(u64 z=s.o[f];z;z&=z-1)a+=(int)tz(z)-h; u64 nf=AL[f]&~s.f[f],un=nf&~s.o[f]; int mn=(int)tz(nf)-h,mx1=63-__builtin_clzll(nf)-h,r=max(min(4,t),t-(int)pc(un)),q=t-r; lo[f]=a+r*mn; hi[f]=a+r*mx1; u64 z=un; for(int i=0;i<q;i++){lo[f]+=(int)tz(z)-h;z&=z-1;} z=un; for(int i=0;i<q;i++){int b=63-__builtin_clzll(z);hi[f]+=b-h;z&=~(1ull<<b);} }
      if(lo[0]-hi[1]>hi[2]||hi[0]-lo[1]<lo[2]||lo[0]+lo[1]>hi[3]||hi[0]+hi[1]<lo[3])return false; }
    u64 fc=0,fd=0,fs=0,fr=0; 
    for(int y=0;y<n;y++){ if(s.o[1]>>y&1)continue; u64 U=AL[0]&~(s.o[0]|sh(s.o,2,y)|sh(s.o,3,y)); if(!U)continue; u64 a=s.f[0],b=(s.f[1]>>y&1)?~0ull:0,d=sh(s.f,2,y),e=sh(s.f,3,y);
      if(U&a&b&d&e)return false; fc|=U&b&d&e&~a; if(U&a&d&e&~b)fr|=1ull<<y; fd|=(U&a&b&e&~d)<<(n-1-y); fs|=(U&a&b&d&~e)<<y; }
    if(fc|fr|fd|fs){ s.o[0]|=fc;s.o[1]|=fr;s.o[2]|=fd;s.o[3]|=fs; continue; }
    return true; } }
bool pick(const St&s,int&X,int&Y){ int best=-1; for(int y=0;y<n;y++){ if(s.o[1]>>y&1)continue; u64 U=AL[0]&~(s.o[0]|sh(s.o,2,y)|sh(s.o,3,y)); if(!U)continue; u64 a=s.f[0],b=(s.f[1]>>y&1)?~0ull:0,d=sh(s.f,2,y),e=sh(s.f,3,y);
    for(u64 z=U;z;z&=z-1){ int x=tz(z); int q=(a>>x&1)+(b>>x&1)+(d>>x&1)+(e>>x&1),A=abs(x-2*k),B=abs(y-2*k); int v=q*10000+max(A,B)*64+min(A,B); if(v>best){best=v;X=x;Y=y;} } } return best>=0; }
atomic<ll> all{0},viol{0},nodes{0},leaves{0}; vector<string> found;
struct Pl{ St s; Case c; int w; u64 h[4],fb[64]; int cn[4][2],r[2][2]; vector<pair<int,int>> q;
  void rec(){ ll W=w; for(int y=0;y<n;y++)for(int x=0;x<n;x++){ bool ok=false; for(auto&z:q)if(z.first==x||z.second==y||x-y==z.first-z.second||x+y==z.first+z.second){ok=true;break;} if(!ok){ fprintf(stderr,"ОШИБКА: не накрыто\n"); exit(1);} }
    set<int> a,b; for(auto&z:q){a.insert(z.first);b.insert(z.second);} int fa[2]={2*k+1,2*k},fb2[2]={2*k+1,2*k}; for(int x:a)fa[x&1]--; for(int y:b)fb2[y&1]--; bool O=(!fa[0]||!fa[1])&&(!fb2[0]||!fb2[1]);
    all+=W; if(!O)viol+=W; string t=O?"O":"N"; t+=" "+to_string(w)+" |"; for(auto&z:q)t+=" "+to_string(z.first-2*k)+","+to_string(z.second-2*k); lock_guard<mutex> g(mx); found.push_back(t); }
  void go(int left){ for(int f=0;f<4;f++)for(int p=0;p<2;p++)if(pc(h[f]&P[p])>cn[f][p])return; if(!left){ rec(); return; }
    vector<pair<int,int>> C; bool have=false; size_t bs=1e9;
    auto okc=[&](int x,int y){ return !(s.f[0]>>x&1)&&!(s.f[1]>>y&1)&&!(s.f[2]>>(x-y+n-1)&1)&&!(s.f[3]>>(x+y)&1)&&!(fb[y]>>x&1)&&r[x&1][y&1]>0; };
    for(int f=0;f<4;f++)for(u64 z=h[f];z;z&=z-1){ int l=tz(z); vector<pair<int,int>> T; for(int i=0;i<n;i++){ int x,y; if(f==0){x=l;y=i;} else if(f==1){x=i;y=l;} else if(f==2){x=i;y=x+n-1-l;} else {x=i;y=l-x;} if(y<0||y>=n)continue; if(okc(x,y))T.push_back({x,y}); } if(T.size()<bs){bs=T.size();C=T;have=true;} if(!bs)return; }
    if(!have)for(int y=0;y<n;y++)for(int x=0;x<n;x++)if(okc(x,y))C.push_back({x,y});
    vector<pair<int,int>> done; for(auto&z:C){ int x=z.first,y=z.second,l[4]={x,y,x-y+n-1,x+y}; u64 sv[4]; for(int f=0;f<4;f++){sv[f]=h[f];h[f]&=~(1ull<<l[f]);cn[f][l[f]&1]--;} r[x&1][y&1]--; fb[y]|=1ull<<x; q.push_back(z); go(left-1); q.pop_back(); r[x&1][y&1]++; for(int f=0;f<4;f++){h[f]=sv[f];cn[f][l[f]&1]++;} done.push_back(z); }
    for(auto&z:done)fb[z.second]&=~(1ull<<z.first); } };
struct Job{ St s; int c,w; }; vector<Case> cs; thread_local vector<Job> jobs;
void dfs(St s,int ci,int w,int dep){ nodes++; const Case&c=cs[ci]; if(!prop(s,c))return; int x,y; 
  if(!pick(s,x,y)){ leaves++; if(NP){ string t="L"; for(int f=0;f<4;f++){ t+=" "; for(int i=0;i<NL[f];i++)t+=(s.o[f]>>i&1)?'#':(s.f[f]>>i&1)?'.':'?'; } t+=" "+to_string(w); lock_guard<mutex> g(mx); found.push_back(t); return; } Pl p; p.s=s;p.c=c;p.w=w; memset(p.fb,0,sizeof p.fb); for(int f=0;f<4;f++){p.h[f]=s.o[f];for(int e=0;e<2;e++)p.cn[f][e]=c.c[f][e];} memcpy(p.r,c.n,sizeof p.r); p.go(m); return; }
  if(dep==0){ jobs.push_back({s,ci,w}); return; }
  if(EX){ int bf=-1,bl=0,bv=-1; for(int f=0;f<2;f++)for(int p=0;p<2;p++){ u64 z=AL[f]&P[p]&~s.o[f]; if(!z)continue; int a=tz(z),b=63-__builtin_clzll(z); for(int i:{a,b})if(!(s.f[f]>>i&1)&&abs(i-2*k)>bv){bv=abs(i-2*k);bf=f;bl=i;} }
    if(bf>=0){ St t=s; t.f[bf]|=1ull<<bl; dfs(t,ci,w,dep-1); s.o[bf]|=1ull<<bl; dfs(s,ci,w,dep-1); return; } }
  int l[4]={x,y,x-y+n-1,x+y}; for(int f=0;f<4;f++){ u64 b=1ull<<l[f]; if(s.f[f]&b)continue; St t=s; t.o[f]|=b; dfs(t,ci,w,dep-1); s.f[f]|=b; } }
int main(int a,char**v){ n=atoi(v[1]); md=atoi(v[2]); int T=atoi(v[3]),dp=a>4?atoi(v[4]):5; k=(n-1)/4; m=2*k+1; NL[0]=NL[1]=n; NL[2]=NL[3]=2*n-1; if(2*n-1>63||n%4!=1||(md==1&&n<17)){fprintf(stderr,"n = 4k+1 до 29, режим 1 от 17\n");return 1;}
  P[0]=0x5555555555555555ull;P[1]=~P[0]; for(int f=0;f<4;f++){ AL[f]=(1ull<<NL[f])-1; for(int i=0;i<NL[f];i++)sq[f][i]=(i-NL[f]/2)*(i-NL[f]/2); }
  for(int A=0;A<=m;A++)for(int B=0;A+B<=m;B++)for(int C=0;A+B+C<=m;C++){ int D=m-A-B-C; if(B<C)continue; Case c; c.n[0][0]=A;c.n[0][1]=B;c.n[1][0]=C;c.n[1][1]=D; c.w=B>C?2:1; c.c[0][0]=A+B;c.c[0][1]=C+D;c.c[1][0]=A+C;c.c[1][1]=B+D; for(int f=2;f<4;f++){c.c[f][0]=A+D;c.c[f][1]=B+C;}
    bool ok=true; for(int p=0;p<2;p++)for(int q=0;q<2;q++){ int ap=(p?2*k:2*k+1)-c.c[0][p],bq=(q?2*k:2*k+1)-c.c[1][q]; c.pv[p][q]=md==1||(ap>=1&&bq>=1); c.pb[p][q]=2*c.c[2][p^q]+2-ap-bq; if(c.pv[p][q]&&c.pb[p][q]<0)ok=false; } if(ok)cs.push_back(c); }
  vector<Job> J; { atomic<int> ni{0}; vector<thread> tg; vector<vector<Job>> R(cs.size()*9); for(int q=0;q<T;q++)tg.emplace_back([&]{ for(int j;(j=ni++)<(int)cs.size()*9;){ int i=j/9,A=j/3%3,B=j%3; St s; memset(&s,0,sizeof s); int w=cs[i].w; u64 l=1,r=1ull<<(n-1); if(A==0)s.o[0]=l|r; else if(A==1)s.f[0]=l|r; else {s.o[0]=l;s.f[0]=r;w*=2;} if(B==0)s.o[1]=l|r; else if(B==1)s.f[1]=l|r; else {s.o[1]=l;s.f[1]=r;w*=2;} jobs.clear(); dfs(s,i,w,dp); R[j]=jobs; } }); for(auto&t:tg)t.join(); for(auto&r:R)J.insert(J.end(),r.begin(),r.end()); }
  mt19937 g(1); shuffle(J.begin(),J.end(),g); size_t vsego=J.size(); ll n0=nodes; double SEC=getenv("SEC")?atof(getenv("SEC")):1e18; atomic<size_t> gotovo{0}; fprintf(stderr,"n=%d случаев %zu, частей %zu\n",n,cs.size(),J.size()); atomic<size_t> nx{0}; auto t0=chrono::steady_clock::now(); vector<thread> th; atomic<bool> fin{false};
  auto sec=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  for(int i=0;i<T;i++)th.emplace_back([&]{ for(size_t j;sec()<SEC&&(j=nx++)<J.size();){ dfs(J[j].s,J[j].c,J[j].w,1000000); gotovo++; } });
  thread lg([&]{ int i=0; while(!fin){ this_thread::sleep_for(chrono::milliseconds(200)); if(++i%150==0)fprintf(stderr,"%.0f с: частей %zu из %zu, узлов %lld, концов %lld, расстановок %lld, нарушителей %lld\n",sec(),min((size_t)nx,J.size()),J.size(),(ll)nodes,(ll)leaves,(ll)all,(ll)viol); } });
  for(auto&t:th)t.join(); fin=true; lg.join(); sort(found.begin(),found.end()); for(auto&z:found)puts(z.c_str());
  if(gotovo<vsego)fprintf(stderr,"ПРОБА: частей %zu из %zu за %.0f с; прогноз полного счёта: узлов %.3g, времени %.0f с\n",(size_t)gotovo,vsego,sec(),(double)(nodes-n0)*vsego/gotovo,sec()*vsego/gotovo);
  fprintf(stderr,"n=%d режим %d: расстановок %lld, из них нарушителей %lld; записано %zu, узлов %lld, концов %lld, %.1f с\n",n,md,(ll)all,(ll)viol,found.size(),(ll)nodes,(ll)leaves,sec()); }

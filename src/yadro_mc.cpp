// Cores for four excess sums by local search. A core of 2m queens is a type (three perfect matchings: opposite columns, rows, differences; the sums are matched in pairs from the start) and the solution of its linear
// equations, see uzly.cpp. uzly samples types at random; here a type is changed by exchanging the partners in two pairs of one matching, and the change is kept or not by the weight of the core: the log-odds of all its
// queens in the fractional solution of the lines (linii), 4.1 per queen, 2 ln(turns). A better weight means a smaller span of the start. Board 1277: span 298 with the cores of uzly, 147 with a core of 16 queens found here.
//  - Unknowns: x and y of every queen, 4m. Equations: opposite columns (m), rows (m), differences (m-1, the pair of queen 0 follows from the others), sums (3 of the excess ones, m-2 pairs).
//  - The matrix A is kept bordered by a random column and row, M = (A c; r 0), and with its inverse (G w; l mu). M has an inverse even when A lacks one rank: then mu = 0, w spans the null space, and if l b = 0 the solutions are
//    the line G b + rho w; otherwise the only solution is G b - w (l b)/mu. An exchange changes two equations by opposite amounts, a product of a column and a row, so G b, w, l b and mu of the new type cost a few dozen
//    operations; the new inverse 16 m^2, and only when the exchange is kept.
//  - Most cores lie on such lines: all whole points of a line are looked at, up to 2k cores at once. A search that passes over the lines, however fast, finds nothing good.
//  - A random type is a core once in 100000 times; the way to a first core goes downhill on the number of broken conditions.
//  - Many short annealings: half of the threads 100 steps from the best found, the others 1000 steps, every second one from a new start. When the best core was reached from WAYS different first cores, the search stops.
// input: k d0 d1 s0 s1 e1..e4, multipliers of the differences 0..2k, sums 0..2k, magnitudes 0..k
// args: m seconds threads seed [how many to print=200] [T0=8] [T1=0.7] [steps] [temperature of the way to a first core=0.5] [a new start every so many annealings] [WAYS=8]      output: weight, then x y of every queen, the best first
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <mutex>
#include <random>
#include <thread>
#include <vector>
using namespace std; enum{MN=24,MU=2*MN}; typedef vector<pair<int,int>> Q_;
struct Rng{ uint64_t s; uint32_t operator()(){ s^=s<<13;s^=s>>7;s^=s<<17; return (uint32_t)(s*0x2545F4914F6CDD1Dull>>32); } int below(int n){ return (uint64_t)(*this)()*n>>32; } double unit(){ return ((*this)()+.5)/4294967296.; } };
struct State{ int8_t p[4][MN]; int8_t row[3][MN]; double M[MU+1][MU+1],y[MU],z[MU],lam,mu; int X[MU]; double w=0; long from=0; };        // p: partners by columns, rows, differences, sums (-1: excess); row: the equation of a queen's pair (-1: left out); y = G b, z = w; X, w: the core at hand and its weight
int main(int c,char**v){ const int m=atoi(v[1]),TH=atoi(v[3]),seed=atoi(v[4]),N=2*m,n=2*N; const double sec=atof(v[2]),T0=c>6?atof(v[6]):8,T1=c>7?atof(v[7]):.7,VT=c>9?atof(v[9]):.5; const size_t show=c>5?atoi(v[5]):200,WAYS=c>11?atoi(v[11]):8; const long LEN0=c>8?atol(v[8]):0,RF0=c>10?atol(v[10]):0; if(N>MN)return 2;
  int k,d0,d1,s0,s1,e[4]; if(scanf("%d %d %d %d %d %d %d %d %d",&k,&d0,&d1,&s0,&s1,e,e+1,e+2,e+3)!=9)return 2; vector<double> lu(2*k+1),lv(2*k+1),lm(k+1); for(auto*p:{&lu,&lv,&lm})for(double&x:*p)if(scanf("%lf",&x)!=1)return 2;
  double TU[MN+1]={0}; for(int i=1;i<=MN;i++)TU[i]=TU[i-1]+log(i/(2.*i-1));
  auto inU=[&](int x){x=abs(x);return x&&((x&1)?x<d1:x<d0);}; auto inV=[&](int x){x=abs(x);return x&&((x&1)?x<s1:x<s0);};
  // the coefficients of a queen in the equations of matching t: column x, row y, difference y-x
  auto dot=[&](int t,const double*a,int i){ return t==0?a[i]:t==1?a[N+i]:a[N+i]-a[i]; };
  double border[2][MU]; { Rng g{seed*77777ull+12345}; for(int i=0;i<30;i++)g(); for(auto&a:border)for(double&x:a)x=g.unit()*2-1; }
  const int first_e=3*m-1;
  auto read=[&](State&s){ for(int i=0;i<n;i++){ s.y[i]=0; for(int j=0;j<3;j++)s.y[i]+=s.M[i][first_e+j]*e[j]; s.z[i]=s.M[i][n]; } s.lam=0; for(int j=0;j<3;j++)s.lam+=s.M[n][first_e+j]*e[j]; s.mu=s.M[n][n]; };
  auto build=[&](State&s)->bool{ static thread_local double A[MU+1][2*MU+2]; const int d=n+1; for(int i=0;i<d;i++)for(int j=0;j<2*d;j++)A[i][j]=j==d+i; int r=0; auto put=[&](int t,int i){ if(t!=1)A[r][i]+=t==2?-1:1; if(t>0)A[r][N+i]+=1; }; for(int t=0;t<3;t++)for(int i=0;i<N;i++)if(s.p[t][i]>i){ const int j=s.p[t][i]; if(t==2&&i==0){s.row[t][i]=s.row[t][j]=-1;continue;} put(t,i);put(t,j);s.row[t][i]=s.row[t][j]=r++; }
    for(int i=0;i<3;i++){A[r][i]=A[r][N+i]=1;r++;} for(int i=4;i<N;i+=2){for(int j:{i,i+1})A[r][j]=A[r][N+j]=1;r++;} for(int i=0;i<n;i++){A[i][n]=border[0][i];A[n][i]=border[1][i];}
    for(int q=0;q<d;q++){ int b=q; for(int i=q+1;i<d;i++)if(fabs(A[i][q])>fabs(A[b][q]))b=i; if(fabs(A[b][q])<1e-7)return false; if(b!=q)swap(A[b],A[q]); const double f=1/A[q][q]; for(int j=q;j<2*d;j++)A[q][j]*=f; for(int i=0;i<d;i++)if(i!=q&&A[i][q]!=0){const double g=A[i][q];for(int j=q;j<2*d;j++)A[i][j]-=g*A[q][j];} }
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)s.M[i][j]=A[i][d+j]; read(s); return true; };
  // an exchange: queens i and j of matching t become partners, and so do their old partners; the change of the equations is u (r1, r2) times delta (the queens q with signs f)
  struct Move{ int t,i,j,x,y,r1,r2,ri,rx,cnt,q[4]; double f[4],den,col[MU+1],Y[MU],Z[MU]; };
  auto partner=[&](const State&s,const Move*z,int t,int i){ if(z&&z->t==t){ if(i==z->i)return z->j; if(i==z->j)return z->i; if(i==z->x)return z->y; if(i==z->y)return z->x; } return (int)s.p[t][i]; };
  // 0: no such type, or no solution; 1: one solution (P); 2: a line, Y + rho Z
  auto propose=[&](const State&s,int t,int i,int j,Move&z,double*P)->int{ const int x=s.p[t][i],y=s.p[t][j]; if(i==j||x==j)return 0; for(int o=0;o<4;o++)if(o!=t&&(s.p[o][i]==j||s.p[o][x]==y))return 0;
    z.t=t;z.i=i;z.j=j;z.x=x;z.y=y;z.r1=s.row[t][i];z.r2=s.row[t][j]; auto put=[&](int q,double f){z.q[z.cnt]=q;z.f[z.cnt++]=f;}; z.cnt=0;
    if(z.r1>=0&&z.r2>=0){ for(int q=0;q<=n;q++)z.col[q]=s.M[q][z.r1]-s.M[q][z.r2]; put(j,1);put(x,-1);z.ri=z.r1;z.rx=z.r2; }                                              // (i,x),(j,y) -> (i,j),(x,y): row r1 changes by j-x, row r2 by x-j
    else { const int r=max(z.r1,z.r2); const bool zero=i==0||j==0; for(int q=0;q<=n;q++)z.col[q]=s.M[q][r]; put(zero?x:i,1);put(zero?y:j,1);put(z.r1>=0?i:j,-1);put(z.r1>=0?x:y,-1);z.ri=zero?-1:r;z.rx=zero?r:-1; }      // the pair of queen 0 has no equation of its own: one row changes
    double dc=0,dy=0,dz=0; for(int a=0;a<z.cnt;a++){dc+=z.f[a]*dot(t,z.col,z.q[a]);dy+=z.f[a]*dot(t,s.y,z.q[a]);dz+=z.f[a]*dot(t,s.z,z.q[a]);} z.den=1+dc; if(fabs(z.den)<1e-7)return 0; dy/=z.den;dz/=z.den; const double mu=s.mu-z.col[n]*dz,lam=s.lam-z.col[n]*dy;
    if(fabs(mu)>1e-7){ const double g=lam/mu; for(int q=0;q<n;q++)P[q]=s.y[q]-z.col[q]*dy-g*(s.z[q]-z.col[q]*dz); return 1; } if(fabs(lam)>1e-6)return 0; for(int q=0;q<n;q++){z.Y[q]=s.y[q]-z.col[q]*dy;z.Z[q]=s.z[q]-z.col[q]*dz;} return 2; };
  auto apply=[&](State&s,const Move&z){ double R[MU+1]={0}; for(int a=0;a<z.cnt;a++){ const int i=z.q[a]; const double f=z.f[a]/z.den; for(int q=0;q<=n;q++)R[q]+=f*(z.t==0?s.M[i][q]:z.t==1?s.M[N+i][q]:s.M[N+i][q]-s.M[i][q]); } for(int a=0;a<=n;a++){ const double f=z.col[a]; if(f!=0)for(int q=0;q<=n;q++)s.M[a][q]-=f*R[q]; } read(s);
    s.p[z.t][z.i]=z.j;s.p[z.t][z.j]=z.i;s.p[z.t][z.x]=z.y;s.p[z.t][z.y]=z.x; s.row[z.t][z.i]=s.row[z.t][z.j]=z.ri;s.row[z.t][z.x]=s.row[z.t][z.y]=z.rx; };
  // is this whole point a core of the type, and what does it weigh; floor: no interest below
  auto core=[&](const State&s,const Move*z,const int*X,double floor,double&w)->bool{ const int*Y=X+N; int D[MN],S[MN]; for(int i=0;i<N;i++){ if(!X[i]||!Y[i]||abs(X[i])>k||abs(Y[i])>k)return false; D[i]=abs(Y[i]-X[i]);S[i]=abs(X[i]+Y[i]); if(!inU(D[i])||(i>3&&!inV(S[i])))return false; }
    w=4.1*N; for(int i=0;i<N;i++)w+=lu[D[i]]+lv[S[i]]+lm[abs(X[i])]+lm[abs(Y[i])]; if(w<=floor)return false; int loose=0; for(int i=0;i<N;i++){ const int pd=partner(s,z,2,i); bool f=true; for(int j=0;j<N;j++){ f&=abs(X[i])!=abs(Y[j]); if(j<=i)continue; if(X[i]==X[j]||Y[i]==Y[j]||(D[i]==D[j]&&j!=pd)||(i>3&&S[i]==S[j]&&j!=s.p[3][i]))return false; } loose+=f; } w+=2*TU[loose/2]; return true; };
  auto point=[&](const State&s,const Move*z,const double*P,int*X,double&w)->bool{ for(int q=0;q<n;q++){ const double a=nearbyint(P[q]); if(fabs(a-P[q])>1e-5)return false; X[q]=(int)a; } return core(s,z,X,-1e300,w); };
  // the best core of the line Y + rho Z
  auto along=[&](const State&s,const Move&z,int*X,double&w)->bool{ double u=1e300; for(int q=0;q<n;q++){ const double a=fabs(z.Z[q]); if(a>1e-7)u=min(u,a); } int D[MU],O[MU]; double off=0; bool set=false; for(int q=0;q<n;q++){ const double a=z.Z[q]/u,b=nearbyint(a); if(fabs(a-b)>1e-5||fabs(b)>1e6)return false; D[q]=(int)b; if(!set&&abs(D[q])==1){set=true;off=(nearbyint(z.Y[q])-z.Y[q])*D[q];} } if(!set)return false;
    int a=-1<<29,b=1<<29; auto within=[&](long o,long d,long lim){ if(!d){ if(labs(o)>lim)a=1<<30; return; } const double x=(-lim-o)/(double)d,y=(lim-o)/(double)d; a=max(a,(int)ceil(min(x,y)));b=min(b,(int)floor(max(x,y))); };
    for(int q=0;q<n;q++){ const double x=z.Y[q]+off*D[q],r=nearbyint(x); if(fabs(x-r)>1e-5||fabs(r)>1e8)return false; O[q]=(int)r; within(O[q],D[q],k); if(a>b)return false; } for(int i=0;i<N;i++){ within((long)O[N+i]-O[i],D[N+i]-D[i],max(d0,d1)); if(i>3)within((long)O[N+i]+O[i],D[N+i]+D[i],max(s0,s1)); if(a>b)return false; }
    bool any=false; int P[MU]; w=-1e300; for(int g=a;g<=b;g++){ bool ok=true; for(int i=0;i<N&&ok;i++)ok=inU(O[N+i]-O[i]+g*(D[N+i]-D[i])); if(!ok)continue; for(int q=0;q<n;q++)P[q]=O[q]+g*D[q]; double v; if(core(s,&z,P,w,v)&&v>w){ w=v;any=true;copy(P,P+n,X); } } return any; };
  // how many conditions are broken; 0 for a core
  auto broken=[&](const State&s,const Move*z,const double*P)->double{ double V=0; for(int i=0;i<N;i++){ const double x=P[i],y=P[N+i],d=y-x,t=x+y; for(double a:{x,y}){ if(fabs(a-nearbyint(a))>1e-5)V+=.5; if(fabs(a)>k)V+=.3+min(1.,(fabs(a)-k)/k); else if(fabs(a)<.5)V+=.5; } if(fabs(d-nearbyint(d))>1e-5||!inU((int)nearbyint(d)))V+=.5; if(i>3&&(fabs(t-nearbyint(t))>1e-5||!inV((int)nearbyint(t))))V+=.5; } return V; };
  mutex mx; map<Q_,double> B; vector<State> E; double peak=-1e18; vector<long> roads; atomic<bool> enough{false}; atomic<long> born{0},tries{0},valid{0},way{0}; const auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto keep=[&](const int*X,double w){ Q_ q(N); for(int i=0;i<N;i++)q[i]={X[i],X[N+i]}; sort(q.begin(),q.end()); lock_guard<mutex> g(mx); B[q]=w; if(B.size()>20000){ vector<double> s; for(auto&z:B)s.push_back(z.second); nth_element(s.begin(),s.begin()+4000,s.end(),greater<double>()); const double x=s[4000]; for(auto i=B.begin();i!=B.end();)if(i->second<x)i=B.erase(i);else ++i; } };
  vector<thread> th; for(int id=0;id<TH;id++)th.emplace_back([&,id]{ Rng rg{(seed*1000003ull+id*7919ull+1)*0x9E3779B97F4A7C15ull|1}; for(int i=0;i<20;i++)rg(); const long LEN=LEN0?LEN0:id%2?1000:100,RF=RF0?RF0:id%2?2:40; State s; Move z; double P[MU]; int X[MU]; bool have=false; long round=0,a=0,b=0,w_=0;
    auto fresh=[&]{ for(;;){ for(int i=0;i<N;i++)s.p[3][i]=i<4?-1:i^1; bool ok=true; for(int t=0;t<3&&ok;t++){ int q[MN]; for(int tr=0;;tr++){ if(tr>200){ok=false;break;} for(int i=0;i<N;i++)q[i]=i; for(int i=N-1;i>0;i--)swap(q[i],q[rg.below(i+1)]); bool good=true; for(int i=0;i<N&&good;i+=2)for(int o=0;o<4;o++)if((o<t||o==3)&&s.p[o][q[i]]==q[i+1])good=false; if(!good)continue; for(int i=0;i<N;i+=2){s.p[t][q[i]]=q[i+1];s.p[t][q[i+1]]=q[i];} break; } } if(ok&&build(s))return; } };
    auto first=[&]()->bool{ while(el()<sec&&!enough){ fresh(); double V=1e9; for(int q=0,since=0;q<3000;q++){ w_++; const int kind=propose(s,rg.below(3),rg.below(N),rg.below(N),z,P); if(!kind)continue; double w; const bool hit=kind==2?along(s,z,X,w):point(s,&z,P,X,w); const double W=hit?0:kind==2?3:broken(s,&z,P); if(hit||W<=V||rg.unit()<exp((V-W)/VT)){ apply(s,z); V=W; if(hit){ s.w=w;copy(X,X+n,s.X);keep(X,w);s.from=++born; return true; } if(++since%60==0&&!build(s))break; } } } return false; };
    while(el()<sec&&!enough){ double hot=T0; round++; bool from_best=false; { lock_guard<mutex> g(mx); if(!E.empty()&&round%RF&&(!have||round%3==0||RF>2)){ s=E[rg.below(min<size_t>(E.size(),12))]; from_best=have=true; hot=T0*.4; } } if(!from_best&&(!have||round%RF==0)){ if(!first())break; have=true; }
      State best=s; double top=s.w; for(long q=0,since=0;q<LEN;q++){ if(!(q&63)&&el()>=sec)break; const double Te=hot*pow(T1/hot,(double)q/LEN); a++; const int kind=propose(s,rg.below(3),rg.below(N),rg.below(N),z,P); if(!kind)continue; double w; if(!(kind==2?along(s,z,X,w):point(s,&z,P,X,w)))continue; b++; if(w>=s.w||rg.unit()<exp((w-s.w)/Te)){ apply(s,z); s.w=w;copy(X,X+n,s.X); if(++since%60==0&&!build(s)){s=best;break;} if(w>best.w)best=s; if(w>top-15){ keep(X,w); top=max(top,w); } } }
      lock_guard<mutex> g(mx); if(best.w>peak+1e-6){peak=best.w;roads.clear();} if(best.w>peak-1e-6&&find(roads.begin(),roads.end(),best.from)==roads.end()){ roads.push_back(best.from); if(roads.size()>=WAYS)enough=true; } bool same=false; for(auto&y:E)same|=fabs(y.w-best.w)<1e-6; if(!same){ E.insert(upper_bound(E.begin(),E.end(),best,[](const State&x,const State&y){return x.w>y.w;}),best); if(E.size()>40)E.pop_back(); } }
    tries+=a;valid+=b;way+=w_; }); for(auto&t:th)t.join();
  vector<pair<double,Q_>> R; for(auto&z:B)R.push_back({z.second,z.first}); sort(R.rbegin(),R.rend()); fprintf(stderr,"%.1f s, best reached from %zu first cores of %ld; queens %d: steps to first cores %ld; steps %ld, cores among them %ld (%.1e); different %zu, best %.1f\n",el(),roads.size(),(long)born,N,(long)way,(long)tries,(long)valid,(double)valid/max(1L,(long)tries),R.size(),R.empty()?0:R[0].first);
  for(size_t i=0;i<R.size()&&i<show;i++){ printf("%.2f",R[i].first); for(auto&q:R[i].second)printf(" %d %d",q.first,q.second); puts(""); } }

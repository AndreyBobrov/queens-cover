// Even boards n = 2k (k odd) with n/2 queens. By Weakley (Queen Domination of Even Square Boards, 2022) such a placement on squares of one colour needs odd e, d with d^2+(k-1)e^2 = k(k^2+2)/3, 1<=d,e<=k;
// then the lines are known up to a choice of signs: s0+s2=n, |s0-s2|=2e, d0=s2+2, d2=s0+2, two extra sums a0+a2=n, |a0-a2|=2d. Rows and columns 2-k, 4-k .. k are used once each, the differences are all of
// i mod 4 below d_i, the sums those below s_i and a0, a2. Is there at least a fractional solution? Newton's method on the maximum-entropy dual; an impossible set makes the dual fall below 0, which proves it.
// usage: chetnye list K | chetnye test k [show]      show: prints the instance for the search
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std; typedef long long ll;
static ll root(ll x){ ll r=sqrtl((long double)x); while(r*r>x)r--; while((r+1)*(r+1)<=x)r++; return r; }
struct Set{ ll s0,s2,d0,d2,a0,a2; };
static vector<Set> sets(ll k,ll e,ll d){ vector<Set> R; for(int q=0;q<2;q++)for(int w=0;w<2;w++){ Set s; s.s0=q?k+e:k-e; s.s2=2*k-s.s0; s.a0=w?k+d:k-d; s.a2=2*k-s.a0; if(s.s0%4||(s.s2%4)!=2||(s.a0%4)||(s.a2%4)!=2)continue; s.d0=s.s2+2;s.d2=s.s0+2; if(s.d0%4||s.d2%4!=2)continue; bool had=false; for(auto&t:R)had|=t.s0==s.s0&&t.a0==s.a0; if(!had)R.push_back(s);} return R; }
static bool cand(ll k,ll&e,ll&d){ if(k%2==0)return false; __int128 T=(__int128)k*(k*k+2); if(T%3)return false; T/=3; for(ll e1=(ll)(k/sqrt(3.0))-3;e1<=(ll)(k/sqrt(3.0))+4;e1++){ if(e1<1||e1>k||e1%2==0)continue; __int128 D=T-(__int128)(k-1)*e1*e1; if(D<1||D>(__int128)k*k)continue; ll r=root((ll)D); if((__int128)r*r==D&&r%2){e=e1;d=r;return true;} } return false; }
// smallest value of the dual (proof of impossibility when <0) or a solution; prints the verdict
static int test(ll k,const Set&s,bool show){ vector<int> D,S; for(int i=-(int)s.d0+4;i<s.d0;i+=4)D.push_back(i); for(int i=-(int)s.d2+4;i<s.d2;i+=4)D.push_back(i); for(int i=-(int)s.s0+4;i<s.s0;i+=4)S.push_back(i); for(int i=-(int)s.s2+4;i<s.s2;i+=4)S.push_back(i); S.push_back(s.a0);S.push_back(s.a2); sort(D.begin(),D.end());sort(S.begin(),S.end());
  const int N=k; if((int)D.size()!=N||(int)S.size()!=N){ printf("sizes %zu %zu instead of %d\n",D.size(),S.size(),N); return -1; } if(show){ printf("%d",N); for(int x:D)printf(" %d",x); for(int x:S)printf(" %d",x); puts(""); return 0; }
  struct P{int c[4];}; vector<P> E; for(int i=0;i<N;i++)for(int j=0;j<N;j++){ if((S[j]-D[i])%2)continue; int x=(S[j]-D[i])/2,y=(S[j]+D[i])/2; if(x%2==0||y%2==0||x<2-k||x>k||y<2-k||y>k)continue; E.push_back({{i,N+j,2*N+(x+(int)k-2)/2,3*N+(y+(int)k-2)/2}}); }
  const int R=4*N,F=E.size(); const double mu=1e-9; vector<double> x(R,-.5*log((double)N)/2),g(R),L((size_t)R*R),z(F),dx(R),nx(R); auto dual=[&](const vector<double>&v){ double f=0; for(auto&p:E){ double t=v[p.c[0]]+v[p.c[1]]+v[p.c[2]]+v[p.c[3]]; f+=t>30?t:log1p(exp(t)); } for(double t:v)f-=t-.5*mu*t*t; return f; };
  double f=dual(x),res=1e9,ld=0; int it=0; for(;it<200;it++){ fill(g.begin(),g.end(),1.); fill(L.begin(),L.end(),0.); for(int i=0;i<R;i++){g[i]-=mu*x[i];L[(size_t)i*R+i]=mu;} for(auto&p:E){ double t=x[p.c[0]]+x[p.c[1]]+x[p.c[2]]+x[p.c[3]],q=1/(1+exp(-t)),w=q*(1-q); for(int a=0;a<4;a++){g[p.c[a]]-=q;for(int b=0;b<=a;b++)L[(size_t)p.c[a]*R+p.c[b]]+=w;} }
    res=0;for(double t:g)res=max(res,fabs(t)); if(res<1e-7||f<0)break; ld=0; for(int j=0;j<R;j++){ double*a=&L[(size_t)j*R]; for(int i=0;i<j;i++){ const double*b=&L[(size_t)i*R]; double y=a[i]; for(int t=0;t<i;t++)y-=a[t]*b[t]; a[i]=y/b[i]; } double y=a[j]; for(int t=0;t<j;t++)y-=a[t]*a[t]; a[j]=sqrt(max(y,1e-11)); }
    for(int i=0;i<R;i++){double y=g[i];const double*a=&L[(size_t)i*R];for(int t=0;t<i;t++)y-=a[t]*dx[t];dx[i]=y/a[i];} for(int i=R-1;i>=0;i--){dx[i]/=L[(size_t)i*R+i];const double y=dx[i],*a=&L[(size_t)i*R];for(int t=0;t<i;t++)dx[t]-=y*a[t];}
    double sl=0;for(int i=0;i<R;i++)sl+=g[i]*dx[i]; double st=1,nf=0; for(int h=0;h<40;h++){ for(int i=0;i<R;i++)nx[i]=x[i]+st*dx[i]; nf=dual(nx); if(nf<=f-1e-4*st*sl)break; st*=.5; } if(st==1)for(int h=0;h<30&&nf>=0;h++){ vector<double> y(R); for(int i=0;i<R;i++)y[i]=x[i]+2*st*dx[i]; double t=dual(y); if(t>=nf)break; nf=t;st*=2;nx=y; } if(f-nf<1e-10&&res<1e-5)break; x=nx; f=nf; }
  double lo[4],hi[4],sp=0; for(int b=0;b<4;b++){lo[b]=*min_element(x.begin()+b*N,x.begin()+(b+1)*N);hi[b]=*max_element(x.begin()+b*N,x.begin()+(b+1)*N);sp=max(sp,hi[b]-lo[b]);}
  printf("n=%lld k=%lld s0=%lld s2=%lld a0=%lld a2=%lld pairs %d: %s, dual %.3g, violation %.1e, span %.0f, steps %d\n",2*k,k,s.s0,s.s2,s.a0,s.a2,F,f<0?"IMPOSSIBLE (proved in floating point)":res<1e-5?"a fractional solution exists":"undecided",f,res,sp,it); fflush(stdout); return f<0?1:0; }
int main(int ac,char**av){ if(ac<3)return 2; if(!strcmp(av[1],"list")){ const ll K=atoll(av[2]); for(ll k=1;k<=K;k+=2){ ll e,d; if(cand(k,e,d))printf("n=%lld k=%lld e=%lld d=%lld sets %zu\n",2*k,k,e,d,sets(k,e,d).size()); } return 0; }
  const ll k=atoll(av[2]); ll e,d; if(!cand(k,e,d)){puts("not a candidate");return 1;} for(auto&s:sets(k,e,d))test(k,s,ac>3); }

// The task of otzhig2.cpp without rejected moves: a bijection between the difference labels U and the sum labels V (same parity) so that (u+v)/2 and
// |u-v|/2 give every magnitude 1..k twice (less what the core uses). Half-turn symmetry only. The method is that of skachki90.cpp.
// args: seed seconds T eta [odd].   odd: labels are doubled and u/2+v/2 must be odd (placements on odd rows and columns, n=4k+3)
// stdin: r U_1..U_r V_1..V_r [n A_1..A_n [c u v u v .. g_1..g_k]]   (A = magnitudes used by the core, one entry per use; then c allowed pairs and
//        starting multipliers, both taken from the fractional solution)
#pragma GCC optimize("O3,fast-math")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <chrono>
#include <random>
#include <algorithm>
#include <unordered_set>
using namespace std; typedef int16_t sh;
int main(int argc,char**argv){ uint64_t seed=strtoull(argv[1],0,10); double lim=atof(argv[2]),T=argc>3?atof(argv[3]):0.6,eta=argc>4?atof(argv[4]):0.05; const bool odd=argc>5&&argv[5][0]=='o'; const double GS=getenv("GS")?atof(getenv("GS")):0.7; auto cl=[&](int x,int f){return odd?((x/2)&1)^f:x&1;}; mt19937_64 rg(seed*7919+13); const int U=256; const sh INF=20000;
  int r; if(scanf("%d",&r)!=1) return 2; vector<int>P(r),Q(r); int N=0; for(int&x:P){if(scanf("%d",&x)!=1) return 2; N=max(N,x+1);} for(int&x:Q){if(scanf("%d",&x)!=1) return 2; N=max(N,x+1);} int na=0; if(scanf("%d",&na)!=1) na=0; const int k=r+na/2; vector<int> want(max(N,k)+2,0); for(int m=1;m<=k;m++) want[m]=2; for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1) return 2; want[x]--;} N=max(N,k);
  int nc=0; if(scanf("%d",&nc)!=1) nc=0; vector<vector<char>> may; if(nc){may.assign(N+1,vector<char>(N+1,0)); for(int i=0,x,y;i<nc;i++){if(scanf("%d %d",&x,&y)!=2) return 2; may[x][y]=1;}} vector<float> g0(N+1,0.f); for(int m=1;m<=k&&nc;m++) if(scanf("%f",&g0[m])!=1) return 2;
  auto by=[&](int f){return [&,f](int a,int b){return cl(a,f)!=cl(b,f)?cl(a,f)<cl(b,f):a<b;};}; sort(P.begin(),P.end(),by(0)); sort(Q.begin(),Q.end(),by(1)); int ne=0,nq=0; for(int x:P) ne+=!cl(x,0); for(int x:Q) nq+=!cl(x,1); if(ne!=nq){puts("BADPARITY");return 2;}
  // both[m]: (difference label, sum label), as indices, whose pair contains the magnitude m
  vector<vector<pair<sh,sh>>> both(N+1); for(int i=0;i<r;i++) for(int j=0;j<r;j++) if(cl(P[i],0)==cl(Q[j],1)&&(!nc||may[P[i]][Q[j]])){ both[(P[i]+Q[j])/2].push_back({(sh)i,(sh)j}); both[abs(P[i]-Q[j])/2].push_back({(sh)i,(sh)j}); }
  vector<int> own(r),at(r); for(int i=0;i<r;i++) own[i]=i; shuffle(own.begin(),own.begin()+ne,rg); shuffle(own.begin()+ne,own.end(),rg); // own[i]: sum index held by pair i, at: its inverse
  const int h=r,he=ne,W=(h+15)&~15; vector<int> X(W,0),Y(W,0),e(N+1,0),a(N+1); vector<sh> hi(W,0),lo(W,0),Xs(W,0),Ys(W,0),R(W,0),tmp(W),cor(W); vector<float> g(g0); for(float&x:g) x=max(-12.f,min(12.f,(float)(-GS*T*x))); vector<int> acc(N+1,0); vector<sh> S(W*h,INF);
  auto put=[&](int i,int q){own[i]=q;at[q]=i;const int x=P[i],y=Q[q];X[i]=Xs[i]=x;Y[i]=Ys[i]=y;hi[i]=(x+y)/2;lo[i]=abs(x-y)/2;}; for(int m=0;m<=N;m++) e[m]=-want[m]; for(int i=0;i<h;i++){put(i,own[i]);e[hi[i]]++;e[lo[i]]++;}
  auto aof=[&](int m){return (int)lrintf(U*(1+g[m]))+2*U*e[m];}; auto setR=[&]{ const int*A=a.data(); for(int i=0;i<h;i++) R[i]=4*U-A[hi[i]]-A[lo[i]]; }; // removing m costs 1-2e-g = 2-(1+2e+g)
  auto row=[&](int i){ // prices of all exchanges of pair i with the pairs of its class
    const int from=i<he?0:he,to=i<he?he:h,xi=X[i],yi=Y[i]; const sh xs=xi,ys=yi,hs=hi[i],ls=lo[i]; const sh*Hp=hi.data(),*Lp=lo.data(); const int*A=a.data(); sh*o=tmp.data(),*co=cor.data();
    { const sh*P=Ys.data(),*Q=Xs.data(); const int*Pi=Y.data(),*Qi=X.data();
      #pragma GCC ivdep
      for(int j=from;j<to;j++){ sh w1=(sh)(xs+P[j])>>1,w2=(sh)abs((sh)(xs-P[j]))>>1,w3=(sh)(ys+Q[j])>>1,w4=(sh)abs((sh)(ys-Q[j]))>>1,H=Hp[j],l=Lp[j]; co[j]=(sh)((w1==w2)+(w3==w4)+(hs==ls)+(H==l)+(w1==w3)+(w1==w4)+(w2==w3)+(w2==w4)+(hs==H)+(hs==l)+(ls==H)+(ls==l)
          -(w1==hs)-(w1==ls)-(w1==H)-(w1==l)-(w2==hs)-(w2==ls)-(w2==H)-(w2==l)-(w3==hs)-(w3==ls)-(w3==H)-(w3==l)-(w4==hs)-(w4==ls)-(w4==H)-(w4==l)); }
      #pragma GCC ivdep
      for(int j=from;j<to;j++) o[j]=(sh)(A[(xi+Pi[j])>>1]+A[abs(xi-Pi[j])>>1]+A[(yi+Qi[j])>>1]+A[abs(yi-Qi[j])>>1]+2*U*co[j]);
      if(nc){ const char*mi=may[xi].data(); for(int j=from;j<to;j++) o[j]+=1500*(!mi[Pi[j]]+!may[Qi[j]][yi]); } // an unlikely pair costs about 6 more
      for(int j=i+1;j<to;j++) S[i*W+j]=o[j]; for(int j=from;j<i;j++) S[j*W+i]=o[j]; } };
  auto rebuild=[&]{ for(int m=0;m<=N;m++) a[m]=aof(m); setR(); for(int i=0;i<h;i++) row(i); }; rebuild();
  const int NT=1<<15; vector<sh> noise(NT+4096+W); { uniform_real_distribution<double> un(1e-12,1); for(auto&x:noise) x=(sh)lrint(max(-4000.,min(4000.,U*T*log(-log(un(rg)))))); } // minus T times a Gumbel variable
  int cost=0,best=1<<30; for(int m=0;m<=N;m++) cost+=e[m]*e[m]; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; double hist[24]={0}; unordered_set<uint64_t> seen; int ns=0,nu=0;
  auto mix=[](uint64_t z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);};
  for(uint64_t it=0;;it++){ if(cost==0){printf("FOUND it=%llu sec=%.2f low=%zu\n",(unsigned long long)it,el(),seen.size());for(int i=0;i<h;i++)printf("%d %d\n",X[i],Y[i]);return 0;}
    if((it&1023)==0&&el()>lim){ double t=0;for(double x:hist)t+=x;printf("NONE best=%d it=%llu T=%.2f ln p(cost 4,6,..):",best,(unsigned long long)it,T);for(int i=2;i<12;i++)printf(" %.1f",hist[i]?log(hist[i]/t):-99.);printf(" low states %zu\n",seen.size());return 1; }
    const sh*nz=&noise[(rg()>>20)&(NT-1)],*Rp=R.data(); int bv=1<<30,bi=0; auto nrow=[&](int i){return nz+((i*61)&4095);};
    for(int i=0;i<h;i++){ const int to=i<he?he:h; if(i+1>=to) continue; const sh*s=&S[i*W],*n=nrow(i); sh m=32000; for(int j=i+1;j<to;j++){sh v=(sh)(s[j]+Rp[j]+n[j]);m=v<m?v:m;} int q=m+R[i]; if(q<bv){bv=q;bi=i;} }
    const int to=bi<he?he:h; int bj=-1,m=1<<30; {const sh*s=&S[bi*W],*n=nrow(bi); for(int j=bi+1;j<to;j++){int v=(sh)(s[j]+Rp[j]+n[j]);if(v<m){m=v;bj=j;}}}
    const int i=bi,j=bj,x=X[i],u=Y[j],y=X[j],v=Y[i],qi=own[i],qj=own[j]; // new pairs (x,u) and (y,v)
    const int ch[8]={hi[i],lo[i],hi[j],lo[j],(x+u)/2,abs(x-u)/2,(y+v)/2,abs(y-v)/2}; for(int q=0;q<8;q++){int M=ch[q],d=q<4?-1:1;cost+=1+2*d*e[M];e[M]+=d;} put(i,qj); put(j,qi);
    for(int q=0;q<8;q++){ const int M=ch[q],na=aof(M),dl=na-a[M]; if(!dl) continue; a[M]=na; for(auto&p:both[M]){ int ci=p.first,di=at[p.second]; if(ci==di) continue; int lo_=min(ci,di),hi_=max(ci,di); S[lo_*W+hi_]+=(sh)dl; } }
    row(i); row(j); setR(); if(cost<best) best=cost; hist[min(cost/2,23)]++; if(cost<=8){ uint64_t q=0; for(int p=0;p<h;p++) q+=mix((uint64_t)X[p]*4096+Y[p]+0x9e37); if(seen.size()<20000000) seen.insert(q); }
    if((it&3)==0){ for(int M=0;M<=N;M++) acc[M]+=e[M]; if(++ns==100){ double et=nc?2*eta:max(2*eta,1.0/(1+0.05*nu)); nu++; for(int M=0;M<=N;M++){g[M]=min(12.f,max(-12.f,g[M]+(float)(et*acc[M]/ns)));acc[M]=0;} ns=0; rebuild(); } } } }

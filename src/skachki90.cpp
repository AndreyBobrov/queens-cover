// The task of otzhig90.cpp without rejected moves: split the labels L into pairs {u,v} (same parity) so that (u+v)/2 and |u-v|/2 give every
// magnitude of M exactly once. The price of every exchange between two pairs is kept in a table and updated after each move. A move is drawn with
// probability proportional to exp(-price/T) (Gumbel noise added to the prices). The multiplier of each magnitude is learned as in otzhig2.cpp.
// Prices are integers in units of 1/256 so that the table stays exact and fits the fast cache.
// args: seed seconds T eta.  stdin: r L_1..L_r M_1..M_r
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
int main(int argc,char**argv){ uint64_t seed=strtoull(argv[1],0,10); double lim=atof(argv[2]),T=argc>3?atof(argv[3]):0.6,eta=argc>4?atof(argv[4]):0.05; mt19937_64 rg(seed*7919+13); const int U=256; const sh INF=20000;
  int r; if(scanf("%d",&r)!=1) return 2; vector<int>L(r); int N=0; for(int&x:L){if(scanf("%d",&x)!=1) return 2; N=max(N,x+1);} vector<int> want(2*N+2,0); for(int i=0,x;i<r;i++){if(scanf("%d",&x)!=1) return 2; if(x>=N) return 2; want[x]=1;}
  sort(L.begin(),L.end(),[](int a,int b){return (a&1)!=(b&1)?(a&1)<(b&1):a<b;}); int ne=0; for(int x:L) ne+=!(x&1); if(ne&1){puts("BADPARITY");return 2;}
  // both[m]: label pairs that contain the magnitude m, in a fixed list
  vector<vector<pair<sh,sh>>> both(N+1); for(int i=0;i<r;i++) for(int j=i+1;j<r;j++) if(!((L[i]^L[j])&1)){ both[(L[i]+L[j])/2].push_back({(sh)L[i],(sh)L[j]}); both[abs(L[i]-L[j])/2].push_back({(sh)L[i],(sh)L[j]}); }
  shuffle(L.begin(),L.begin()+ne,rg); shuffle(L.begin()+ne,L.end(),rg);
  const int h=r/2,he=ne/2,W=(h+15)&~15; vector<int> X(W,0),Y(W,0),e(N+1,0),a(N+1); vector<sh> hi(W,0),lo(W,0),Xs(W,0),Ys(W,0),R(W,0),tmp(W),cor(W); vector<int> pos(N+1,0); vector<float> g(N+1,0.f); vector<int> acc(N+1,0); vector<sh> S[2]={vector<sh>(W*h,INF),vector<sh>(W*h,INF)};
  auto put=[&](int i,int x,int y){X[i]=Xs[i]=x;Y[i]=Ys[i]=y;pos[x]=2*i;pos[y]=2*i+1;hi[i]=(x+y)/2;lo[i]=abs(x-y)/2;}; for(int m=0;m<=N;m++) e[m]=-want[m]; for(int i=0;i<h;i++){put(i,L[2*i],L[2*i+1]);e[hi[i]]++;e[lo[i]]++;}
  auto aof=[&](int m){return (int)lrintf(U*(1+g[m]))+2*U*e[m];}; auto setR=[&]{ const int*A=a.data(); for(int i=0;i<h;i++) R[i]=4*U-A[hi[i]]-A[lo[i]]; }; // removing m costs 1-2e-g = 2-(1+2e+g)
  auto row=[&](int i){ // prices of all exchanges of pair i with the pairs of its class
    const int from=i<he?0:he,to=i<he?he:h,xi=X[i],yi=Y[i]; const sh xs=xi,ys=yi,hs=hi[i],ls=lo[i]; const sh*Hp=hi.data(),*Lp=lo.data(); const int*A=a.data(); sh*o=tmp.data(),*co=cor.data();
    for(int z=0;z<2;z++){ const sh*P=z?Ys.data():Xs.data(),*Q=z?Xs.data():Ys.data(); const int*Pi=z?Y.data():X.data(),*Qi=z?X.data():Y.data();
      #pragma GCC ivdep
      for(int j=from;j<to;j++){ sh w1=(sh)(xs+P[j])>>1,w2=(sh)abs((sh)(xs-P[j]))>>1,w3=(sh)(ys+Q[j])>>1,w4=(sh)abs((sh)(ys-Q[j]))>>1,H=Hp[j],l=Lp[j]; co[j]=(sh)((w1==w3)+(w1==w4)+(w2==w3)+(w2==w4)+(hs==H)+(hs==l)+(ls==H)+(ls==l)
          -(w1==hs)-(w1==ls)-(w1==H)-(w1==l)-(w2==hs)-(w2==ls)-(w2==H)-(w2==l)-(w3==hs)-(w3==ls)-(w3==H)-(w3==l)-(w4==hs)-(w4==ls)-(w4==H)-(w4==l)); }
      #pragma GCC ivdep
      for(int j=from;j<to;j++) o[j]=(sh)(A[(xi+Pi[j])>>1]+A[abs(xi-Pi[j])>>1]+A[(yi+Qi[j])>>1]+A[abs(yi-Qi[j])>>1]+2*U*co[j]);
      for(int j=i+1;j<to;j++) S[z][i*W+j]=o[j]; for(int j=from;j<i;j++) S[z][j*W+i]=o[j]; } };
  auto rebuild=[&]{ for(int m=0;m<=N;m++) a[m]=aof(m); setR(); for(int i=0;i<h;i++) row(i); }; rebuild();
  const int NT=1<<15; vector<sh> noise(NT+4096+W); { uniform_real_distribution<double> un(1e-12,1); for(auto&x:noise) x=(sh)lrint(max(-4000.,min(4000.,U*T*log(-log(un(rg)))))); } // minus T times a Gumbel variable
  int cost=0,best=1<<30; for(int m=0;m<=N;m++) cost+=e[m]*e[m]; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; double hist[24]={0}; unordered_set<uint64_t> seen; int ns=0,nu=0;
  auto mix=[](uint64_t z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);};
  for(uint64_t it=0;;it++){ if(cost==0){printf("FOUND it=%llu sec=%.2f low=%zu\n",(unsigned long long)it,el(),seen.size());for(int i=0;i<h;i++)printf("%d %d\n",X[i],Y[i]);return 0;}
    if((it&1023)==0&&el()>lim){ double t=0;for(double x:hist)t+=x;printf("NONE best=%d it=%llu T=%.2f ln p(cost 4,6,..):",best,(unsigned long long)it,T);for(int i=2;i<12;i++)printf(" %.1f",hist[i]?log(hist[i]/t):-99.);printf(" low states %zu\n",seen.size());return 1; }
    const sh*nz=&noise[(rg()>>20)&(NT-1)],*Rp=R.data(); int bv=1<<30,bi=0,bz=0; auto nrow=[&](int z,int i){return nz+(((z*h+i)*61)&4095);};
    for(int z=0;z<2;z++) for(int i=0;i<h;i++){ const int to=i<he?he:h; if(i+1>=to) continue; const sh*s=&S[z][i*W],*n=nrow(z,i); sh m=32000; for(int j=i+1;j<to;j++){sh v=(sh)(s[j]+Rp[j]+n[j]);m=v<m?v:m;} int q=m+R[i]; if(q<bv){bv=q;bi=i;bz=z;} }
    const int to=bi<he?he:h; int bj=-1,m=1<<30; {const sh*s=&S[bz][bi*W],*n=nrow(bz,bi); for(int j=bi+1;j<to;j++){int v=(sh)(s[j]+Rp[j]+n[j]);if(v<m){m=v;bj=j;}}}
    const int i=bi,j=bj,x=X[i],y=Y[i],u=bz?Y[j]:X[j],v=bz?X[j]:Y[j]; // new pairs {x,u} and {y,v}
    const int ch[8]={hi[i],lo[i],hi[j],lo[j],(x+u)/2,abs(x-u)/2,(y+v)/2,abs(y-v)/2}; for(int q=0;q<8;q++){int M=ch[q],d=q<4?-1:1;cost+=1+2*d*e[M];e[M]+=d;} put(i,x,u); put(j,y,v);
    for(int q=0;q<8;q++){ const int M=ch[q],na=aof(M),dl=na-a[M]; if(!dl) continue; a[M]=na; for(auto&p:both[M]){ int c=pos[p.first],d=pos[p.second],ci=c>>1,di=d>>1; if(ci==di) continue; int lo_=min(ci,di),hi_=max(ci,di); S[(c^d)&1][lo_*W+hi_]+=(sh)dl; } }
    row(i); row(j); setR(); if(cost<best) best=cost; hist[min(cost/2,23)]++; if(cost<=8){ uint64_t q=0; for(int p=0;p<h;p++) q+=mix((uint64_t)min(X[p],Y[p])*4096+max(X[p],Y[p])+0x9e37); if(seen.size()<20000000) seen.insert(q); }
    if((it&3)==0){ for(int M=0;M<=N;M++) acc[M]+=e[M]; if(++ns==100){ double et=max(2*eta,1.0/(1+0.05*nu)); nu++; for(int M=0;M<=N;M++){g[M]=min(12.f,max(-12.f,g[M]+(float)(et*acc[M]/ns)));acc[M]=0;} ns=0; rebuild(); } } } }

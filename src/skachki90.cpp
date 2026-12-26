// The task of otzhig90.cpp without rejected moves: split the labels L into pairs {u,v} (same parity) so that (u+v)/2 and |u-v|/2 give every
// magnitude of M exactly once. The price of every exchange between two pairs is kept in a table and updated after each move. A move is drawn with
// probability proportional to exp(-price/T) (Gumbel noise added to the prices); a pair that was just broken may not return for a few steps.
// The multiplier of each magnitude is learned as in otzhig2.cpp.
// args: seed seconds T eta [tabu].  stdin: r L_1..L_r M_1..M_r
#pragma GCC optimize("O3,fast-math")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <vector>
#include <deque>
#include <chrono>
#include <random>
#include <algorithm>
#include <unordered_set>
using namespace std;
int main(int argc,char**argv){ uint64_t seed=strtoull(argv[1],0,10); double lim=atof(argv[2]); float T=argc>3?atof(argv[3]):0.6; double eta=argc>4?atof(argv[4]):0.05; int tt=argc>5?atoi(argv[5]):8; mt19937_64 rg(seed*7919+13);
  int r; if(scanf("%d",&r)!=1) return 2; vector<int>L(r); int N=0; for(int&x:L){if(scanf("%d",&x)!=1) return 2; N=max(N,x+1);} vector<int> want(2*N+2,0); for(int i=0,x;i<r;i++){if(scanf("%d",&x)!=1) return 2; if(x>=N) return 2; want[x]=1;}
  sort(L.begin(),L.end(),[](int a,int b){return (a&1)!=(b&1)?(a&1)<(b&1):a<b;}); int ne=0; for(int x:L) ne+=!(x&1); if(ne&1){puts("BADPARITY");return 2;} shuffle(L.begin(),L.begin()+ne,rg); shuffle(L.begin()+ne,L.end(),rg);
  const int h=r/2,he=ne/2,W=(h+7)&~7; vector<int> X(W,0),Y(W,0),hi(W,0),lo(W,0),e(N+1,0),pos(2*N+2,-1); vector<float> a(N+1),R(W,0.f),g(N+1,0.f); vector<int64_t> acc(N+1,0); const float INF=1e9f,TB=1e5f; vector<float> S[2]={vector<float>(W*h,INF),vector<float>(W*h,INF)};
  for(int m=0;m<=N;m++) e[m]=-want[m]; for(int i=0;i<h;i++){X[i]=L[2*i];Y[i]=L[2*i+1];pos[X[i]]=2*i;pos[Y[i]]=2*i+1;hi[i]=(X[i]+Y[i])/2;lo[i]=abs(X[i]-Y[i])/2;e[hi[i]]++;e[lo[i]]++;}
  vector<vector<char>> tb(N+1,vector<char>(N+1,0)); struct Q{uint64_t t;int u,v;}; deque<Q> tq; auto aof=[&](int m){return 1+2*e[m]+g[m];};
  auto setR=[&]{ for(int i=0;i<h;i++) R[i]=2-2*(e[hi[i]]+e[lo[i]])-g[hi[i]]-g[lo[i]]; };
  static int b1[2048],b2[2048]; vector<float> tmp(W);
  auto row=[&](int i){ // prices of all exchanges of pair i with the pairs of its class
    int from=i<he?0:he,to=i<he?he:h; const int xi=X[i],yi=Y[i],hi_=hi[i],lo_=lo[i]; const int*Xp=X.data(),*Yp=Y.data(),*Hp=hi.data(),*Lp=lo.data(); const float*A=a.data();
    for(int z=0;z<2;z++){ float*o=tmp.data(); const int*P=z?Yp:Xp,*Qp=z?Xp:Yp;
      #pragma GCC ivdep
      for(int j=from;j<to;j++){ int w1=(xi+P[j])>>1,w2=abs(xi-P[j])>>1,w3=(yi+Qp[j])>>1,w4=abs(yi-Qp[j])>>1,H=Hp[j],l=Lp[j]; int c=(w1==w3)+(w1==w4)+(w2==w3)+(w2==w4)+(hi_==H)+(hi_==l)+(lo_==H)+(lo_==l)
          -(w1==hi_)-(w1==lo_)-(w1==H)-(w1==l)-(w2==hi_)-(w2==lo_)-(w2==H)-(w2==l)-(w3==hi_)-(w3==lo_)-(w3==H)-(w3==l)-(w4==hi_)-(w4==lo_)-(w4==H)-(w4==l); o[j]=A[w1]+A[w2]+A[w3]+A[w4]+2*c; }
      const char*t1=tb[xi].data(),*t2=tb[yi].data(); for(int j=from;j<to;j++) if(j!=i){ float v=o[j]+TB*(t1[P[j]]+t2[Qp[j]]); if(i<j) S[z][i*W+j]=v; else S[z][j*W+i]=v; } } };
  auto rebuild=[&]{ for(int m=0;m<=N;m++) a[m]=aof(m); setR(); for(int i=0;i<h;i++) row(i); }; rebuild();
  const int NT=1<<15; vector<float> noise(NT+8192); { uniform_real_distribution<double> un(1e-12,1); for(auto&x:noise) x=(float)(T*log(-log(un(rg)))); } // minus T times a Gumbel variable
  int cost=0,best=1<<30; for(int m=0;m<=N;m++) cost+=e[m]*e[m]; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; double hist[24]={0}; unordered_set<uint64_t> seen; uint64_t low=0; int ns=0,nu=0;
  auto mix=[](uint64_t z){z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;return z^(z>>31);}; auto out=[&](uint64_t it){printf("FOUND it=%llu sec=%.2f low=%zu\n",(unsigned long long)it,el(),seen.size());for(int i=0;i<h;i++)printf("%d %d\n",X[i],Y[i]);};
  auto toggle=[&](int u,int v,float d){ int p=pos[u],q=pos[v]; if(p<0||q<0||(p>>1)==(q>>1)) return; int i=min(p>>1,q>>1),j=max(p>>1,q>>1); S[(p^q)&1][i*W+j]+=d; };
  for(uint64_t it=0;;it++){ if(cost==0){out(it);return 0;}
    if((it&1023)==0&&el()>lim){ double t=0;for(double x:hist)t+=x;printf("NONE best=%d it=%llu T=%.2f ln p(cost 4,6,..):",best,(unsigned long long)it,T);for(int i=2;i<12;i++)printf(" %.1f",hist[i]?log(hist[i]/t):-99.);printf(" low states %zu\n",seen.size());return 1; }
    while(!tq.empty()&&tq.front().t<=it){ auto q=tq.front(); tq.pop_front(); tb[q.u][q.v]--; tb[q.v][q.u]--; toggle(q.u,q.v,-TB); }
    const float*nz=&noise[(rg()>>20)&(NT-1)]; float bv=INF; int bi=-1,bz=0; size_t off=0,bo=0;
    for(int z=0;z<2;z++) for(int i=0;i<h;i++){ int to=i<he?he:h; if(i+1>=to) continue; const float*s=&S[z][i*W],*n=nz+((off*61)&4095),*Rp=R.data(); float m=INF; for(int j=i+1;j<to;j++){float v=s[j]+Rp[j]+n[j];m=v<m?v:m;} m+=R[i]; if(m<bv){bv=m;bi=i;bz=z;bo=(off*61)&4095;} off++; }
    if(bi<0||bv>TB/2) continue; int to=bi<he?he:h,bj=-1; float m=INF; {const float*s=&S[bz][bi*W],*n=nz+bo; for(int j=bi+1;j<to;j++){float v=s[j]+R[j]+n[j];if(v<m){m=v;bj=j;}}}
    int i=bi,j=bj,x=X[i],y=Y[i],u=bz?Y[j]:X[j],v=bz?X[j]:Y[j]; // new pairs {x,u} and {y,v}
    int ch[8]={hi[i],lo[i],hi[j],lo[j],(x+u)/2,abs(x-u)/2,(y+v)/2,abs(y-v)/2},d[8]={-1,-1,-1,-1,1,1,1,1}; for(int q=0;q<8;q++){int M=ch[q];cost+=1+2*d[q]*e[M];e[M]+=d[q];}
    int X2=X[j],Y2=Y[j]; X[i]=x;Y[i]=u;X[j]=y;Y[j]=v; pos[x]=2*i;pos[u]=2*i+1;pos[y]=2*j;pos[v]=2*j+1; for(int p:{i,j}){hi[p]=(X[p]+Y[p])/2;lo[p]=abs(X[p]-Y[p])/2;}
    for(int q=0;q<8;q++){ int M=ch[q]; float na=aof(M),dl=na-a[M]; if(dl==0) continue; a[M]=na; if(M==0) continue; for(int s=max(1,2*M-N+1);s<M;s++) toggle(s,2*M-s,dl); for(int s=1;s+2*M<N;s++) toggle(s,s+2*M,dl); }
    if(tt>0){ tb[x][y]++;tb[y][x]++;tb[X2][Y2]++;tb[Y2][X2]++; uint64_t t=it+1+tt+rg()%(tt+1); auto ins=[&](Q q){auto p=tq.end();while(p!=tq.begin()&&prev(p)->t>q.t)--p;tq.insert(p,q);}; ins({t,x,y}); ins({t,X2,Y2}); }
    row(i); row(j); setR(); if(cost<best) best=cost; hist[min(cost/2,23)]++; if(cost<=8){ uint64_t q=0; for(int p=0;p<h;p++) q+=mix((uint64_t)min(X[p],Y[p])*4096+max(X[p],Y[p])+0x9e37); if(seen.size()<20000000) seen.insert(q); }
    for(int M=0;M<=N;M++) acc[M]+=e[M]; if(++ns==200){ double et=max(eta,1.0/(1+0.05*nu)); nu++; for(int M=0;M<=N;M++){g[M]+=(float)(et*acc[M]/ns);acc[M]=0;} ns=0; rebuild(); } } }

// Half-turn placements assembled from two parts. A pair (u,v) joins labels of one parity, so the pairs split into the larger class (odd labels,
// about 79%) and the smaller class (even labels). The smaller class only reaches the magnitudes near the centre. Stage 1 looks for a bijection of the
// larger class that uses every far magnitude exactly as often as needed and no near magnitude too often. Stage 2 fills what is left with the smaller
// class, which is a small problem of its own. The search rule is that of skachki2.cpp.
// args: seed seconds T1 eta T2 steps2 kappa.  stdin: r U.. V.. n A.. c u v .. g_1..g_k  s_1..s_k   (s = mean use of a magnitude by the smaller class)
#pragma GCC optimize("O3,fast-math")
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <vector>
#include <chrono>
#include <random>
#include <algorithm>
using namespace std; typedef int16_t sh; static mt19937_64 rg; static const int U=256; static const sh INF=20000;
struct Eng{ int h,N,W; double T,eta; vector<int> P,Q,X,Y,c,A,K2,cap; vector<char> hard; vector<float> tau,g; vector<double> acc; vector<sh> hi,lo,Xs,Ys,R,tmp,cor,S,noise; vector<int> own,at; vector<vector<pair<sh,sh>>> both; const vector<vector<char>>*may; int bad=0,ns=0; uint64_t it=0; double upd=100;
  // P,Q: labels of one parity; cap: how often a magnitude may be used; hard: it must be used exactly that often; tau: wanted mean; kap: strength
  void init(const vector<int>&p,const vector<int>&q,int n,const vector<int>&cp,const vector<char>&hd,const vector<float>&ta,const vector<float>&g0,const vector<float>&kap,double t,double e,const vector<vector<char>>*m){
    P=p;Q=q;h=P.size();N=n;W=(h+15)&~15;T=t;eta=e;may=m;cap=cp;hard=hd;tau=ta;g=g0;X.assign(W,0);Y=X;c.assign(N+1,0);A=c;K2=c;acc.assign(N+1,0);hi.assign(W,0);lo=hi;Xs=hi;Ys=hi;R=hi;tmp=hi;cor=hi;S.assign((size_t)W*h,INF);own.resize(h);at.resize(h);both.assign(N+1,{});it=0;ns=0;
    for(int z=0;z<=N;z++)K2[z]=(int)lrint(2*U*(hard[z]?1.0:kap[z])); for(int i=0;i<h;i++)for(int j=0;j<h;j++)if((*may)[P[i]][Q[j]]){both[(P[i]+Q[j])/2].push_back({(sh)i,(sh)j});both[abs(P[i]-Q[j])/2].push_back({(sh)i,(sh)j});}
    noise.resize((1<<15)+4096+W);uniform_real_distribution<double> un(1e-12,1);for(auto&x:noise)x=(sh)lrint(max(-4000.,min(4000.,U*T*log(-log(un(rg)))))); restart(); }
  void restart(){ for(int i=0;i<h;i++)own[i]=i; // random start on plausible pairs as far as possible
    shuffle(own.begin(),own.end(),rg); for(int t=0;t<60*h;t++){int i=rg()%h,j=rg()%h;auto ok=[&](int a,int b){return (int)(*may)[P[a]][Q[own[b]]];};if(ok(i,j)+ok(j,i)>=ok(i,i)+ok(j,j))swap(own[i],own[j]);}
    fill(c.begin(),c.end(),0);for(int i=0;i<h;i++){put(i,own[i]);c[hi[i]]++;c[lo[i]]++;}bad=0;for(int m=0;m<=N;m++)bad+=viol(m);rebuild(); }
  int viol(int m)const{return hard[m]?abs(c[m]-cap[m]):max(0,c[m]-cap[m]);}
  void put(int i,int q){own[i]=q;at[q]=i;int x=P[i],y=Q[q];X[i]=Xs[i]=x;Y[i]=Ys[i]=y;hi[i]=(x+y)/2;lo[i]=abs(x-y)/2;}
  int aof(int m)const{return (int)lrintf(K2[m]*(c[m]-tau[m]+.5f)+U*g[m]);} void setR(){const int*a=A.data(),*k=K2.data();for(int i=0;i<h;i++)R[i]=(sh)(k[hi[i]]+k[lo[i]]-a[hi[i]]-a[lo[i]]);}
  void row(int i){ const int xi=X[i],yi=Y[i],hs=hi[i],ls=lo[i];const int*a=A.data(),*k=K2.data(),*Pi=Y.data(),*Qi=X.data();const sh*Hp=hi.data(),*Lp=lo.data();sh*o=tmp.data();const int kh=k[hs],kl=k[ls];
    #pragma GCC ivdep
    for(int j=0;j<h;j++){int w1=(xi+Pi[j])>>1,w2=abs(xi-Pi[j])>>1,w3=(yi+Qi[j])>>1,w4=abs(yi-Qi[j])>>1,H=Hp[j],l=Lp[j];
      int v=a[w1]+a[w2]+a[w3]+a[w4]+k[w1]*((w1==w2)+(w1==w3)+(w1==w4)-(w1==hs)-(w1==ls)-(w1==H)-(w1==l))+k[w2]*((w2==w3)+(w2==w4)-(w2==hs)-(w2==ls)-(w2==H)-(w2==l))+k[w3]*((w3==w4)-(w3==hs)-(w3==ls)-(w3==H)-(w3==l))-k[w4]*((w4==hs)+(w4==ls)+(w4==H)+(w4==l))+kh*((hs==H)+(hs==l)+(hs==ls))+kl*((ls==H)+(ls==l))+k[H]*(H==l); o[j]=(sh)max(-19000,min(19000,v));}
    const char*mi=(*may)[xi].data();for(int j=0;j<h;j++)o[j]+=1500*(!mi[Pi[j]]+!(*may)[Qi[j]][yi]);for(int j=i+1;j<h;j++)S[(size_t)i*W+j]=o[j];for(int j=0;j<i;j++)S[(size_t)j*W+i]=o[j]; }
  void rebuild(){for(int m=0;m<=N;m++)A[m]=aof(m);setR();for(int i=0;i<h;i++)row(i);}
  void step(){ const sh*nz=&noise[(rg()>>20)&((1<<15)-1)],*Rp=R.data();int bv=1<<30,bi=0;for(int i=0;i+1<h;i++){const sh*s=&S[(size_t)i*W],*n=nz+((i*61)&4095);sh m=32000;for(int j=i+1;j<h;j++){sh v=(sh)(s[j]+Rp[j]+n[j]);m=v<m?v:m;}int q=m+R[i];if(q<bv){bv=q;bi=i;}}
    int bj=bi+1,m=1<<30;{const sh*s=&S[(size_t)bi*W],*n=nz+((bi*61)&4095);for(int j=bi+1;j<h;j++){int v=(sh)(s[j]+Rp[j]+n[j]);if(v<m){m=v;bj=j;}}} const int i=bi,j=bj,x=X[i],u=Y[j],y=X[j],v=Y[i],qi=own[i],qj=own[j];const int ch[8]={hi[i],lo[i],hi[j],lo[j],(x+u)/2,abs(x-u)/2,(y+v)/2,abs(y-v)/2};
    for(int q=0;q<8;q++){int M=ch[q];bad-=viol(M);c[M]+=q<4?-1:1;bad+=viol(M);}put(i,qj);put(j,qi);for(int q=0;q<8;q++){const int M=ch[q],na=aof(M),dl=na-A[M];if(!dl)continue;A[M]=na;for(auto&p:both[M]){int ci=p.first,di=at[p.second];if(ci==di)continue;S[(size_t)min(ci,di)*W+max(ci,di)]+=(sh)dl;}}row(i);row(j);setR();
    if((++it&3)==0){for(int M=0;M<=N;M++)acc[M]+=c[M]-tau[M];if(++ns==100){for(int M=0;M<=N;M++){g[M]=min(12.f,max(-12.f,g[M]+(float)(2*eta*acc[M]/ns)));acc[M]=0;}ns=0;rebuild();}} } };
int main(int ac,char**av){ rg.seed(strtoull(av[1],0,10)*7919+13);double lim=atof(av[2]),T1=atof(av[3]),eta=atof(av[4]),T2=atof(av[5]);long st2=atol(av[6]);double kap=atof(av[7]);
  int r;if(scanf("%d",&r)!=1)return 2;vector<int>u(r),v(r);int L=0;for(int&x:u){if(scanf("%d",&x)!=1)return 2;L=max(L,x);}for(int&x:v){if(scanf("%d",&x)!=1)return 2;L=max(L,x);}int na=0;if(scanf("%d",&na)!=1)return 2;const int k=r+na/2,N=max(L,k);vector<int> cap(N+1,0);for(int m=1;m<=k;m++)cap[m]=2;for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
  int nc;if(scanf("%d",&nc)!=1)return 2;vector<vector<char>> may(N+1,vector<char>(N+1,0));for(int i=0,x,y;i<nc;i++){if(scanf("%d %d",&x,&y)!=2)return 2;may[x][y]=1;}vector<float> g(N+1,0),s(N+1,0);for(int m=1;m<=k;m++)if(scanf("%f",&g[m])!=1)return 2;for(int m=1;m<=k;m++)if(scanf("%f",&s[m])!=1)return 2;
  vector<int> pu[2],pv[2];for(int x:u)pu[x&1].push_back(x);for(int x:v)pv[x&1].push_back(x);if(pu[0].size()!=pv[0].size()){puts("BADPARITY");return 2;}const int b=pu[1].size()>=pu[0].size(),a=!b;
  const float SOFT=getenv("SOFT")?atof(getenv("SOFT")):.05f; vector<char> hard(N+1,1);vector<float> tau(N+1,0),g1(N+1,0);int soft=0;for(int m=1;m<=k;m++){if(s[m]>SOFT&&cap[m]>0){hard[m]=0;soft++;}tau[m]=cap[m]-(hard[m]?0:s[m]);g1[m]=(float)(-.7*T1*g[m]);} vector<float> kp(N+1,1.f),one(N+1,1.f);for(int m=1;m<=k;m++)if(!hard[m]){double q=min<double>(s[m],cap[m]-.02),v=q*(1-q/cap[m]);kp[m]=min(2.,kap/(2*max(v,.02)));} // strength from the spread of what the smaller class takes
  Eng E;E.init(pu[b],pv[b],N,cap,hard,tau,g1,kp,T1,eta,&may);
  auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};long n1=0,near2[6]={0};double t1=0,t2=0,mark=0;vector<char> allh(N+1,1);long lowh[16]={0};
  for(;;){ if((E.it&255)==0&&el()>lim)break; E.step(); if(E.bad<16)lowh[E.bad]++; if(E.bad)continue; n1++;double z=el();t1+=z-mark; // stage 1 done: the rest must be filled exactly by the smaller class
    vector<int> rest(N+1,0);vector<float> tr(N+1,0),g2(N+1,0);for(int m=1;m<=k;m++){rest[m]=cap[m]-E.c[m];tr[m]=rest[m];g2[m]=(float)(-.7*T2*g[m]);} Eng F;F.init(pu[a],pv[a],N,rest,allh,tr,g2,one,T2,.05,&may);int best=99;for(long q=0;q<st2&&F.bad;q++){F.step();best=min(best,F.bad);}
    near2[min(best/2,5)]++; if(!F.bad){printf("FOUND it=%llu sec=%.2f low=%ld\n",(unsigned long long)E.it,el(),n1);for(int i=0;i<E.h;i++)printf("%d %d\n",E.X[i],E.Y[i]);for(int i=0;i<F.h;i++)printf("%d %d\n",F.X[i],F.Y[i]);puts("");fflush(stdout);if(!getenv("MORE"))return 0;} mark=el();t2+=mark-z; for(int q=0;q<30;q++)E.step(); }
  fprintf(stderr,"violations 0..9:");for(int i=0;i<10;i++)fprintf(stderr," %ld",lowh[i]);fprintf(stderr," | ");
  fprintf(stderr,"pairs %zu + %zu, near magnitudes %d of %d; stage 1 solved %ld times (%.3f s each, %llu steps in all), stage 2 %.3f s each, its best cost/2 0..5: %ld %ld %ld %ld %ld %ld\n",pu[b].size(),pu[a].size(),soft,k,n1,t1/max(1L,n1),(unsigned long long)E.it,t2/max(1L,n1),near2[0],near2[1],near2[2],near2[3],near2[4],near2[5]);printf("NONE\n"); }

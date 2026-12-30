// Half-turn placements assembled from three parts (chasti.cpp uses two). Pairs of odd labels are of two kinds: the larger magnitude (u+v)/2 is odd
// (kind A) or even (kind B). The far magnitudes that no smaller magnitude reaches are covered by one kind only.
// Stage 1 moves all odd pairs but counts only kind A: its far magnitudes exactly, the others not too often. Stage 2 keeps the pairs of kind A and rearranges
// the rest within kind B until every far magnitude is exact. Stage 3 fills the near magnitudes with the even pairs.
// args: seed seconds T1 eta T2 T3 kappa steps2 steps3.  stdin: r U.. V.. n A.. c u v .. g_1..g_k  s_1..s_k a_1..a_k   (s, a = mean use of a magnitude by the
// even pairs and by kind A).  MORE=1: do not stop at the first solution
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
struct Eng{ int h,N,W; double T,eta; vector<int> P,Q,X,Y,c,A,K2,cap; vector<char> hard; vector<float> tau,g; vector<double> acc; vector<sh> hi,lo,Xs,Ys,R,tmp,cor,S,noise; vector<int> own,at; vector<vector<pair<sh,sh>>> both; const vector<vector<char>>*may; bool part=false; int bad=0,ns=0; uint64_t it=0; double upd=100;
  // P,Q: labels of one parity; cap: how often a magnitude may be used; hard: it must be used exactly that often; tau: wanted mean; kap: strength
  void init(const vector<int>&p,const vector<int>&q,int n,const vector<int>&cp,const vector<char>&hd,const vector<float>&ta,const vector<float>&g0,const vector<float>&kap,double t,double e,const vector<vector<char>>*m,bool pt=false,const vector<int>*st=0){part=pt;
    P=p;Q=q;h=P.size();N=n;W=(h+15)&~15;T=t;eta=e;may=m;cap=cp;hard=hd;tau=ta;g=g0;X.assign(W,0);Y=X;c.assign(N+1,0);A=c;K2=c;acc.assign(N+1,0);hi.assign(W,0);lo=hi;Xs=hi;Ys=hi;R=hi;tmp=hi;cor=hi;S.assign((size_t)W*h,INF);own.resize(h);at.resize(h);both.assign(N+1,{});it=0;ns=0;
    for(int z=0;z<=N;z++)K2[z]=(int)lrint(2*U*(hard[z]?1.0:kap[z])); if(part)K2[0]=0; for(int i=0;i<h;i++)for(int j=0;j<h;j++)if((*may)[P[i]][Q[j]]&&(!part||((P[i]+Q[j])/2&1))){both[(P[i]+Q[j])/2].push_back({(sh)i,(sh)j});both[abs(P[i]-Q[j])/2].push_back({(sh)i,(sh)j});}
    noise.resize((1<<15)+4096+W);uniform_real_distribution<double> un(1e-12,1);for(auto&x:noise)x=(sh)lrint(max(-4000.,min(4000.,U*T*log(-log(un(rg)))))); restart(st); }
  void restart(const vector<int>*st=0){ for(int i=0;i<h;i++)own[i]=st?(*st)[i]:i; if(!st){ // random start on plausible pairs as far as possible
    shuffle(own.begin(),own.end(),rg); for(int t=0;t<60*h;t++){int i=rg()%h,j=rg()%h;auto ok=[&](int a,int b){return (int)(*may)[P[a]][Q[own[b]]];};if(ok(i,j)+ok(j,i)>=ok(i,i)+ok(j,j))swap(own[i],own[j]);} }
    fill(c.begin(),c.end(),0);for(int i=0;i<h;i++){put(i,own[i]);c[hi[i]]++;c[lo[i]]++;}bad=0;for(int m=0;m<=N;m++)bad+=viol(m);rebuild(); }
  int viol(int m)const{return hard[m]?abs(c[m]-cap[m]):max(0,c[m]-cap[m]);}
  void put(int i,int q){own[i]=q;at[q]=i;int x=P[i],y=Q[q];X[i]=Xs[i]=x;Y[i]=Ys[i]=y;hi[i]=(x+y)/2;lo[i]=abs(x-y)/2;if(part&&!(hi[i]&1))hi[i]=lo[i]=0;}
  int aof(int m)const{return (int)lrintf(K2[m]*(c[m]-tau[m]+.5f)+U*g[m]);} void setR(){const int*a=A.data(),*k=K2.data();for(int i=0;i<h;i++)R[i]=(sh)(k[hi[i]]+k[lo[i]]-a[hi[i]]-a[lo[i]]);}
  void row(int i){ const int xi=X[i],yi=Y[i],hs=hi[i],ls=lo[i];const int*a=A.data(),*k=K2.data(),*Pi=Y.data(),*Qi=X.data();const sh*Hp=hi.data(),*Lp=lo.data();sh*o=tmp.data();const int kh=k[hs],kl=k[ls],pp=part;
    #pragma GCC ivdep
    for(int j=0;j<h;j++){int w1=(xi+Pi[j])>>1,w2=abs(xi-Pi[j])>>1,w3=(yi+Qi[j])>>1,w4=abs(yi-Qi[j])>>1,H=Hp[j],l=Lp[j]; const int t1=-((w1&1)|!pp),t2=-((w3&1)|!pp); w1&=t1;w2&=t1;w3&=t2;w4&=t2;
      int v=a[w1]+a[w2]+a[w3]+a[w4]+k[w1]*((w1==w2)+(w1==w3)+(w1==w4)-(w1==hs)-(w1==ls)-(w1==H)-(w1==l))+k[w2]*((w2==w3)+(w2==w4)-(w2==hs)-(w2==ls)-(w2==H)-(w2==l))+k[w3]*((w3==w4)-(w3==hs)-(w3==ls)-(w3==H)-(w3==l))-k[w4]*((w4==hs)+(w4==ls)+(w4==H)+(w4==l))+kh*((hs==H)+(hs==l)+(hs==ls))+kl*((ls==H)+(ls==l))+k[H]*(H==l); o[j]=(sh)max(-19000,min(19000,v));}
    const char*mi=(*may)[xi].data();for(int j=0;j<h;j++)o[j]+=1500*(!mi[Pi[j]]+!(*may)[Qi[j]][yi]);for(int j=i+1;j<h;j++)S[(size_t)i*W+j]=o[j];for(int j=0;j<i;j++)S[(size_t)j*W+i]=o[j]; }
  void rebuild(){for(int m=0;m<=N;m++)A[m]=aof(m);setR();for(int i=0;i<h;i++)row(i);}
  void step(){ const sh*nz=&noise[(rg()>>20)&((1<<15)-1)],*Rp=R.data();int bv=1<<30,bi=0;for(int i=0;i+1<h;i++){const sh*s=&S[(size_t)i*W],*n=nz+((i*61)&4095);sh m=32000;for(int j=i+1;j<h;j++){sh v=(sh)(s[j]+Rp[j]+n[j]);m=v<m?v:m;}int q=m+R[i];if(q<bv){bv=q;bi=i;}}
    int bj=bi+1,m=1<<30;{const sh*s=&S[(size_t)bi*W],*n=nz+((bi*61)&4095);for(int j=bi+1;j<h;j++){int v=(sh)(s[j]+Rp[j]+n[j]);if(v<m){m=v;bj=j;}}} const int i=bi,j=bj,x=X[i],u=Y[j],y=X[j],v=Y[i],qi=own[i],qj=own[j];int ch[8]={hi[i],lo[i],hi[j],lo[j],(x+u)/2,abs(x-u)/2,(y+v)/2,abs(y-v)/2};if(part){if(!(ch[4]&1))ch[4]=ch[5]=0;if(!(ch[6]&1))ch[6]=ch[7]=0;}
    for(int q=0;q<8;q++){int M=ch[q];bad-=viol(M);c[M]+=q<4?-1:1;bad+=viol(M);}put(i,qj);put(j,qi);for(int q=0;q<8;q++){const int M=ch[q],na=aof(M),dl=na-A[M];if(!dl)continue;A[M]=na;for(auto&p:both[M]){int ci=p.first,di=at[p.second];if(ci==di)continue;S[(size_t)min(ci,di)*W+max(ci,di)]+=(sh)dl;}}row(i);row(j);setR();
    if((++it&3)==0){for(int M=0;M<=N;M++)acc[M]+=c[M]-tau[M];if(++ns==100){for(int M=0;M<=N;M++){g[M]=min(12.f,max(-12.f,g[M]+(float)(2*eta*acc[M]/ns)));acc[M]=0;}ns=0;rebuild();}} } };
int main(int ac,char**av){ rg.seed(strtoull(av[1],0,10)*7919+13);double lim=atof(av[2]),T1=atof(av[3]),eta=atof(av[4]),T2=atof(av[5]),T3=atof(av[6]),kap=atof(av[7]);long st2=atol(av[8]),st3=atol(av[9]);
  int r;if(scanf("%d",&r)!=1)return 2;vector<int>u(r),v(r);int L=0;for(int&x:u){if(scanf("%d",&x)!=1)return 2;L=max(L,x);}for(int&x:v){if(scanf("%d",&x)!=1)return 2;L=max(L,x);}int na=0;if(scanf("%d",&na)!=1)return 2;const int k=r+na/2,N=max(L,k);vector<int> cap(N+1,0);for(int m=1;m<=k;m++)cap[m]=2;for(int i=0,x;i<na;i++){if(scanf("%d",&x)!=1)return 2;cap[x]--;}
  int nc;if(scanf("%d",&nc)!=1)return 2;vector<vector<char>> may(N+1,vector<char>(N+1,0));for(int i=0,x,y;i<nc;i++){if(scanf("%d %d",&x,&y)!=2)return 2;may[x][y]=1;}vector<float> g(N+1,0),s(N+1,0),aa(N+1,0);for(int m=1;m<=k;m++)if(scanf("%f",&g[m])!=1)return 2;for(int m=1;m<=k;m++)if(scanf("%f",&s[m])!=1)return 2;for(int m=1;m<=k;m++)if(scanf("%f",&aa[m])!=1)return 2;
  vector<int> pu[2],pv[2];for(int x:u)pu[x&1].push_back(x);for(int x:v)pv[x&1].push_back(x);if(pu[0].size()!=pv[0].size()){puts("BADPARITY");return 2;}const int b=pu[1].size()>=pu[0].size(),a=!b;
  const float SOFT=getenv("SOFT")?atof(getenv("SOFT")):.05f; if(pu[1].size()<pu[0].size()){puts("ODD CLASS IS SMALL");return 2;}
  auto kf=[&](double q,double cp){q=min(q,cp-.02);double v=q*(1-q/cp);return (float)min(2.,kap/(2*max(v,.02)));}; vector<float> one(N+1,1.f);
  // stage 1: kind A.  stage 2: kind B, exact on the far magnitudes
  vector<char> h1(N+1,0),h2(N+1,1),allh(N+1,1);vector<float> t1(N+1,0),k1(N+1,1.f),k2(N+1,1.f),g1(N+1,0),gB(N+1,0);vector<int> cap1(cap);cap1[0]=1<<20;int far1=0,far2=0;double na1=0; for(int m=1;m<=k;m++){double q=max(0.,(double)cap[m]-aa[m]);t1[m]=min<float>(aa[m],cap[m]);na1+=aa[m];if(q<SOFT){h1[m]=1;t1[m]=cap[m];far1++;}else k1[m]=kf(q,cap[m]);if(s[m]>SOFT&&cap[m]>0){h2[m]=0;k2[m]=kf(s[m],cap[m]);}else far2++;g1[m]=(float)(-.7*T1*g[m]);gB[m]=(float)(-.7*T2*g[m]);}
  for(int m=k+1;m<=N;m++)h1[m]=1; const int n1=pu[1].size();t1[0]=2*n1-na1; auto mayB=may;for(int x=0;x<=N;x++)for(int y=0;y<=N;y++)if(((x+y)/2)&1)mayB[x][y]=0;
  Eng E;E.init(pu[1],pv[1],N,cap1,h1,t1,g1,k1,T1,eta,&may,true); auto T0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-T0).count();};long c1=0,c2=0,c3=0,best2[12]={0};double tm[3]={0},z=0;
  while(el()<lim){ z=el();for(int q=0;q<400;q++)E.step();while(E.bad&&((E.it&255)||el()<lim))E.step();if(E.bad)break;c1++;tm[0]+=el()-z;z=el();
    vector<int> pb,qb,st,capB(cap);vector<float> tB(N+1,0);int nb=0;for(int i=0;i<E.h;i++){if(E.hi[i]){capB[E.hi[i]]--;capB[E.lo[i]]--;}else{pb.push_back(E.X[i]);qb.push_back(E.Y[i]);st.push_back(nb++);}} for(int m=1;m<=k;m++)tB[m]=max(0.f,(float)capB[m]-(h2[m]?0.f:s[m])); if(nb<2)continue;
    Eng F;F.init(pb,qb,N,capB,h2,tB,gB,k2,T2,eta,&mayB,false,&st);int bb=99;for(long q=0;q<st2&&F.bad&&((q&1023)||el()<lim);q++){F.step();bb=min(bb,F.bad);}best2[min(bb,11)]++;tm[1]+=el()-z;z=el();if(F.bad)continue;c2++;
    vector<int> rest(N+1,0);vector<float> tr(N+1,0),g3(N+1,0);bool neg=false;for(int m=1;m<=k;m++){rest[m]=capB[m]-F.c[m];neg|=rest[m]<0;tr[m]=rest[m];g3[m]=(float)(-.7*T3*g[m]);}if(neg)continue; Eng G;G.init(pu[0],pv[0],N,rest,allh,tr,g3,one,T3,.05,&may);for(long q=0;q<st3&&G.bad;q++)G.step();tm[2]+=el()-z;if(G.bad)continue;c3++;
    printf("FOUND it=%llu sec=%.2f low=%ld\n",(unsigned long long)E.it,el(),c1);for(int i=0;i<E.h;i++)if(E.hi[i])printf("%d %d\n",E.X[i],E.Y[i]);for(int i=0;i<F.h;i++)printf("%d %d\n",F.X[i],F.Y[i]);for(int i=0;i<G.h;i++)printf("%d %d\n",G.X[i],G.Y[i]);puts("");fflush(stdout);if(!getenv("MORE"))return 0; }
  fprintf(stderr,"odd pairs %d (kind A about %.0f), even %zu; exact magnitudes in stage 1 %d, stage 2 %d of %d | solved: stage 1 %ld (%.3f s each), stage 2 %ld (%.3f s per try), stage 3 %ld (%.3f s) | best of stage 2, 0..10 and more:",n1,na1/2,pu[0].size(),far1,far2,k,c1,tm[0]/max(1L,c1),c2,tm[1]/max(1L,c1),c3,tm[2]/max(1L,c2));for(long x:best2)fprintf(stderr," %ld",x);fprintf(stderr,"\n");printf("NONE\n"); }

// The engine of the two-part search (chasti.cpp, karta2.cpp): a bijection of labels of one parity that uses every magnitude as often as asked.
// The rule is that of skachki2.cpp: prices of all exchanges in a table, Gumbel noise, always a move, learned multipliers.
#pragma once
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

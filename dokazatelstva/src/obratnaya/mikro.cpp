// Нападение на обратную теорему на настоящих досках: |E|=|F|=2k в [-2k,2k], |U|=|V|=2k+1 (запас ровно 4), разброс классов по модулям 2 и 3 не больше BAL.
// Отжиг: непокрытые клетки должны исчезнуть, а отличие U и V от отрезков длины 2k должно быть как можно больше. ./mikro k секунд зерно вес [BAL]
#include <bits/stdc++.h>
using namespace std; int k,n,m,BAL=4; vector<char> e,f,u,v; mt19937_64 rg;
// индексы: столбцы 0..n-1, суммы a+b: 0..m-1, разности b-a+n-1: 0..m-1
static int dist(const vector<char>&z){static thread_local vector<int> P;P.assign(m+1,0);for(int i=0;i<m;i++)P[i+1]=P[i]+z[i];int L=2*k,b=1<<30;for(int i=0;i+L<=m;i++){int in=P[i+L]-P[i];b=min(b,P[m]-in+L-in);}return b;}
int ce(int a){int c=0;for(int b=0;b<n;b++)c+=f[b]&!u[a+b]&!v[b-a+n-1];return c;}
int cf(int b){int c=0;for(int a=0;a<n;a++)c+=e[a]&!u[a+b]&!v[b-a+n-1];return c;}
int cu(int s){int c=0;for(int a=max(0,s-n+1);a<=min(n-1,s);a++)c+=e[a]&f[s-a]&!v[s-2*a+n-1];return c;}
int cv(int d){int c=0;int t=d-n+1;for(int a=max(0,-t);a<n&&a+t<n;a++)c+=e[a]&f[a+t]&!u[2*a+t];return c;}
int main(int c,char**g){k=atoi(g[1]);double sr=atof(g[2]);rg.seed(atoi(g[3]));double ves=atof(g[4]);if(c>5)BAL=atoi(g[5]);n=4*k+1;m=2*n-1;auto t0=chrono::steady_clock::now();auto tm=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto R=[&](int x){return (int)(rg()%x);};auto U01=[&]{return (rg()>>11)*0x1p-53;};
  auto init=[&](vector<char>&z,int B,int K,bool sred){z.assign(B,0);vector<int> o;if(sred){int s=R(B-K+1);for(int i=0;i<K;i++)z[s+i]=1;}else{array<int,6> cc{};int s=0;while(s<K){int i=R(B);if(z[i]||cc[i%6]>K/6)continue;z[i]=1;cc[i%6]++;s++;}}};
  array<array<int,5>,4> cl; auto okb=[&](int w){auto&q=cl[w];return abs(q[0]-q[1])<=min(BAL,7)&&max({q[2],q[3],q[4]})-min({q[2],q[3],q[4]})<=BAL;};
  map<int,int> gd;int best=-1;string bs;long pusk=0,resh=0;
  while(tm()<sr){pusk++;init(e,n,2*k,0);init(f,n,2*k,0);init(u,m,2*k+1,0);init(v,m,2*k+1,0);vector<char>*M[4]={&e,&f,&u,&v};for(int w=0;w<4;w++){cl[w].fill(0);auto&z=*M[w];for(int i=0;i<(int)z.size();i++)if(z[i])cl[w][i%2]++,cl[w][2+i%3]++;}
    long E=0;for(int a=0;a<n;a++)if(e[a])E+=ce(a);int D=dist(u)+dist(v);long N=1500L*n*8;double t1=4,t2=0.25;
    for(long it=0;it<N;it++){double t=t1*pow(t2/t1,(double)it/N);int w=R(4);auto&z=*M[w];int B=z.size(),a=R(B),a2=R(5)?R(B):min(B-1,max(0,a+R(13)-6));if(!z[a]||z[a2])continue;
      auto&q=cl[w];q[a%2]--;q[2+a%3]--;q[a2%2]++;q[2+a2%3]++;auto undo=[&]{q[a%2]++;q[2+a%3]++;q[a2%2]--;q[2+a2%3]--;};if(!okb(w)){undo();continue;}
      double d;int D2=D;long dE;if(w<2){auto C=[&](int x){return w==0?ce(x):cf(x);};dE=-C(a);z[a]=0;dE+=C(a2);z[a2]=1;}else{auto C=[&](int x){return w==2?cu(x):cv(x);};dE=C(a);z[a]=0;dE-=C(a2);z[a2]=1;}
      if(w>=2&&ves>0){D2=dist(u)+dist(v);}d=dE-ves*(D2-D);
      if(d<=0||U01()<exp(-d/t)){E+=dE;D=D2;}else{z[a]=1;z[a2]=0;undo();}
      if(E==0){int T=ves>0?D:dist(u)+dist(v);if(T>best){best=T;bs.clear();for(auto*q:M){for(char x:*q)bs+=x?'#':'.';bs+=' ';}}if(ves==0)break;}}
    if(E==0){resh++;gd[dist(u)+dist(v)]++;}}
  printf("k=%d n=%d вес %.2f разброс %d: запусков %ld, накрытий %ld, наибольшее отличие %d; распределение:",k,n,ves,BAL,pusk,resh,best);int z=0;for(auto it=gd.rbegin();it!=gd.rend()&&z<8;++it,++z)printf(" %d:%d",it->first,it->second);printf("\n%s\n",bs.c_str());}

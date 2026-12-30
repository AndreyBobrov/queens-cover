// Проверка леммы 14 из porog7.md. запуск: ./kuski зерно дыр потерь край длина секунд
// Случайное блуждание по всем тройкам (A,P,Q) на [0,w], удовлетворяющим условиям модели нижнего края: u из A, i из R => Q[u+i] или P[u-i];
// P=1 на [-(t-1),t-1], Q=1 на [w-t+1,w+t-1]; потери (P+Q-A>0) не больше Lam; промежуток (v,g] пуст, длина >= 2L, L=3h+4Lam+1.
// Проверка леммы G: P[p]=1 при 0<=p<v, кроме не больше h+Lam. Ищем наибольшее число исключений.
#include <bits/stdc++.h>
using namespace std; int main(int n,char**a){ int seed=atoi(a[1]),h=atoi(a[2]),Lam=atoi(a[3]),t=atoi(a[4]),nl=atoi(a[5]); double sek=atof(a[6]); mt19937 r(seed); int L=3*h+4*Lam+1,T=max(t,2*L+1); long N=0; int mx=0; long nar=0; int razn=0; auto t0=chrono::steady_clock::now(); set<string> vid;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sek){ int v=nl+r()%20,gap=2*L+r()%6,g=v+gap,w=g+1+nl+r()%20; int O=2*T+5,S=w+2*O; vector<char>A(S,0),P(S,0),Q(S,0),R(T,1); for(int k=0;k<h;){int i=1+r()%(T-1); if(R[i]){R[i]=0;k++;}}
  auto ok=[&](int u){ if(!A[u+O])return true; for(int i=0;i<T;i++) if(R[i]&&!Q[u+i+O]&&!P[u-i+O]) return false; return true; };
  for(int u=0;u<=v;u++)A[u+O]=P[u+O]=1; for(int u=g+1;u<=w;u++)A[u+O]=Q[u+O]=1; for(int x=-T;x<t;x++)P[x+O]=1; for(int x=w-t+1;x<=w+T;x++)Q[x+O]=1;
  int lam=0; auto los=[&](int x){return max(0,P[x+O]+Q[x+O]-A[x+O]);};
  for(int s=0;s<20000;s++){ int x=r()%(w+1); int m=r()%4; int y=min(w,max(0,x+(int)(r()%7)-3)); vector<pair<vector<char>*,int>> ch; 
    if(m==0){ if(x>v&&x<=g)continue; if(x==v||x==0||x==w)continue; ch={{&A,x}}; if(!A[x+O]&&r()%2) ch.push_back({r()%2?&P:&Q,x}); else if(A[x+O]&&r()%2){ if(P[x+O])ch.push_back({&P,x}); if(Q[x+O])ch.push_back({&Q,x}); } }
    else if(m==1) ch={{&P,x}}; else if(m==2) ch={{&Q,x}}; else ch={{&P,x},{&Q,y}};
    int d0=0,d1=0; set<int> zat; for(auto&c:ch)zat.insert(c.second); for(int z:zat)d0+=los(z); bool bad=false; for(auto&c:ch){ if(c.first==&P&&c.second<t)bad=true; if(c.first==&Q&&c.second>w-t)bad=true; } if(bad)continue;
    for(auto&c:ch)(*c.first)[c.second+O]^=1; for(int z:zat)d1+=los(z); bool good=lam-d0+d1<=Lam; if(good) for(auto&c:ch){ if(c.first==&A) good=good&&ok(c.second); else for(int i=0;i<T&&good;i++) if(R[i]){ int u=c.first==&P?c.second+i:c.second-i; if(u>=0&&u<=w) good=good&&ok(u); } if(!good)break; }
    if(!good){ for(auto&c:ch)(*c.first)[c.second+O]^=1; continue; } lam+=d1-d0; N++; int ex=0; for(int p=0;p<v;p++) ex+=!P[p+O]; mx=max(mx,ex); if(ex>h+Lam){ nar++; if(nar<4){ string q; for(int z=0;z<=w;z++) q+=A[z+O]?(P[z+O]?(Q[z+O]?'2':'b'):'s'):(P[z+O]||Q[z+O]?'x':'#'); printf("НАРУШЕНИЕ %s\n",q.c_str()); } }
    if(s%500==0&&vid.size()<200000){ string q; for(int z=0;z<=w;z++) q+=A[z+O]?(P[z+O]?'b':'s'):'#'; vid.insert(q); } } }
 printf("дыр %d потерь до %d: состояний %ld, разных рисунков %zu, больше всего исключений %d (разрешено %d), нарушений %ld\n",h,Lam,N,vid.size(),mx,h+Lam,nar); }

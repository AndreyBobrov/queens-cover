// Тесные прямоугольники одного класса: E,F из [0,w],[0,h], |E|=|F|=N. Наименьшее |U|+|V| = наибольшее паросочетание сумм и разностей (Кёниг).
// сборка: g++ -O3 -march=native -o tesnye src/stroenie/tesnye.cpp ; запуск: ./tesnye N запас секунд зерно. Вывод: запас, столбцы, строки (. свободно, # занято). Поиск случайный, полноты не обещает.
// Спуск по запасу g = паросочетание + 2 - 2N, начиная со случайных множеств; печатает разные найденные с g<=G. Ширина до 2N.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; int N,Wm;
struct Mt{ vector<vector<int>> adj; vector<int> mu,mv,vis; int st=0;
 bool tr(int u){ for(int v:adj[u]) if(vis[v]!=st){ vis[v]=st; if(mv[v]<0||tr(mv[v])){mv[v]=u;mu[u]=v;return true;} } return false; }
 int run(u64 E,u64 F){ int S=2*Wm+3; adj.assign(S,{}); mu.assign(S,-1); mv.assign(S,-1); vis.assign(S,0); st=0; for(u64 a=E;a;a&=a-1){int x=__builtin_ctzll(a); for(u64 b=F;b;b&=b-1){int y=__builtin_ctzll(b); adj[x+y].push_back(y-x+Wm);} } int r=0; for(int u=0;u<S;u++) if(adj[u].size()){ st++; if(tr(u)) r++; } return r; } };
string pr(u64 E){ int lo=__builtin_ctzll(E),hi=63-__builtin_clzll(E); string s; for(int i=lo;i<=hi;i++) s+=(E>>i&1)?'.':'#'; return s; }
int main(int n,char**v){ N=atoi(v[1]); int G=atoi(v[2]); int sek=atoi(v[3]); int seed=atoi(v[4]); Wm=2*N; mt19937 r(seed); Mt M; map<pair<string,string>,int> nash; auto t0=chrono::steady_clock::now(); long it=0,st=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sek){ st++; u64 S[2]; for(int q=0;q<2;q++){ S[q]=0; int tip=r()%3; if(tip==0){ while(__builtin_popcountll(S[q])<N) S[q]|=1ull<<(r()%(Wm+1)); } else { while(__builtin_popcountll(S[q])<N){ int a=r()%(Wm+1),l=1+r()%N,d=1+(tip==2?r()%3:0); for(int i=a;i<=Wm&&l&&__builtin_popcountll(S[q])<N;i+=d,l--) S[q]|=1ull<<i; } } }
  int c=M.run(S[0],S[1])+2-2*N; double T=1.0; for(int k=0;k<1500&&c>0;k++){ it++; T*=0.997; int q=r()&1; u64 X=S[q]; int a,b; do a=r()%(Wm+1); while(!(X>>a&1)); if(r()%3) { b=a+(int)(r()%7)-3; if(b<0||b>Wm) continue; } else b=r()%(Wm+1); if(X>>b&1) continue; u64 Y=(X^(1ull<<a))|(1ull<<b); u64 o=S[q]; S[q]=Y; int e=M.run(S[0],S[1])+2-2*N; if(e<=c||exp((c-e)/max(T,.05))*4294967295.0>r()) c=e; else S[q]=o; if(c<=G) nash[{pr(S[0]),pr(S[1])}]=c; }
  if(c<=G) nash[{pr(S[0]),pr(S[1])}]=c; }
 for(auto&z:nash) printf("%d %s %s\n",z.second,z.first.first.c_str(),z.first.second.c_str()); fprintf(stderr,"N=%d пусков %ld шагов %ld разных с g<=%d: %zu\n",N,st,it,G,nash.size()); }

// К разделу 6 porog7.md. запуск: ./dve 8 16 24 32
// на участке без потерь, если строки 1 и 2 есть (остальные не используются), пустые места это первый сплошной отрезок и не больше одного места правее.
// Условие для непустого u и i=1,2 (u-i,u+i внутри): w[u+i]=S или w[u-i]=D. Полный перебор слов длины M.
#include <bits/stdc++.h>
using namespace std; int M,w[64]; long vs,pl; int mx;
void kon(){ vs++; int i=0; while(i<M&&w[i]) i++; while(i<M&&!w[i]) i++; int r=0; for(;i<M;i++) r+=!w[i]; mx=max(mx,r); pl+=r>1; }
void go(int p){ if(p==M){kon();return;} for(int c=0;c<3;c++){ w[p]=c; bool ok=true; for(int i=1;i<=2&&p-2*i>=0;i++) if(w[p-i]&&c!=1&&w[p-2*i]!=2) ok=false; if(ok) go(p+1);} }
int main(int n,char**a){ for(int z=1;z<n;z++){ M=atoi(a[z]); vs=pl=mx=0; go(0); printf("M=%d слов %ld, правее первого отрезка пустых до %d, нарушений %ld\n",M,vs,mx,pl);} }

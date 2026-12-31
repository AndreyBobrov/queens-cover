// Чистое окно: f(x)+g(x) = f(x-t)+g(x+t) <= 1 для всех x окна и t из T0 (f разность, g сумма на крайней строке).
// Состояние: f(x-R..x-1), g(x..x+R-1). Ищем: какие узоры живут на всей прямой и какой длины бывает окно с узором, который на прямую не продолжается.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <string>
#include <numeric>
using namespace std; typedef unsigned u;
int main(int c,char**v){ vector<int>T; for(int i=1;i<c;i++)T.push_back(atoi(v[i])); int R=T.back(); u N=1u<<(2*R),M=(1u<<R)-1;
 // f: бит i = f(x-1-i); g: бит i = g(x+i)
 auto nx=[&](u s,int a,u&o){ u f=s&M,g=s>>R; int S=a+(g&1); if(S>1)return false; int z=S-((f>>(R-1))&1); if(z<0||z>1)return false; u g2=g|((u)z<<R);
  for(int t:T) if((int)((f>>(t-1))&1)+(int)((g2>>t)&1)!=S) return false; o=(((f<<1)|a)&M)|((g2>>1)<<R); return true; };
 vector<int> fw(N,-1),bw(N,0); // длина вперёд через снятие слоёв
 vector<unsigned char> dg(N,0),ind(N,0); vector<u> pr0(N*2,N); 
 for(u s=0;s<N;s++)for(int a=0;a<2;a++){u o; if(nx(s,a,o)){dg[s]++; if(pr0[2*o]==N)pr0[2*o]=s; else if(pr0[2*o+1]==N)pr0[2*o+1]=s; else {puts("много");return 1;} ind[o]++;}}
 vector<int> F(N,-1),B(N,-1); vector<u> q; vector<unsigned char> d=dg; for(u s=0;s<N;s++)if(!d[s]){F[s]=0;q.push_back(s);}
 for(size_t i=0;i<q.size();i++){u s=q[i]; for(int j=0;j<2;j++){u p=pr0[2*s+j]; if(p<N&&--d[p]==0){int m=0;for(int a=0;a<2;a++){u o;if(nx(p,a,o))m=max(m,F[o]+1);}F[p]=m;q.push_back(p);}}}
 q.clear(); d=ind; for(u s=0;s<N;s++)if(!d[s]){B[s]=0;q.push_back(s);}
 for(size_t i=0;i<q.size();i++){u s=q[i]; for(int a=0;a<2;a++){u o; if(nx(s,a,o)&&--d[o]==0){int m=0;for(int j=0;j<2;j++){u p=pr0[2*o+j];if(p<N)m=max(m,B[p]+1);}B[o]=m;q.push_back(o);}}}
 int L=0,inf=0,both=0; for(u s=0;s<N;s++){ if(F[s]<0&&B[s]<0)both++; else if(F[s]<0||B[s]<0){ if((F[s]<0&&B[s]>0)||(B[s]<0&&F[s]>0)||F[s]<0||B[s]<0)inf++; } else L=max(L,F[s]+B[s]); }
 // узоры на прямой
 set<string> W; int per=0; vector<char> seen(N,0); for(u s=0;s<N;s++)if(F[s]<0&&B[s]<0&&!seen[s]){ string w; u x=s; int k=0; bool ok=true; do{ seen[x]=1; int cnt=0;u y=0;int aa=0; for(int a=0;a<2;a++){u o;if(nx(x,a,o)&&F[o]<0&&B[o]<0){cnt++;y=o;aa=a;}} if(cnt!=1){ok=false;break;} w+= aa?'Q':((x>>R)&1)?'P':'.'; x=y; k++; }while(x!=s&&k<100000); if(!ok){{puts("ВЕТВЛЕНИЕ");return 1;};continue;} per=max(per,k); string b=w; for(size_t i=0;i<w.size();i++){string r=w.substr(i)+w.substr(0,i); if(r<b)b=r;} W.insert(b);}
 printf("T0 ="); for(int t:T)printf(" %d",t); printf(": самое длинное непродолжаемое окно %d (полубесконечных %d), узоров %zu, период до %d:",L,inf,W.size(),per); int i=0; for(auto&w:W){ if(i++<7)printf(" %s",w.substr(0,24).c_str()); } puts(""); }

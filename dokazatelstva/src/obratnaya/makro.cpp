// Растущие рисунки: доска делится на T крупных кусков, внутри куска линии выбираются по остаткам mod q (предел k -> бесконечность).
// Ищем e, f (свободные столбцы, строки), u, v (суммы, разности) с точными размерами (по половине) и ПОЛНОЙ равномерностью по остаткам mod q,
// чтобы всё было накрыто. Простое решение: каждый кусок целиком занят или пуст. Отжиг. ./makro T q секунд зерно [bal: 1 равномерность, 0 без неё]
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<char>> M;
int T,q; M e,f,u,v; mt19937_64 rg;
static inline int md(int a){a%=q;return a<0?a+q:a;}
int ce(int a,int i){int c=0;for(int b=0;b<T;b++)for(int j=0;j<q;j++)if(f[b][j])for(int s=0;s<2;s++)if(!u[a+b+s][(i+j)%q])for(int d=0;d<2;d++)c+=!v[b-a+T-1+d][md(j-i)];return c;}
int cf(int b,int j){int c=0;for(int a=0;a<T;a++)for(int i=0;i<q;i++)if(e[a][i])for(int s=0;s<2;s++)if(!u[a+b+s][(i+j)%q])for(int d=0;d<2;d++)c+=!v[b-a+T-1+d][md(j-i)];return c;}
int cu(int c,int r){int n=0;for(int s=0;s<2;s++)for(int a=0;a<T;a++){int b=c-s-a;if(b<0||b>=T)continue;for(int i=0;i<q;i++)if(e[a][i]){int j=md(r-i);if(f[b][j])for(int d=0;d<2;d++)n+=!v[b-a+T-1+d][md(j-i)];}}return n;}
int cv(int c,int r){int n=0;for(int d=0;d<2;d++)for(int a=0;a<T;a++){int b=c-d-T+1+a;if(b<0||b>=T)continue;for(int i=0;i<q;i++)if(e[a][i]){int j=(i+r)%q;if(f[b][j])for(int s=0;s<2;s++)n+=!u[a+b+s][(i+j)%q];}}return n;}
int main(int c,char**g){T=atoi(g[1]);q=atoi(g[2]);double sr=atof(g[3]);rg.seed(atoi(g[4]));int bal=c>5?atoi(g[5]):1;auto t0=chrono::steady_clock::now();auto tm=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  auto R=[&](int n){return (int)(rg()%n);};auto U=[&]{return (rg()>>11)*0x1p-53;};long pusk=0,nash=0;map<string,int> vid;set<string> pok;
  auto init=[&](M&m,int B){m.assign(B,vector<char>(q,0));if(bal){for(int r=0;r<q;r++)for(int z=0;z<T/2;){int a=R(B);if(!m[a][r])m[a][r]=1,z++;}}else for(int z=0;z<T*q/2;){int a=R(B),r=R(q);if(!m[a][r])m[a][r]=1,z++;}};
  while(tm()<sr){pusk++;init(e,T);init(f,T);init(u,2*T);init(v,2*T);long E=0;for(int a=0;a<T;a++)for(int i=0;i<q;i++)if(e[a][i])E+=ce(a,i);
    long N=(long)60000*q;double t1=6.0*q/3,t2=0.35;for(long it=0;it<N&&E>0;it++){double t=t1*pow(t2/t1,(double)it/N);int w=R(4);M&m=w==0?e:w==1?f:w==2?u:v;int B=m.size();
      int a=R(B),r=R(q),a2=R(B),r2=bal?r:R(q);if(!m[a][r]||m[a2][r2])continue;auto C=[&](int x,int y){return w==0?ce(x,y):w==1?cf(x,y):w==2?cu(x,y):cv(x,y);};long d;
      if(w<2){d=-C(a,r);m[a][r]=0;d+=C(a2,r2);if(d<=0||U()<exp(-d/t)){m[a2][r2]=1;E+=d;}else m[a][r]=1;}
      else{d=C(a,r);m[a][r]=0;d-=C(a2,r2);if(d<=0||U()<exp(-d/t)){m[a2][r2]=1;E+=d;}else m[a][r]=1;}}
    if(E)continue;nash++;auto ch=[&](M&m){string s;for(auto&b:m){int z=accumulate(b.begin(),b.end(),0);s+=z==0?'.':z==q?'#':char('0'+z);}return s;};
    string k=ch(e)+" "+ch(f)+" "+ch(u)+" "+ch(v);bool pr=k.find_first_of("123456789")==string::npos;vid[(pr?"простое ":"СЛОЖНОЕ ")+k]++;
    if(!pr&&pok.size()<2&&pok.insert(k).second){printf("  пример T=%d q=%d: ",T,q);for(M*m:{&e,&f,&u,&v}){for(auto&b:*m){for(char x:b)putchar(x?'#':'.');putchar(' ');}printf("| ");}puts("");}}
  int sl=0;long ns=0;for(auto&[k,n]:vid)if(k[0]!='\xd0'||k.substr(0,2)!="\xd0\xbf")sl++,ns+=n;printf("T=%d q=%d равномерность %d: запусков %ld, решений %ld, разных %zu, из них сложных %d (%ld раз)\n",T,q,bal,pusk,nash,vid.size(),sl,ns);int z=0;for(auto&[k,n]:vid)if(z++<6)printf("    %s x%d\n",k.c_str(),n);}

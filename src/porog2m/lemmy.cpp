// Проверка лемм 5 (+1/2), 14', 16', 17', G, 20 из porog2m.md на случайных накрытиях с запасом g <= 4. Написана отдельно от авторов текста, чтобы его опровергнуть.
// Строки с меткой X это нарочно испорченные утверждения: нарушения в них показывают, что проверка их ловит.
// запуск: ./lemmy зерно k секунд      или по спискам:  ./lemmy зерно 0 0 доля n41.txt n61.txt
#include <bits/stdc++.h>
using namespace std; typedef vector<char> VC;
int O; // сдвиг
struct Cf{int k; vector<int>A,B; VC a,b,S,D;};
mt19937 rn;
map<string,array<double,3>> st; // имя: число, нарушений, наибольшая доля
long prn=0;
void chk(const char*nm,double fact,double bound,const Cf&c,string ex=""){auto&t=st[nm];t[0]++; double r=bound>0?fact/bound:(fact>bound?9:1); if(fact>bound+1e-9){t[1]++; if(nm[0]!=88&&prn++<15){printf("НАРУШЕНИЕ %s: %g > %g k=%d %s A:",nm,fact,bound,c.k,ex.c_str()); for(int x:c.A)printf(" %d",x); printf(" B:");for(int x:c.B)printf(" %d",x);puts("");}} if(fact>0&&r>t[2])t[2]=r;}
Cf refl(const Cf&c,int m){Cf r=c; int Z=c.S.size(); auto neg=[&](const VC&v){VC w(Z,0);for(int i=0;i<Z;i++)w[Z-1-i]=v[i];return w;}; // Z нечётно, центр O
 auto nl=[](vector<int>v){for(int&x:v)x=-x;reverse(v.begin(),v.end());return v;};
 if(m&1){r.A=nl(r.A);r.a=neg(r.a);swap(r.S,r.D);} // x->-x: s'=y-x=d, d'=y+x=s
 if(m&2){r.B=nl(r.B);r.b=neg(r.b);VC s=r.S,d=r.D;r.S=neg(d);r.D=neg(s);} // y->-y: s'=x-y=-d, d'=-y-x=-s
 if(m&4){swap(r.A,r.B);swap(r.a,r.b);r.D=neg(r.D);} return r;}
int cnt(const VC&v){int s=0;for(char x:v)s+=x;return s;}
#include "lemmy.inc"
void test(const Cf&c){for(int m=0;m<8;m++)test1(refl(c,m));}
// наименьшее накрытие
struct HK{int nl,nr;vector<vector<int>>ad;vector<int>ml,mr,d; bool bfs(){queue<int>q;d.assign(nl,-1);for(int i=0;i<nl;i++)if(ml[i]<0){d[i]=0;q.push(i);}bool f=false;while(!q.empty()){int u=q.front();q.pop();for(int v:ad[u]){int w=mr[v];if(w<0)f=true;else if(d[w]<0){d[w]=d[u]+1;q.push(w);}}}return f;} bool dfs(int u){for(int v:ad[u]){int w=mr[v];if(w<0||(d[w]==d[u]+1&&dfs(w))){ml[u]=v;mr[v]=u;return true;}}d[u]=-1;return false;} int run(){ml.assign(nl,-1);mr.assign(nr,-1);int r=0;while(bfs())for(int i=0;i<nl;i++)if(ml[i]<0&&dfs(i))r++;return r;}};
bool cover(Cf&c,int gmax,int mode){ int k=c.k; int Z=2*O+1; c.a.assign(Z,0);c.b.assign(Z,0);c.S.assign(Z,0);c.D.assign(Z,0);for(int x:c.A)c.a[x+O]=1;for(int y:c.B)c.b[y+O]=1; HK h;h.nl=8*k+1;h.nr=8*k+1;h.ad.resize(h.nl);for(int x:c.A)for(int y:c.B)h.ad[x+y+4*k].push_back(y-x+4*k); for(auto&v:h.ad)shuffle(v.begin(),v.end(),rn); int m=h.run(); int g=m+2-c.A.size()-c.B.size(); if(g>gmax)return false;
 // случайное накрытие: каждая пара (l,r) паросочетания: выбрать l или r; условие замкнутости: если l не выбран, все соседи r выбраны => их l не выбраны
 int n=h.nl; vector<int> sel(n,-1); // 1: l в накрытии, 0: нет
 function<void(int)> off=[&](int s){vector<int>q{s};while(!q.empty()){int u=q.back();q.pop_back();if(sel[u]==0)continue;sel[u]=0;for(int v:h.ad[u]){int w=h.mr[v];if(w>=0&&sel[w]!=0)q.push_back(w);}}};
 for(int i=0;i<n;i++)if(h.ad[i].size()&&h.ml[i]<0)off(i);
 vector<vector<int>> back(n); for(int u=0;u<n;u++)for(int v:h.ad[u])back[v].push_back(u);
 auto on=[&](int s){vector<int>q{s};while(!q.empty()){int w=q.back();q.pop_back();if(sel[w]==1)continue;sel[w]=1;int r=h.ml[w];if(r<0)continue;for(int u:back[r])if(sel[u]!=1)q.push_back(u);}}; // r не выбран => все его соседи l выбраны
 for(int r=0;r<n;r++)if(back[r].size()&&h.mr[r]<0)for(int u:back[r])on(u);
 vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rn); if(mode==3)sort(o.begin(),o.end(),[&](int x,int y){return abs(x-4*k)<abs(y-4*k);}); for(int i:o)if(h.ad[i].size()&&sel[i]<0){ int w=mode==0?1:mode==1?0:mode==2?rn()%2:1; if(w)on(i);else off(i);} 
 for(int i=0;i<n;i++)if(h.ad[i].size()){ if(sel[i]==1)c.S[i-4*k+O]=1; else if(h.ml[i]>=0)c.D[h.ml[i]-4*k+O]=1;} for(int r=0;r<n;r++)if(0)c.D[r]=0;
 for(int x:c.A)for(int y:c.B)if(!c.S[x+y+O]&&!c.D[y-x+O]){puts("ошибка накрытия");exit(1);} return true;}
bool okq(const Cf&c){int s=cnt(c.S),d=cnt(c.D);if(s>2*c.k+1||d>2*c.k+1)return false;for(int q=0;q<2;q++){int u=0,v=0;for(int i=-4*c.k;i<=4*c.k;i++)if((i&1)==q){u+=c.S[i+O];v+=c.D[i+O];}if(max(u,v)>c.k+2)return false;}return true;}
int main(int ac,char**av){ rn.seed(atoi(av[1])); int k=atoi(av[2]); double sek=atof(av[3]); O=16*k+50; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 long nt=0,nq=0,nK=0;
 if(ac>4){ // файлы
  double dol=atof(av[4]); for(int z=5;z<ac;z++){ifstream f(av[z]);string l;while(getline(f,l)){ if(l[0]!='L'||rn()%100000>=dol*100000)continue; stringstream ss(l);string t,x,y,d,s;ss>>t>>x>>y>>d>>s; int h=(x.size()-1)/2;k=h/2; O=16*k+50; for(int mode=0;mode<2;mode++){Cf c;c.k=k;int Z=2*O+1;c.a.assign(Z,0);c.b.assign(Z,0);c.S.assign(Z,0);c.D.assign(Z,0); for(int i=0;i<(int)x.size();i++){if(x[i]=='.'||(mode&&x[i]=='?')){c.A.push_back(i-h);c.a[i-h+O]=1;} if(y[i]=='.'||(mode&&y[i]=='?')){c.B.push_back(i-h);c.b[i-h+O]=1;}} for(int i=0;i<(int)s.size();i++){if(s[i]=='#')c.S[i-2*h+O]=1;if(d[i]=='#')c.D[2*h-i+O]=1;} if((int)c.A.size()<2*k||(int)c.B.size()<2*k||!okq(c))continue; test(c);nt++; }}}
 } else while(el()<sek){ // блуждание
  Cf c;c.k=k; int fam=rn()%11; auto two=[&](int m,int w){vector<int>v;int l=w,r=2*k-w;int L=-(w+m+r)/2;for(int i=0;i<l;i++)v.push_back(L+i);for(int i=0;i<r;i++)v.push_back(L+l+m+i);return v;};
  if(fam>=7){int w=6+rn()%(k-6); int m=rn()%(2*k); if(fam==7)m=min(2*k,2*w+5+(int)(rn()%k)); c.B=two(m,w); if(fam<=8){int w2=max(1,min(k,w+(int)(rn()%9)-4)); c.A=two(m,w2);} else if(fam==9)c.A=two(rn()%(2*k),k); else {c.A=two(m,w); for(int&x:c.A)x=-x;} } else if(fam<=2){int m=rn()%(2*k);if(rn()%4==0)m=rn()%6;c.A=two(m,k);c.B=two(m,k);} else if(fam==3){c.A=two(0,k);c.B=two(0,k);} else if(fam==4){for(int i=0;(int)c.A.size()<2*k;i++)if(i%3!=1){c.A.push_back(i-3*k/2);}c.B=c.A;} else if(fam==5){int r=rn()%k;for(int i=0;i<k-r;i++){c.A.push_back(-(k+r)+2*r-r+ i - 0);} c.A.clear(); int m=2*(rn()%(k/2));for(int i=0;i<2*k-m;i++)c.A.push_back(i-k+m/2);for(int i=0;i<m/2;i++){c.A.push_back(-k+m/2-2-2*i);c.A.push_back(k-m/2+1+2*i);}sort(c.A.begin(),c.A.end());c.B=c.A;} else {for(int i=0;(int)c.A.size()<2*k;i++)if(i%4!=0&&i%4!=1||rn()%8==0)c.A.push_back(i-2*k);c.B=c.A;}
  auto norm=[&](vector<int>&v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());return v.front()>=-2*k&&v.back()<=2*k&&(int)v.size()>=2*k&&(int)v.size()<=2*k+4;};
  if(!norm(c.A)||!norm(c.B))continue; if(!cover(c,4,rn()%4))continue; int steps=k>60?60:300; int stag=0;
  for(int s=0;s<steps&&el()<sek;s++){ Cf d=c; int w=1+rn()%3; for(int j=0;j<w;j++){vector<int>&v=rn()%2?d.A:d.B; int m=rn()%4; if(m==0){v.erase(v.begin()+rn()%v.size());} else if(m==1){v.push_back(v[rn()%v.size()]+(int)(rn()%7)-3);} else if(m==2){v[rn()%v.size()]+=(int)(rn()%5)-2;} else {int i=rn()%2?rn()%min<int>(6,v.size()):v.size()-1-rn()%6; v[i]+=(int)(rn()%9)-4;} }
   if(rn()%3==0){d.B=d.A;} if(!norm(d.A)||!norm(d.B))continue; if(!cover(d,4,rn()%4)){ if(++stag>50)break; continue;} stag=0; int g=cnt(d.S)+cnt(d.D)+2-d.A.size()-d.B.size(); Cf e=d; // добавить лишние прямые до g<=4
   while(g<4&&rn()%2){int p=rn()%(8*k+1)-4*k;VC&v=rn()%2?e.S:e.D;if(!v[p+O]){v[p+O]=1;g++;}}
   c=d; nt++; bool q=okq(e); 
   if(q){nq++; test(e);} }
 }
 printf("k=%d проверено наборов %ld (блуждание: всего %ld)\n",k,ac>4?nt:nq,nt); for(auto&p:st)printf("  %-62s %10.0f наруш %4.0f  наиб. доля %.3f\n",p.first.c_str(),p.second[0],p.second[1],p.second[2]); }

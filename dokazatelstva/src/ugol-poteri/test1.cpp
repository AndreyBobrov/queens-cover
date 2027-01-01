// К ugol-poteri.md, раздел 4: теорема 1 и выбор l (вторая программа, рецензент). Запуск: ./test1 зерно секунды [файлы списков]. Порча «J+1» ловится редко, нужна минута
// Накрытие задаётся на всём прямоугольнике [0,W]x[0,H]; потери считаются по определению; угол любой из четырёх.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;}
map<string,array<ll,3>> Z; void z(const char*s,bool pl,bool rav=false){auto&a=Z[s];a[0]++;a[1]+=pl;a[2]+=rav;}
struct Nk{ vector<int>E,F; set<int>U,V; }; // возрастающие
Nk povorot(const Nk&q,int fx,int fy,bool osi){ Nk r; for(int x:q.E)r.E.push_back(fx*x); for(int y:q.F)r.F.push_back(fy*y); sort(r.E.begin(),r.E.end()); sort(r.F.begin(),r.F.end()); if(fx*fy==1){for(int u:q.U)r.U.insert(fx*u);for(int v:q.V)r.V.insert(fx*v);}else{for(int u:q.U)r.V.insert(fy*u);for(int v:q.V)r.U.insert(fy*v);} if(osi){swap(r.E,r.F); set<int>w; for(int v:r.V)w.insert(-v); r.V=w;} return r; }
bool nakr(const Nk&q){ for(int x:q.E)for(int y:q.F)if(!q.U.count(x+y)&&!q.V.count(y-x))return false; return true; }
void ugol(const Nk&q){ int a=q.E[0],c=q.F[0],W=q.E.back()-a,H=q.F.back()-c,M=min(W,H); if(M<2)return; int g=q.U.size()+q.V.size()+2-q.E.size()-q.F.size();
  vector<char>S(W+1),T(H+1),P(W+H+2+2*M); for(int x:q.E)S[x-a]=1; for(int y:q.F)T[y-c]=1; for(int u:q.U){int s=u-a-c; if(s>=0&&s<(int)P.size())P[s]=1;} auto w=[&](int i){return q.V.count(i+c-a)>0;}; vector<char>Wp(M+2),Wm(M+2); for(int i=0;i<=M+1;i++){Wp[i]=w(i);Wm[i]=w(-i);}
  vector<int>cs(M+2),ct(M+2),cp(P.size()+1); for(int i=0;i<=M;i++){cs[i+1]=cs[i]+S[i];ct[i+1]=ct[i]+T[i];} for(size_t i=0;i<P.size();i++)cp[i+1]=cp[i]+P[i];
  // следствие: выбор l по m
  for(int pov=0;pov<2;pov++){ int m=rnd(1,M); int N=min(cs[m+1],ct[m+1])-1; if(N<1)continue; int l=-1; for(int i=0;i<=m;i++)if((S[i]&&ct[i]>=cs[i])||(T[i]&&cs[i]>=ct[i]))l=i; int N1=min(cs[l],ct[l]); z("следствие: меньший размер у l не меньше N",N1<N,N1==N);
    if(l>0){ int p=cp[min<int>(2*m,P.size())]; int lam=!Wp[0]; for(int i=0;i<=l;i++){lam+=P[i]+Wm[i]-S[i]; lam+=P[i]+Wp[i]-T[i];} lam-=(T[l]?0:0); int p1=cp[l],p2=cp[2*l]-cp[l],ph=0; for(int i=0;i<=l;i++)ph=max(ph,cp[i+l]-cp[i]); z("nu <= 2g+3p",max(1,lam+max(0,p2-p1)+2*ph)>max(1,2*max(g,0)+3*p)); } }
  for(int l=1;l<=M;l++)for(int ob=0;ob<2;ob++){ auto&A=ob?T:S; auto&B=ob?S:T; auto&ca=ob?ct:cs; auto&cb=ob?cs:ct; auto&wp=ob?Wm:Wp; auto&wm=ob?Wp:Wm; if(!A[l]||cb[l]<ca[l])continue; int N=ca[l]; if(N<2)continue;
    int lam=!wp[0]; for(int i=0;i<=l;i++)lam+=P[i]+wm[i]-A[i]; for(int i=0;i<l;i++)lam+=P[i]+wp[i]-B[i]; z("lam <= 2g",lam>2*g,lam==2*g); z("  порча: lam <= 2g-1",lam>2*g-1);
    int p1=cp[l],p2=cp[2*l]-cp[l],ph=0; for(int i=0;i<=l;i++)ph=max(ph,cp[i+l]-cp[i]); int nu=max(1,lam+max(0,p2-p1)+2*ph); if(N<3*nu){ continue; }
    int d=0; for(int i=1;i<l;i++)if(A[i]||B[i])d=__gcd(d,i); d=__gcd(d,l); int L=l/d; string k=d>1?"d>1":"d=1"; z(("условие выполнено, "+k+(ph?", есть суммы":", сумм нет")+(lam?", потери":"")).c_str(),false);
    int ha=L-N,hb=L-cb[l]; z("дыр A <= lam+p2-p1",ha>lam+p2-p1,ha==lam+p2-p1); z("дыр B <= дыр A",hb>ha); int p=p1+p2,J=L-ha-hb-p-1; z("J >= N-2g-1-2p2",J<N-2*g-1-2*p2,J==N-2*g-1-2*p2); if(J<0)continue; bool ok=1; for(int j=0;j<=J;j++)ok&=wp[j*d]&&wm[j*d]; z("п.3: jd из W",!ok); if(J+1<L){bool o2=wp[(J+1)*d]&&wm[(J+1)*d]; z("  порча: J+1",!o2);}
    int s=0; for(int j=0;j<=J;j++)s+=!A[j*d]+!B[j*d]; s+=2*cp[J*d+1]; z("п.4: дыры+2*суммы <= lam",s>lam,s==lam); z("  порча: п.4 с lam-1",s>lam-1);
  } }
Nk sluch(){ Nk q; int t=rnd(0,3),d=rnd(1,5),L=rnd(6,40),W=d*L+(rnd(0,2)?0:rnd(0,3)),H=rnd(0,1)?W:W+rnd(-W/3,W/3); double dy=rnd(0,1)?0:ur()*.08,po=rnd(0,1)?0:ur()*.02; int e=rnd(0,d-1),x0=rnd(0,2)?W+H+5:rnd(0,W),shag2=rnd(1,6);
  auto lin=[&](int R){ vector<int>v; for(int i=0;i<=R;i++){ bool b=i%d==0; if(i>=x0&&i%d==e&&(i/d)%shag2==0)b=1; if(ur()<dy)b=0; if(ur()<po)b=1; if(i==0||i==R)b=1; if(b)v.push_back(i);} return v; }; q.E=lin(W);q.F=lin(H);
  if(t==0){ for(int i=rnd(0,4);i>0;i--)q.U.insert(rnd(0,W+H)); } if(t==1)for(int s=0;s<=W+H;s++)if(s%d==e&&e&&ur()<.97)q.U.insert(s); if(rnd(0,3)==0)for(int i=rnd(1,3);i>0;i--)q.V.insert(rnd(-W,H));
  double ps=t==2?ur()*.1:.001; vector<pair<int,int>>kl; for(int x:q.E)for(int y:q.F)kl.push_back({x,y}); if(t==3)shuffle(kl.begin(),kl.end(),G); int gr=rnd(W/2,W+H); for(auto[x,y]:kl)if(!q.U.count(x+y)&&!q.V.count(y-x)){ bool su=ur()<ps||x+y>gr; if(su)q.U.insert(x+y);else q.V.insert(y-x);} return q; }
int main(int c,char**v){ G.seed(atoi(v[1])); double T0=atof(v[2]); auto t0=chrono::steady_clock::now(); auto ist=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count()>T0;}; ll nn=0;
  if(c>3){ for(int f=3;f<c;f++){ ifstream in(v[f]); string s; while(getline(in,s)){ if(s.find('?')!=string::npos)continue; stringstream ss(s); string n,A,B,D,S; ss>>n>>A>>B>>D>>S; Nk q; int m=A.size(); for(int i=0;i<m;i++){if(A[i]=='.')q.E.push_back(i);if(B[i]=='.')q.F.push_back(i);} for(int i=0;i<(int)S.size();i++)if(S[i]=='#')q.U.insert(i); for(int i=0;i<(int)D.size();i++)if(D[i]=='#')q.V.insert(m-1-i); if(!nakr(q)){z("список: не накрытие",1);continue;} nn++; for(int fx:{1,-1})for(int fy:{1,-1})ugol(povorot(q,fx,fy,0)); if(ist())break; } } }
  else while(!ist()){ Nk q=sluch(); if(q.E.size()<2||q.F.size()<2)continue; if(!nakr(q))abort(); nn++; for(int fx:{1,-1})for(int fy:{1,-1}){ Nk r=povorot(q,fx,fy,0); if(nn%500==0&&!nakr(r))abort(); ugol(r);} }
  printf("накрытий %lld\n",nn); for(auto&[s,a]:Z)printf("%-52s случаев %10lld нарушений %9lld равенств %9lld\n",s.c_str(),a[0],a[1],a[2]); }

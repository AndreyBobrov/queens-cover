// К kraj-bez-progressij.md, раздел 9. ОПЫТ, не доказательство: отжиг ищет у угла большие рисунки без прогрессий, которые выдерживают потери.
// Запуск: ./besp2 X R зерно секунды Smin [наибольший пустой промежуток], например ./besp2 40 3 1 20 12 8
// Отступы 0..X. Клетки x+y<=X из S x T накрыты. Строка номер i (и столбец): потери + потери крайнего столбца выше неё <= 2(4+i-мимо). Прогрессии (шаг до 8) в S и T длиннее R штрафуются.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G; int X,R; int Smin,GP=1000;
struct Z{ vector<char>S,T,P,W; }; // W[w+X]
int prog(const vector<char>&A){ int s=0; for(int d=1;d*10<=X;d++){int h=0;for(int j=1;j<=10;j++)h+=!A[j*d]; s+=max(0,R-h);} return s; } // решётка d*Z от самого угла: на первых 10 шагах не меньше R дыр
int en(const Z&z,int*ch){ int ne=0,pot=0; static int A[400],B[400]; int na=0,nb=0; for(int i=0;i<=X;i++){if(z.S[i])A[na++]=i;if(z.T[i])B[nb++]=i;}
  for(int i=0;i<na;i++)for(int j=0;j<nb&&A[i]+B[j]<=X;j++)if(!z.P[A[i]+B[j]]&&!z.W[B[j]-A[i]+X])ne++;
  vector<int>pc(X+2),cw(X+2); for(int i=0;i<=X;i++)pc[i+1]=pc[i]+z.P[i];
  // потери столбца 0 выше y и строки 0 правее x
  vector<int>Ca(X+2),Rc(X+2); for(int y=X;y>=0;y--)Ca[y]=Ca[y+1]+max(0,z.P[y]+z.W[y+X]-z.T[y]),Rc[y]=Rc[y+1]+max(0,z.P[y]+z.W[X-y]-z.S[y]);
  int lim=14; for(int i=0;i<nb&&i<lim;i++){int y=B[i],L=0;for(int x=0;x+y<=X;x++)L+=max(0,z.P[x+y]+z.W[y-x+X]-z.S[x]); pot+=max(0,L+Ca[y]-2*(4+i-pc[y]));}
  for(int i=1;i<na&&i<lim;i++){int x=A[i],L=0;for(int y=0;x+y<=X;y++)L+=max(0,z.P[x+y]+z.W[y-x+X]-z.T[y]); pot+=max(0,L+Rc[x]-2*(4+i-pc[x]));}
  int pr=prog(z.S)+prog(z.T); int ma=0,mb=0; for(int i=0;i<=X/2;i++)ma+=z.S[i],mb+=z.T[i]; int raz=max(0,Smin-ma)+max(0,Smin-mb); for(auto*q:{&z.S,&z.T}){int c=0;for(int i=0;i<=X;i++){if((*q)[i])c=0;else if(++c>GP)raz++;}} ch[0]=ne;ch[1]=pot;ch[2]=pr;ch[3]=raz; return 2*ne+2*pot+2*pr+3*raz; }
int main(int c,char**v){ X=atoi(v[1]);R=atoi(v[2]);G.seed(atoi(v[3]));double TT=atof(v[4]);Smin=atoi(v[5]);if(c>6)GP=atoi(v[6]); auto ur=[&]{return (G()>>11)*0x1.0p-53;}; auto t0=chrono::steady_clock::now(); auto sek=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  int luch=1e9,zap=0,nul=0; Z lz; int lc[4]; while(sek()<TT){ zap++; Z z; z.S.assign(X+1,0);z.T=z.S;z.P=z.S;z.W.assign(2*X+1,0); double q=.3+.4*ur(),pp=ur(); for(int i=1;i<=X;i++){ if(ur()<q){z.S[i]=1;if(ur()<pp){z.P[i]=1;z.T[i]=1;}else z.W[X-i]=1;} if(!z.P[i]&&ur()<q){z.T[i]=1;z.W[X+i]=1;} } z.S[0]=z.T[0]=1; z.W[X]=1;
    int ch[4]; int e=en(z,ch); double T=6; double konec=min(TT,sek()+TT/4); double nach=sek(); while(e>0){ double s=sek(); if(s>konec)break; T=6*pow(0.05,(s-nach)/(konec-nach)); for(int it=0;it<50&&e>0;it++){ Z y=z; int k=G()%6,i=1+G()%X; if(k==0){bool a=!y.S[i];y.S[i]=a;if(a){if(y.T[i]&&ur()<.5){y.P[i]=1;y.W[X+i]=0;}else y.W[X-i]=1;}else{y.W[X-i]=0;if(y.P[i]){y.P[i]=0;if(y.T[i])y.W[X+i]=1;}}}
        else if(k==1){bool a=!y.T[i];y.T[i]=a;if(a){if(y.S[i]&&ur()<.5){y.P[i]=1;y.W[X-i]=0;}else y.W[X+i]=1;}else{y.W[X+i]=0;if(y.P[i]){y.P[i]=0;if(y.S[i])y.W[X-i]=1;}}}
        else if(k==2){y.P[i]^=1;} else if(k==3){int w=G()%(2*X+1);y.W[w]^=1;} else if(k==4){bool a=!y.P[i];y.P[i]=a;if(a){y.S[i]=y.T[i]=1;y.W[X+i]=y.W[X-i]=0;}else{y.W[X+i]=y.W[X-i]=1;}} else {int j=1+G()%X; swap(y.S[i],y.S[j]);swap(y.T[i],y.T[j]);swap(y.P[i],y.P[j]);swap(y.W[X+i],y.W[X+j]);swap(y.W[X-i],y.W[X-j]);}
        int c2[4];int f=en(y,c2); if(f<=e||ur()<exp((e-f)/T)){z=y;e=f;memcpy(ch,c2,sizeof ch);} } }
    if(e==0)nul++; if(e<luch){luch=e;lz=z;memcpy(lc,ch,sizeof lc);} if(e==0)break; }
  printf("X=%d R=%d Smin=%d: запусков %d, лучшее %d (не накрыто %d, лишние потери %d, прогрессии %d, нехватка %d)\n",X,R,Smin,zap,luch,lc[0],lc[1],lc[2],lc[3]); auto pe=[&](const char*n,const vector<char>&A,int o){printf("%s",n);for(int i=0;i<=X;i++)putchar(A[i+o]?'#':'.');puts("");}; pe("S  ",lz.S,0);pe("T  ",lz.T,0);pe("P  ",lz.P,0);pe("W+ ",lz.W,X); printf("W- ");for(int i=0;i<=X;i++)putchar(lz.W[X-i]?'#':'.');puts(""); }

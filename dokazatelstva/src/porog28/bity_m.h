// Поиск цепочки битовыми наборами (из bity83.h) для новой меры. Клетки цепочки стоят от x-L до x+P. Цена w = сумма R + max(0,L-h0) + max(0,P-t_j): t_j верхняя известная строка, h0 наименьшая высота строки 0 набора над крайней (ITOG6.md, раздел 3). Вид факта: 0 разность свободна, 1 разность занята, 2 сумма свободна, 3 сумма занята, 4 столбец занят, 5 столбец свободен.
// Раунд: из фактов прежних раундов по всем строкам сразу выводятся новые. Раунды хранятся, поэтому вывод противоречия восстанавливается назад; цена его: сумма R по разным ОПЛАЧЕННЫМ клеткам.
// Для клетки (X, y): разность X-y, сумма X+y. Оплачены выводы из занятой диагонали и из занятого столбца; бесплатны выводы из «свободный столбец накрыт».
#pragma once
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>
#include <array>
using namespace std;
struct Bity{ static const int WM=36,RM=60; typedef uint64_t u64; alignas(64) u64 H[RM+1][6][WM]; int W=0,O=0,poslR=0; vector<pair<int,int>> kletki,kl2; int cN=0,cL=0,cP=0; /* лучший вывод: сумма R, поле слева L и справа P */ int sdvig=0,tj=0,h0=0; /* посылки сдвинуты на -sdvig; наибольший отступ известной строки */ long nEst=0,nNet=0,nDolgo=0,rnd=0; bool dolgo=false;
 static inline void vpravo(u64*a,const u64*b,int y,int W){ // a[X] = b[X-y]
  const int w=y>>6,s=y&63; for(int i=0;i<min(w,W);i++)a[i]=0; if(w>=W)return; if(!s){ for(int i=w;i<W;i++)a[i]=b[i-w]; return; } a[w]=b[0]<<s; for(int i=w+1;i<W;i++)a[i]=b[i-w]<<s|b[i-w-1]>>(64-s); }
 static inline void vlevo(u64*a,const u64*b,int y,int W){ // a[X] = b[X+y]
  const int w=y>>6,s=y&63; int n=W-w; if(n<0)n=0; for(int i=n;i<W;i++)a[i]=0; if(!n)return; if(!s){ for(int i=0;i<n;i++)a[i]=b[i+w]; return; } for(int i=0;i<n-1;i++)a[i]=b[i+w]>>s|b[i+w+1]<<(64-s); a[n-1]=b[W-1]>>s; }
 bool bit(int r,int j,int x)const{ x+=O; return x>=0&&x<W*64&&H[r][j][x>>6]>>(x&63)&1; }
 // цена вывода спора «факты j и j^1 в месте x» после r раундов
 int soed(int r,int j,int x,const int*t,int n,const int*R){ struct F{int j,x,r;}; static F st[20000]; static unsigned mk[6][WM*64]; static unsigned k=0; if(++k==0){memset(mk,0,sizeof mk);k=1;} int z=0; static vector<int> cl; cl.clear(); auto add=[&](int a,int b,int c){ if(mk[a][b+O]==k)return; mk[a][b+O]=k; while(c>0&&bit(c-1,a,b))c--; st[z++]={a,b,c}; }; add(j,x,r); add(j^1,x,r);
  while(z){ F f=st[--z]; if(!f.r)continue; const int q=f.r-1; int li=-1,lo=0,lv=1<<30; auto ur=[&](int a,int b){ int c=q; while(c>0&&bit(c-1,a,b))c--; return c; }; auto proba=[&](int i,int v,int c){ if(c<lv){lv=c;li=i;lo=v;} };
   for(int i=0;i<n;i++){ const int y=t[i]; switch(f.j){
    case 1: if(bit(q,5,f.x+y)&&bit(q,2,f.x+2*y))proba(i,0,(ur(5,f.x+y)+ur(2,f.x+2*y))*64); break;
    case 3: if(bit(q,5,f.x-y)&&bit(q,0,f.x-2*y))proba(i,0,(ur(5,f.x-y)+ur(0,f.x-2*y))*64); break;
    case 4: if(bit(q,0,f.x-y)&&bit(q,2,f.x+y))proba(i,0,(ur(0,f.x-y)+ur(2,f.x+y))*64); break;
    case 0: if(bit(q,3,f.x+2*y))proba(i,1,ur(3,f.x+2*y)*64+R[i]); if(bit(q,4,f.x+y))proba(i,2,ur(4,f.x+y)*64+R[i]); break;
    case 2: if(bit(q,1,f.x-2*y))proba(i,1,ur(1,f.x-2*y)*64+R[i]); if(bit(q,4,f.x-y))proba(i,2,ur(4,f.x-y)*64+R[i]); break;
    case 5: if(bit(q,1,f.x-y))proba(i,1,ur(1,f.x-y)*64+R[i]); if(bit(q,3,f.x+y))proba(i,2,ur(3,f.x+y)*64+R[i]); break; } }
   if(li<0)return 1<<29; /* не бывает */ const int y=t[li]; switch(f.j){
    case 1: add(5,f.x+y,q); add(2,f.x+2*y,q); break;
    case 3: add(5,f.x-y,q); add(0,f.x-2*y,q); break;
    case 4: add(0,f.x-y,q); add(2,f.x+y,q); break;
    case 0: cl.push_back((f.x+y+O)*64+li); if(lo==1)add(3,f.x+2*y,q); else add(4,f.x+y,q); break;
    case 2: cl.push_back((f.x-y+O)*64+li); if(lo==1)add(1,f.x-2*y,q); else add(4,f.x-y,q); break;
    case 5: cl.push_back((f.x+O)*64+li); if(lo==1)add(1,f.x-y,q); else add(3,f.x+y,q); break; } }
  sort(cl.begin(),cl.end()); cl.erase(unique(cl.begin(),cl.end()),cl.end()); int s=0; kl2.clear(); pS=0; pL=pP=-100000; for(int c:cl){ const int X=(c>>6)-O; s+=R[c&63]; kl2.push_back({X,c&63}); const int x=X+sdvig; pL=max(pL,-x); pP=max(pP,x); } pS=s; return s+max(0,pL-h0)+max(0,pP-tj); }
 int pS=0,pL=0,pP=0;
 // Посылки fs (вид*2+значение, место). Возврат: -1 противоречия нет вовсе (или больше RM раундов: тогда dolgo); иначе цена найденного вывода, лучшего из pop.
 int est(const int*t,int n,const int*R,const array<int,2>*fs,int nf,int BB,int dost,int pop){ nEst++; dolgo=false; W=(2*BB+64)/64; W=(W+3)/4*4; if(W>WM){dolgo=true;return -1;} O=W*32; memset(H[0],0,sizeof H[0]); for(int i=0;i<nf;i++){ int x=fs[i][1]+O; if(x<0||x>=W*64)return -1; H[0][fs[i][0]][x>>6]|=1ull<<(x&63); }
  int best=-1;
  for(int r=0;;r++){ u64 sp=0; for(int j=0;j<6;j+=2)for(int w=0;w<W;w++)sp|=H[r][j][w]&H[r][j+1][w];
   if(sp){ for(int j=0;j<6;j+=2)for(int w=0;w<W;w++)for(u64 b=H[r][j][w]&H[r][j+1][w];b;b&=b-1){ int c=soed(r,j,w*64+__builtin_ctzll(b)-O,t,n,R); if(best<0||c<best){best=c;cN=pS;cL=pL;cP=pP;swap(kletki,kl2);} if(best<=dost||--pop<=0)return best; } return best; }
   if(r>=RM){dolgo=true;nDolgo++;return -1;} rnd++; const u64(*A)[WM]=H[r]; u64(*B)[WM]=H[r+1]; for(int j=0;j<6;j++)memcpy(B[j],A[j],W*8);
   for(int i=0;i<n;i++){ const int y=t[i]; alignas(64) u64 d0[WM],d1[WM],a0[WM],a1[WM],p[WM],q[WM],u[WM],v[WM]; vpravo(d0,A[0],y,W); vpravo(d1,A[1],y,W); vlevo(a0,A[2],y,W); vlevo(a1,A[3],y,W);
    for(int w=0;w<W;w++){ B[5][w]|=d1[w]|a1[w]; B[4][w]|=d0[w]&a0[w]; p[w]=d1[w]|A[4][w]; q[w]=a1[w]|A[4][w]; u[w]=A[5][w]&d0[w]; v[w]=A[5][w]&a0[w]; }
    vpravo(d0,p,y,W); vlevo(d1,q,y,W); vpravo(a0,u,y,W); vlevo(a1,v,y,W); for(int w=0;w<W;w++){ B[2][w]|=d0[w]; B[0][w]|=d1[w]; B[3][w]|=a0[w]; B[1][w]|=a1[w]; } }
   u64 iz=0; for(int j=0;j<6;j++)for(int w=0;w<W;w++)iz|=A[j][w]^B[j][w]; if(!iz){nNet++;return -1;} } } };

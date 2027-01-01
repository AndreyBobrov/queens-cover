// К kraj-bez-progressij.md, теорема 7г: самый короткий возможный хвост (вторая программа, рецензент, написана по тексту).
// Запуск: ./hvosty7g k1 k2 d h i m0 [0 или 1]. Последнее 1: в m(q) брать только число k/q+const. Для каждого k от k1 до k2 свой перебор.
// n[s], 0<=s<2d: длина хвоста в столбцах s+2di. Вектор потолков N. Правило считается прямо по клеткам: сколько p дают отдельную потерю; если больше, чем есть потерь, один из трёх хвостов короче.
// Правило для хвоста kap применяется, только если он заведомо кончился раньше правого края (kap+2d*N < 2k-1).
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; int k,d,h,i0,m0,oc,M; double Q; double mq[64]; int LAM; long uz; int pmaxv,stroka; 
double ocen(int q){ double a=q%2==0? (k-14.0)/q+6.5*q+7 : (k-6.5)/q+9.0*q+2; if(3*q*q+19>k){ if(oc){puts("оценка не годится");exit(1);} a=1e9; } if(!oc){ a=min(a,4.0*k/q+1); if(3*q*q+19<=k)a=min(a,(2.0*k+2)/q+2);} return a+1.5*i0; }
bool hvataet(const V&n){ for(int q=2;q<=M;q++)if(M%q==0){ double s=0; for(int u=0;u<q;u++){ double c=0; for(int r=u;r<M;r+=q)c+=min<double>(n[r],mq[M]+LAM); s+=min(c,mq[q]); } if(s+LAM<Q-1e-9)return false; } return true; }
// число p, дающих потерю, при длинах n; место хвоста kap с номером x не накрыто
int skolko(const V&n,int kap,int s){ int x=n[kap],t=((kap-s)%M+M)%M,c=0; bool resh=t%d==0; for(int p=1;;p++){ int stolb=M*p-t+kap+M*x; // столбец: разность строки M*p-t и столбца равна -(kap+M*x)
    int i=(stolb-s)/M; if((stolb-s)%M)abort(); if(i>=n[s])break; int sum=stolb+M*p-t,r=sum%M,q=sum/M; if(q>=n[r])break; if(!resh&&n[t]<p+2*(LAM+h)+1)break; c++; if(c>LAM+(resh?h:0)){ stroka=max(stroka,M*p-t); if(!resh)stroka=max(stroka,M*(p+LAM+h)); return c; } } return c; }
set<V> bylo; int X; V otv;
bool isk(const V&n){ uz++; if(*min_element(n.begin(),n.end())<X||!hvataet(n))return false; if(!bylo.insert(n).second)return false;
  for(int kap=0;kap<M;kap++){ if(kap+M*n[kap]>=2*k-1)continue; for(int s=0;s<M;s++){ int t=((kap-s)%M+M)%M; int pot=LAM+(t%d==0?h:0); if(skolko(n,kap,s)<=pot)continue; 
      set<int> v={s,t,((s-t)%M+M)%M}; for(int j:v){ if(j==kap)continue; V y=n; while(y[j]>0&&skolko(y,kap,s)>pot)y[j]--; if(skolko(y,kap,s)>pot)continue; if(isk(y))return true; }
      if(v.count(kap)){ /* укоротить сам kap: это другой наименьший хвост, но для полноты */ V y=n; while(y[kap]>0&&skolko(y,kap,s)>pot)y[kap]--; if(skolko(y,kap,s)<=pot&&isk(y))return true; }
      return false; } }
  otv=n; return true; }
int main(int c,char**v){ int k1=atoi(v[1]),k2=atoi(v[2]); d=atoi(v[3]);h=atoi(v[4]);i0=atoi(v[5]);m0=atoi(v[6]);oc=c>7?atoi(v[7]):0; M=2*d; int naim=1e9; for(k=k1;k<=k2;k++){ LAM=8+2*i0; for(int q=2;q<=M;q++)if(M%q==0)mq[q]=ocen(q); Q=k-4.5-1.5*i0-(1+h)*(18+4*i0+2*m0)-d; int verh=(int)ceil(mq[M]+LAM); /* в hvataet берётся min(n, m(2d)+потери) без округления: это нужно для перехода ко всем k */ stroka=0; for(X=0;X<400;X++){ bylo.clear(); uz=0; bool e=false; for(int kap=0;kap<M&&!e;kap++){ V n(M,verh); n[kap]=X; e=isk(n);} if(e)break; }
    naim=min(naim,M*X-1); if(k==k1||k==k2){ printf("k=%d d=%d h=%d i0=%d m0=%d оценка %d: хвосты не короче %d, разности подряд до %d; строки нужны до %d шагов; потолки",k,d,h,i0,m0,oc,X,M*X-1,(stroka+d-1)/d); for(int z:otv)printf(" %d",z); puts(""); fflush(stdout);} } if(k2>k1)printf("наименьшее по k от %d до %d: %d\n",k1,k2,naim); }

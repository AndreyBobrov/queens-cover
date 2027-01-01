// К ugol-poteri.md, раздел 7: таблицы I и R1 для всех рисунков дыр и размах соседнего угла (шаги 1-4 теоремы 3).
// Запуск: ./shag k RZ HM  (RZ размах сплошного угла, HM наибольшее число дыр). В тексте: ./shag 587 125 8 и ./shag 587 72 4
// Рисунок: h дыр на краю, из них первые q нечётных мест 1,3,..,2q-1 дыры, а 2q+1 нет; прочие места любые (обход с отсечением, места не ограничены).
// I(h,q) = худшее по рисункам min по j0 числа ro*l+1 (лишние прямые одного вида на крайней линии), R1(h,q) худшее max по j0 размаха сплошной полосы.
#include <bits/stdc++.h>
using namespace std; int k,RZ,HM; vector<int>X; bool D[4000]; int H0,rez; double best; vector<int>bX; long uz;
// rez=0: вернуть -(ro*l+1); rez=1: R1
double opc(int r,int j0){ int h=X.size(),hb=0; for(int x:X)hb+=x<j0; int i0=j0-hb,h1=h-hb,l=18+4*i0-2*h1,c=0,N=0,last=h?X.back():0; double ro=1;
  for(;;){ N++; if(j0+N+1>RZ)return -1e6; if(!D[j0+N+1])c++; int cc=c-min(r,max(0,j0+N+1-max(last,j0+2))); if(cc<=0)return -1e6; if(cc>l)break; ro=max(ro,double(N)/cc); }
  return rez? k-4.5-1.5*i0-ro*l-3-j0 : -(ro*l+1); }
double val(int r,int upto){ double b=-1e6; int mx=X.empty()?0:X.back(); for(int j0=0;j0<=mx+1;j0++){ if(D[j0]||D[j0+1]||D[j0+2])continue; if(r&&j0+2>upto)continue; b=max(b,opc(r,j0)); } return b; }
void f(int r,int upto){ uz++; double v=val(r,upto); if(v>=best)return; if(!r&&upto>=2*H0){best=v;bX=X;return;} if(upto>RZ)return;
  int z=upto+1; bool nado=z%2&&z<2*H0, nelzya=z==2*H0+1; if(r&&!nelzya){X.push_back(z);D[z]=1;f(r-1,z);X.pop_back();D[z]=0;} if(!nado)f(r,z); }
int main(int c,char**v){ k=atoi(v[1]);RZ=atoi(v[2]);HM=atoi(v[3]); double R[9][9],I[9][9];
  for(int h=0;h<=HM;h++)for(int q=0;q<=h;q++){ H0=q; for(rez=0;rez<2;rez++){best=1e9;uz=0;f(h,0);(rez?R:I)[h][q]=rez?best:-best; if(!rez){printf("дыр %d q %d: I <= %.1f (рисунок",h,q,-best);for(int x:bX)printf(" %d",x);printf(")");} else {printf(", R1 >= %.1f (",best);for(int x:bX)printf(" %d",x);puts(" )");}} }
  int Jm=1e9; for(int s=0;s<=HM;s++)for(int u=0;s+u<=8&&u<=HM;u++){ double Js=1e9; char w[300]=""; for(int q=0;q<=s;q++)for(int t=0;t<=u;t++){ int B=max(0,18+3*q-2*s-2*u),Bt=max(0,18+3*t-2*s-2*u);
      double Z0=k-14-2*(I[s][q]+I[u][t]); double J=ceil(Z0-2*(B+s+Bt+I[s][q]))-1; J=min(J,floor(2*min(R[s][q],R[u][t])-Z0)); if(Z0/2>R[u][t])J=-1; 
      if(J<Js){Js=J;sprintf(w,"q %d t %d, I %.0f %.0f, Z0 %.0f, трат %d и %d",q,t,I[s][q],I[u][t],Z0,B,Bt);} }
    printf("дыр S %d T %d: размах второго угла >= %.0f (%s)\n",s,u,Js,w); Jm=min(Jm,(int)Js);} printf("k %d RZ %d: наименьший размах %d\n",k,RZ,Jm); }

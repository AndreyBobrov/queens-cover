// К kraj-bez-progressij.md, теорема 6а: худший рисунок дыр (первая программа). Запуск: ./kraj k RZ oplata hmax  (oplata 0: строки, дыры не оплачены; 1: столбцы, дыры оплачены)
// Рисунок: h дыр (места любые). База j0: j0,j0+1,j0+2 свободны, i0 свободных ниже, l=18+4*i0, ro = max N/(число свободных j0+2..j0+N+1).
// M = k-52-10*i0-2*(ro*l+1)-j0: до этого отступа все разности у столбцов заняты. Печатает худшее по рисункам max по j0. Нужно M>=125.
#include <bits/stdc++.h>
using namespace std; int k,RZ,OPL; vector<int>X; bool D[4000]; double best; vector<int>bX; long uz;
double opc(int r,int j0){ int h=X.size(),hb=0; for(int x:X)hb+=x<j0; int i0=j0-hb,l=18+4*i0-(OPL?2*(h-hb):0),c=0,N=0,last=h?X.back():0; double ro=1;
  for(;;){ N++; if(j0+N+1>RZ)return -1e6; if(!D[j0+N+1])c++; int cc=c-min(r,max(0,j0+N+1-max(last,j0+2))); if(cc<=0)return -1e6; if(cc>l)break; ro=max(ro,double(N)/cc); }
  return k-52-10*i0-2*(ro*l+1)-j0; }
double val(int r,int upto){ double b=-1e6; int mx=X.empty()?0:X.back(); for(int j0=0;j0<=mx+1;j0++){ if(D[j0]||D[j0+1]||D[j0+2])continue; if(r&&j0+2>upto)continue; b=max(b,opc(r,j0)); } return b; }
void f(int r,int upto){ uz++; double v=val(r,upto); if(v>=best)return; if(!r){best=v;bX=X;return;} if(upto>RZ)return;
  int z=upto+1; X.push_back(z);D[z]=1;f(r-1,z);X.pop_back();D[z]=0; f(r,z); }
int main(int c,char**v){ k=atoi(v[1]);RZ=atoi(v[2]);OPL=atoi(v[3]);int HM=atoi(v[4]); for(int h=0;h<=HM;h++){best=1e9;uz=0;f(h,0);printf("оплата %d, дыр %d: M >= %.1f, узлов %ld, рисунок",OPL,h,best,uz);for(int x:bX)printf(" %d",x);puts("");fflush(stdout);} }

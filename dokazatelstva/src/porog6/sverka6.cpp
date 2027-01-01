// Цены пар по тексту porog6.md (раздел 3) против таблиц первой программы при k = 1500. Формулы набраны отдельно, число 4 полным перебором. Программа к цене пары сразу прибавляет края: номер верхней строки и sigma'.
// g++ -O3 -march=native -std=c++17 -w -DNMAX=44 -o sverka6 sverka6.cpp && ./sverka6 2 4 && ./sverka6 3 3        (delta от 2 до 40, дальше каждое седьмое). При delta = 1 программа берёт третье число леммы К, k+4,5, текст его не разрешает; такая цена больше k и ничего не закрывает: это проверяется отдельно.
#define main main_razbor
#include "razbor_c.cpp"
#undef main
typedef double D; map<array<int,4>,vector<vector<D>>> fi; // phi: наибольшее по N <= a
const vector<vector<D>>& PHI(int k,int p,int d,int R){ auto&f=fi[{k,p,d,R}]; if(f.size())return f; const D al=2+2./d,be=2+4./d; f.assign(d+1,vector<D>(R+1,0)); for(int N=1;N<=d;N++)for(int x=0;x<=R;x++){ const D I=max(1,N-x),ob=2.5*(1+(d-N)*be)+1.5*((d-N)*al+p),op=N*(d-I)*al/I; f[N][x]=max(f[N-1][x],min(N*((D)k/d+3.5+1./d)+ob+op,N*((D)k/d+1.5+al+be)+ob+op/2)); } return f; }
D cislo(int k,int p,int d,int l,int R,int J){ const bool malo=1000L*d<=39L*(4*k+1),tret=d>1&&3L*d*d+19<=k; const D N=min(J/2.,(D)d),al=2+2./d,be=2+4./d; D M=4.*k/d+1; if(malo)M=min(M,2.*k/d+2+2./d); if(tret)M=min(M,d%2?(D)k/d+9.*d+2-6.5/d:(D)k/d+6.5*d+7-14./d);
  D z=N*M+l; if(!malo)return z; z=min(z,N*((D)k/d+20+47./d)+(2*d+p+2)*max(3.,.5+R/4.)+l+1); z=min(z,N*((D)k/d+2+2./d)+3.5*(d*be+1)+3*(d*al+p)+(.5+R/4.)*d*al+l+1);
  auto&f=PHI(k,p,d,R); D w=0; for(int a=max(0,min(J,2*d)-d);a<=min(d,J);a++)for(int x=0;x<=R;x++)w=max(w,f[a][x]+f[min(d,J-a)][R-x]); return min(z,w/2); }
D Ztekst(int k,int p,int q,int d,int l,int sg,int sq,int y){ const int R=p?2*p+sg:l; D z=cislo(k,p,d,l,R,2*q+sq); if(p&&y>=d)z=min(z,cislo(k,p,d,l,R,R+(2*p+sg)/(y/d))+p+sg/2.); return z; }
int main(int c,char**v){ K=1500; LL=atoi(v[1]); SG=atoi(v[2]); CC=.6; HH=900; setenv("MARG","220",1); setenv("XM","200",1); setenv("VV","400",1); setenv("UL","80",1); setenv("GR","40",1); podgotov(); long n=0,nizhe=0,hn=0,vyshe=0; D izb=0;
  for(int g:{0,3,6,9,12,15}){ tablY(g); for(int p=0;p<NM;p++){ if(g&&!p||p&&YR[g]&&YR[g]<p)continue; for(int q=p+1;q<NM;q+=1+q/8){ D m=0; for(int d=900;d>=2;d-=d>40?7:1){ const D t=Ztekst(K,p,q,d,LL,SG,SG,YR[g])+q+SG,s=ZTY[g][p][q][d]; n++; nizhe+=s<t-1e-6; if(s>t+1.01){vyshe++;izb=max(izb,s-t);} m=max(m,Ztekst(K,p,q,d,LL,SG,8,YR[g])+q+8); hn+=ZVY[g][p][q][d]<m-1e-6; } } } fi.clear(); }
  int odin=INT_MAX; for(int g=0;g<NYR;g++)if(ZTY[g])for(int p=0;p<(g?NM:1);p++)for(int q=p+1;q<NM;q++)odin=min<int>(odin,ZTY[g][p][q][1]); printf("при delta = 1 наименьшая цена %d, порог %d\n",odin,THR);
  printf("(%d,%d): цен %ld, в программе ниже текста %ld, выше больше чем на округление %ld (до %.1f); хвостов столько же, ниже текста %ld\n",LL,SG,n,nizhe,vyshe,izb,hn); return nizhe||hn; }

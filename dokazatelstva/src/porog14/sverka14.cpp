// Цены пар по тексту porog14.md (леммы 2, 2а, К) против таблиц первой программы. Формулы набраны отдельно, число 4 полным перебором.
// g++ -O3 -march=native -std=c++17 -w -DNMAX=44 -o sverka14 sverka14.cpp && ./sverka14 2 4 && ./sverka14 3 3
#define main main_razbor
#include "razbor14.cpp"
#undef main
typedef double D; map<array<int,5>,D> pam4;
D cislo4(int k,int p,int d,int R,int J){ auto&o=pam4[{k,p,d,R,J}]; if(o)return o; const D al=2+2./d,be=2+4./d; vector<vector<D>> f(d+1,vector<D>(R+1,0)); for(int N=1;N<=d;N++)for(int x=0;x<=R;x++){D I=max(1,N-x); f[N][x]=max(f[N-1][x],N*((D)k/d+3.5+1./d)+2.5*(1+(d-N)*be)+1.5*((d-N)*al+p)+N*(d-I)*al/I);} // N1 <= a
  D w=0; for(int a=0;a<=min(d,J);a++)for(int x=0;x<=R;x++)w=max(w,f[a][x]+f[min(d,J-a)][R-x]); return o=w/2; }
D lemma2(int k,int p,int d,int l,D R,int J){ const int n=4*k+1; const bool malo=10000L*d<=107L*n,pust=3L*d*d+19<=k; const D N=min(J/2.,(D)d),al=2+2./d,be=2+4./d; D M=4.*k/d+1; if(malo||pust)M=min(M,2.*k/d+2+2./d); if(pust)M=min(M,d%2?(D)k/d+9.*d+2-6.5/d:(D)k/d+6.5*d+7-14./d);
  D z=N*M+l; if(malo){ z=min(z,N*((D)k/d+20+47./d)+(2*d+p+2)*max(3.,.5+R/4)+l+1); z=min(z,N*((D)k/d+2+2./d)+3.5*(d*be+1)+3*(d*al+p)+(.5+R/4)*d*al+l+1); z=min(z,cislo4(k,p,d,(int)R,J)); } return z; }
D tekst(int k,int p,int q,int d,int l,int sg,int sq,long y){ const int R=p?2*p+sg:l; D z=lemma2(k,p,d,l,R,2*q+sq); if(p&&y>=d)z=min(z,lemma2(k,p,d,l,R,R+(2*p+sg)/(int)(y/d))+p+sg/2.); return z; }
int main(int c,char**v){ K=3500; LL=atoi(v[1]); SG=atoi(v[2]); CC=.6; HH=800; setenv("MARG","120",1); setenv("XM","100",1); setenv("VV","250",1); podgotov(); long n=0,nizhe=0,vyshe=0,dal=0,hv=0,hn=0; D izb=0;
  for(int g=0;g<NYR;g++){ tablY(g); for(int p=0;p<NM;p++){ if(g&&!p)continue; if(p&&YR[g]&&YR[g]<p)continue; for(int q=p+1;q<NM;q++){ D m=0; for(int d=900;d>=1;d--){ D t=tekst(K,p,q,d,LL,SG,SG,YR[g]),s=ZTY[g][p][q][d]; n++; nizhe+=s<t-1e-6; if(s>t+1.01){(d<128?vyshe:dal)++;izb=max(izb,s-t);} m=max(m,tekst(K,p,q,d,LL,SG,8,YR[g])); hv++; hn+=ZVY[g][p][q][d]<m-1e-6; } } } }
  printf("(%d,%d): цен %ld, в программе ниже текста %ld, выше больше чем на округление %ld при δ < 128 и %ld дальше, где программа числа 4 не считает (до %.1f); хвостов до 900 %ld, ниже текста %ld\n",LL,SG,n,nizhe,vyshe,dal,izb,hv,hn); return nizhe||hn; }

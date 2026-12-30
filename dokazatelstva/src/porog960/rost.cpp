#define main main_x
#include "derevo.cpp"
#undef main
// Для каждого целого d до 0,002(4 k0+1): Psi/k, Psi^c/k и оценка пары I/k не растут с k (сетка k от k0). Проверяет довод о всех больших досках.
int main(int c,char**a){ double k0=atof(a[1]); int D=(int)(.002*(4*k0+1)); vector<double> ks; for(double k=k0;k<4*k0;k=floor(k*1.05)+1) ks.push_back(k); for(double k=4*k0;k<1e11;k*=5) ks.push_back(floor(k)); vector<pair<int,int>> P={{0,0},{2,0},{22,7},{80,36}}; vector<double> pr(P.size()*3*(D+1),1e18); long n=0,bad=0; double hud=0;
 for(double k:ks) for(int d=1;d<=D;d++){ Otkl o=otkl(k,d); for(size_t z=0;z<P.size();z++){ int R=P[z].first,p=P[z].second; double x=perel(o,d,p,false),y=perel(o,d,p,true); double Cx=d*o.mA,W=d*o.m2+1+1.5*(d*o.mA+p),F=0; for(int u=0;2*u<=R;u++)F=max(F,fU(u,Cx,W)+fU(R-u,Cx,W)); double I=min(R*(2*k/d+1)+2*x+d,R*k/d+2*y+d+F+3.5*R); double q[3]={x/k,y/k,I/k}; for(int t=0;t<3;t++){ double&w=pr[(z*3+t)*(D+1)+d]; n++; if(q[t]>w*(1+1e-12)){bad++;hud=max(hud,q[t]/w-1);} w=q[t]; } } }
 printf("k0=%.0f: значений k %zu до %.1g, расстояний %d, сравнений %ld, ростов %ld, наибольший %.3g\n",k0,ks.size(),ks.back(),D,n,bad,hud); }

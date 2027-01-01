// Цена пары строк в новой мере. Числа 1-3: лемма 2 (ITOG5.md, раздел 2); число 4: сумма по всем классам сразу (ITOG6.md, раздел 4); промежуток: ITOG6.md, раздел 2. Z оценивает половину (минусы + плюсы).
// Граница размеров классов d <= gamma*n по k: лемма 8н (recenzent2/ITOG_VTORAYA.md, раздел 5). За границей 4k/d+1, а при B8=1 ещё лемма 8б (только в числе 1).
#pragma once
#include <bits/stdc++.h>
using namespace std;
const int HM=1760, PR=60, PV=112;
static int envC(const char*s,int d){ const char*g=getenv(s); return g?atoi(g):d; }
static const int PORC=envC("PORCHA",0), B8=envC("B8",0), CH4=envC("CH4",1); // CH4=0: без числа 4
int gammaZak(double k){ return k>=2800?107:k>=1770?106:k>=1294?105:k>=1020?104:k>=842?103:k>=717?102:k>=624?101:k>=552?100:0; } // наибольшая законная граница в десятитысячных
struct Cena{ double k=0; int l=0; int LIM=0,LB=0; vector<double> eps; map<pair<int,int>,vector<vector<double>>> T4;
 bool init(double k_,int l_){ k=k_; l=l_; const int g=envC("GAMMA",gammaZak(k)); if(g>gammaZak(k))return false; LIM=(int)(g*(4*(long)k+1)/10000); if(envC("L7P",0)&&k>=587)LIM=(int)(39*(4*(long)k+1)/1000); /* лемма 7+ (ITOG6.md, раздел 12): граница 0,039n; не рецензирована, выключатель L7P=1 */ T4.clear();
  static const double tab[7][2]={{.0115,.257},{.0135,.263},{.0150,.268},{.0175,.277},{.0200,.286},{.0225,.295},{.0250,.306}}; LB=B8&&k>=1000?(int)floor(.0250*(4*k+1)-1e-6):0; eps.assign(LB+2,1); for(int d=1;d<=LB;d++)for(auto&t:tab)if(d<=t[0]*(4*k+1)-1e-6){eps[d]=t[1];break;} return true; }
 double klass(int d){ double v=4*k/d+1; const bool mal=3.0*d*d+19<=k; if(d<=LIM||mal)v=min(v,2*k/d+2+2.0/d); if(mal&&d>=2)v=min(v,d%2?k/d+9.0*d+2-6.5/d:k/d+6.5*d+7-14.0/d); return v; } // M(d): для правил о классах
 double klass1(int d){ double v=klass(d); if(d>LIM&&d<=LB)v=min(v,2+(2*k+2)/((1-eps[d])*d)); return v; }
 // число 4: f(N,x) = N(k/d+3,5+1/d)+2,5(1+(d-N)b)+1,5((d-N)a+p)+N(d-I)a/I, I = max(1,N-x); f(0) = 0. По x выпукла до N-1, дальше постоянна: наибольшее по x1+x2 = R стоит в одной из точек 0, R, N1-1, R-N2+1.
 double f4(int N,int x,int p,int d){ if(N<=0)return 0; const double a=2+2.0/d,b=2+4.0/d; const int I=max(1,N-x); return N*(k/d+3.5+1.0/d)+2.5*(1+(d-N)*b)+1.5*((d-N)*a+p)+N*(d-I)*a/I; }
 const vector<double>& tab4(int p,int R,int d){ auto&v=T4[{p,R}]; if(v.empty())v.resize(LIM+1); auto&w=v[d]; if(w.empty()){ w.assign(2*d+1,0); for(int A=0;A<=d;A++)for(int B=0;B<=A;B++){ double m=0; for(int x:{0,R,A-1,R-B+1})if(x>=0&&x<=R)m=max(m,f4(A,x,p,d)+f4(B,R-x,p,d)); w[A+B]=max(w[A+B],m); } for(int j=1;j<=2*d;j++)w[j]=max(w[j],w[j-1]); } return w; }
 // J плохих классов вместе (минусы и плюсы)
 double ZJ(int J,int R,int p,int d){ J=max(0,J-(PORC==11?2:0)); const double N=min(J/2.0,(double)d); double z=N*klass1(d)+l; if(d<=LIM){ const double x=(1+R/2.0)/2; z=min(z,N*(k/d+20+47.0/d)+(2.0*d+p+2)*max(3.0,x)+l+1); z=min(z,N*(k/d+2+2.0/d)+3.5*(2.0*d+5)+3*(2.0*d+2+p)+x*(2.0*d+2)+l+1); if(CH4)z=min(z,tab4(p,R,d)[min(J,2*d)]/2); } return z; }
 double Z(int R,int p,int q,int sg,int d){ return ZJ(2*q+sg,R,p,d); }
 // Промежуток: p >= 1, строка p не ниже y над крайней, d <= y, e = [y/d]: классов не больше R_p+[(2p+sigma')/e], ещё 2p+sigma' отдельных мест.
 double Zprom(int R,int p,int sgv,int y,int d){ const int e=y/d+(PORC==13); return ZJ(R+(2*p+sgv)/e,R,p,d)+(PORC==12?0:p+sgv/2.0); }
 // Наибольшая цена по расстояниям от lo до hi (hi < 0: без верхней границы). Дальше D1 число классов постоянно (J/2), мест в классе 4k/d+1: цена падает.
 double maxZ(int R,int p,int q,int sg,int lo,int hi){ if(lo<1)return 1e18; if(hi<0)hi=INT_MAX; const int D1=max({LIM,LB,(2*q+sg)/2+1}); double m=0; for(int d=lo;d<=min(hi,D1);d++)m=max(m,Z(R,p,q,sg,d)); if(hi>D1)m=max(m,Z(R,p,q,sg,max(lo,D1+1))); return m; } };
struct Tabl{ Cena C; double k; int L,SG,H,n0,A,B; bool sk; vector<vector<float>> z,s; float Z0[PV][HM],Z0S[PV][HM]; // z цена пары, s хвост (все расстояния >= d, верхняя строка на любой высоте); Z0, Z0S до строки f_0 (скопления)
 int Rr(int p){ p+=n0; return p?2*p+SG:L; }
 float vysoko(int R,int p,int q,int niz){ if(SG>=8)return 0; return (float)C.maxZ(R,p,n0+q,8,max(1,(int)k-1-niz),-1); } // верхняя строка выше k-1: вместо sigma 8; нижняя строка пары не выше niz
 bool init(double k_,int L_,int SG_,int H_,int n0_,bool sk_,int A_,int B_){ k=k_;L=L_;SG=SG_;H=H_;n0=n0_;sk=sk_;A=A_;B=B_; if(!C.init(k,L))return false; z.assign(PR*PV,{}); s.assign(PR*PV,{}); if(sk)for(int q=0;q<PV;q++){ for(int d=0;d<=H+1;d++)Z0[q][d]=(float)C.maxZ(L,0,n0+q,SG,A+d,B<0?-1:B+d); float m=max((float)C.maxZ(L,0,n0+q,SG,A+H+2,-1),vysoko(L,0,q,0)); for(int d=H+1;d>=0;d--){ m=max(m,(float)C.Z(L,0,n0+q,SG,max(1,A+d))); Z0S[q][d]=m; } } return true; }
 void zap(int p,int q){ auto&a=z[p*PV+q]; auto&b=s[p*PV+q]; a.assign(HM+32,1e9f); b.assign(HM+32,1e9f); int R=Rr(p); for(int d=max(1,q-p);d<=H+1;d++)a[d]=(float)C.Z(R,n0+p,n0+q,SG,d); float m=max((float)C.maxZ(R,n0+p,n0+q,SG,H+2,-1),vysoko(R,n0+p,q,sk?max(B,0)+H:H)); for(int d=H+1;d>=0;d--){ if(d>=q-p)m=max(m,a[d]); b[d]=m; } }
 const float* ZT(int p,int q){ auto&a=z[p*PV+q]; if(a.empty())zap(p,q); return a.data(); }
 const float* SZ(int p,int q){ auto&a=z[p*PV+q]; if(a.empty())zap(p,q); return s[p*PV+q].data(); } };

// Цена пары строк в новой мере. Числа 1-3: лемма 2 (ITOG5.md); число 4: леммы 3 и 4 (ITOG6.md, разделы 4 и 13); промежуток: ITOG6.md, раздел 2. Z оценивает половину (минусы + плюсы).
// Размеры классов точны при d <= 0,039n, k >= 587 (лемма 7+, ITOG6.md, раздел 12 и recenzent2/ITOG_KLASSY.md). За границей 4k/d+1.
#pragma once
#include <bits/stdc++.h>
using namespace std;
const int HM=1760, PR=60, PV=112;
static int envC(const char*s,int d){ const char*g=getenv(s); return g?atoi(g):d; }
static const int PORC=envC("PORCHA",0), CH4=envC("CH4",2); // CH4: 0 без числа 4, 1 только лемма 3, 2 леммы 3 и 4
const int JCAP=150; // число 4 считается при J не больше JCAP
struct Cena{ double k=0; int l=0; int LIM=0; map<pair<int,int>,vector<vector<double>>> T4;
 bool init(double k_,int l_){ k=k_; l=l_; const int g=envC("GAMMA",390); if(g>390||k<587)return false; LIM=(int)(g*(4*(long)k+1)/10000); T4.clear(); return true; }
 double klass(int d){ double v=4*k/d+1; const bool mal=3.0*d*d+19<=k; if(d<=LIM||mal)v=min(v,2*k/d+2+2.0/d); if(mal&&d>=2)v=min(v,d%2?k/d+9.0*d+2-6.5/d:k/d+6.5*d+7-14.0/d); return v; } // M(d): для правил о классах
 // число 4. Минусов в N классах, x из них грязные, I = max(1,N-x): не больше f = N(k/d+3,5+1/d)+2,5(1+(d-N)b)+1,5((d-N)a+p)+N(d-I)a/I и f5 = N(k/d+1,5+a+b)+(те же средние)+N(d-I)a/(2I). g = min(f,f5) по x не убывает, поэтому x1+x2 = R; наибольшее берём полным перебором x.
 double f4(int N,int x,int p,int d){ if(N<=0)return 0; const double a=2+2.0/d,b=2+4.0/d; const int I=max(1,N-x); const double s=2.5*(1+(d-N)*b)+1.5*((d-N)*a+p),u=N*(d-I)*a/I; double v=N*(k/d+3.5+1.0/d)+s+(PORC==14?0:u); if(CH4>1)v=min(v,N*(k/d+1.5+a+b)+s+(PORC==20?0:u/2)); return v; }
 const vector<double>& tab4(int p,int R,int d){ auto&v=T4[{p,R}]; if(v.empty())v.resize(LIM+1); auto&w=v[d]; if(w.empty()){ const int m=min(d,JCAP),J=min(2*d,JCAP),r=R+1; w.assign(J+1,0); static vector<float> g,o; g.resize((m+1)*r); o.resize((m+1)*r); for(int N=0;N<=m;N++)for(int x=0;x<r;x++)g[N*r+x]=o[N*r+R-x]=(float)f4(N,x,p,d); for(int A=0;A<=m;A++)for(int B=0;B<=A&&A+B<=J;B++){ const float*s=&g[A*r],*t=&o[B*r]; float mx=0;
   #pragma GCC ivdep
   for(int x=0;x<r;x++){ float q=s[x]+t[x]; mx=mx>q?mx:q; } w[A+B]=max(w[A+B],(double)mx+0.001); } for(int j=1;j<=J;j++)w[j]=max(w[j],w[j-1]); } return w; }
 // J плохих классов вместе (минусы и плюсы)
 double ZJ(int J,int R,int p,int d){ J=max(0,J-(PORC==11?2:0)); const double N=min(J/2.0,(double)d); double z=N*klass(d)+l; if(d<=LIM){ const double x=(1+R/2.0)/2; z=min(z,N*(k/d+20+47.0/d)+(2.0*d+p+2)*max(3.0,x)+l+1); z=min(z,N*(k/d+2+2.0/d)+3.5*(2.0*d+5)+3*(2.0*d+2+p)+x*(2.0*d+2)+l+1); if(CH4&&min(J,2*d)<=JCAP)z=min(z,tab4(p,R,d)[min(J,2*d)]/2); } return z; }
 double Z(int R,int p,int q,int sg,int d){ return ZJ(2*q+sg,R,p,d); }
 // Промежуток: p >= 1, строка p не ниже y над крайней, d <= y, e = [y/d]: классов не больше R_p+[(2p+sigma')/e], ещё 2p+sigma' отдельных мест.
 double Zprom(int R,int p,int sgv,int y,int d){ const int e=y/d+(PORC==13); return ZJ(R+(2*p+sgv)/e,R,p,d)+(PORC==12?0:p+sgv/2.0); }
 // Наибольшая цена по расстояниям от lo до hi (hi < 0: без верхней границы). Дальше D1 число классов постоянно (J/2), мест в классе 4k/d+1: цена падает.
 double maxZ(int R,int p,int q,int sg,int lo,int hi){ if(lo<1)return 1e18; if(hi<0)hi=INT_MAX; const int D1=max(LIM,(2*q+sg)/2+1); double m=0; for(int d=lo;d<=min(hi,D1);d++)m=max(m,Z(R,p,q,sg,d)); if(hi>D1)m=max(m,Z(R,p,q,sg,max(lo,D1+1))); return m; } };
struct Tabl{ Cena C; double k; int L,SG,H,n0,A,B; bool sk; vector<vector<float>> z,s; float Z0[PV][HM],Z0S[PV][HM]; // z цена пары, s хвост (все расстояния >= d, верхняя строка на любой высоте); Z0, Z0S до строки f_0 (скопления)
 int SN=0; /* sigma нижней строки скопления во втором проходе (лемма 15), 0: как у всех */ int Rr(int p){ if(sk&&SN&&!p)return 2*n0+SN; p+=n0; return p?2*p+SG:L; }
 bool init(double k_,int L_,int SG_,int H_,int n0_,bool sk_,int A_,int B_){ k=k_;L=L_;SG=SG_;H=H_;n0=n0_;sk=sk_;A=A_;B=B_; if(!C.init(k,L))return false; z.assign(PR*PV,{}); s.assign(PR*PV,{}); if(sk)for(int q=0;q<PV;q++){ for(int d=0;d<=H+1;d++)Z0[q][d]=(float)C.maxZ(L,0,n0+q,SN&&!q?SN:SG,A+d,B<0?-1:B+d); float m=max((float)C.maxZ(L,0,n0+q,SG,A+H+2,-1),SG>=8?0.f:(float)C.maxZ(L,0,n0+q,8,(int)k-1,-1)); /* верхняя строка выше k-1: вместо sigma 8 */ for(int d=H+1;d>=0;d--){ m=max(m,(float)C.Z(L,0,n0+q,SG,max(1,A+d))); Z0S[q][d]=m; } } return true; }
 void zap(int p,int q){ auto&a=z[p*PV+q]; auto&b=s[p*PV+q]; a.assign(HM+32,1e9f); b.assign(HM+32,1e9f); int R=Rr(p); for(int d=max(1,q-p);d<=H+1;d++)a[d]=(float)C.Z(R,n0+p,n0+q,SG,d); const int ot=SG>=8?INT_MAX:max(1,(int)k-1-(sk?max(B,0)+H:H)); /* с этого расстояния верхняя строка может стоять выше k-1: нижняя не выше k-1-ot; там вместо sigma берём 8 */ float m=(float)C.maxZ(R,n0+p,n0+q,SG,H+2,-1); if(SG<8)m=max(m,(float)C.maxZ(R,n0+p,n0+q,8,max(ot,H+2),-1)); for(int d=H+1;d>=0;d--){ if(d>=q-p)m=max(m,a[d]); if(d>=ot)m=max(m,(float)C.Z(R,n0+p,n0+q,8,d)); b[d]=m; } }
 const float* ZT(int p,int q){ auto&a=z[p*PV+q]; if(a.empty())zap(p,q); return a.data(); }
 const float* SZ(int p,int q){ auto&a=z[p*PV+q]; if(a.empty())zap(p,q); return s[p*PV+q].data(); } };

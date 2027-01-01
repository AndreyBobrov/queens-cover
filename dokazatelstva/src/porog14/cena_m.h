// Цена пары строк в новой мере: лемма 2 из recenzent4/ITOG5.md. Z(p,q,d) оценивает половину (минусы + плюсы) пары. Граница размеров классов без всяких c: d <= 0,0107n.
#pragma once
#include <bits/stdc++.h>
using namespace std;
const int HM=1760, PR=60, PV=112;
static const int POR_C=getenv("PORCHA")&&atoi(getenv("PORCHA"))==11; // порча: плохих классов на один меньше
static const int GAMMA=getenv("GAMMA")?atoi(getenv("GAMMA")):107;
struct Cena{ double k=0; int l=0; int LIM=0;
 void init(double k_,int l_){ k=k_; l=l_; LIM=(int)(GAMMA*(4*(long)k+1)/10000); }
 double klass(int d){ double v=4*k/d+1; const bool mal=3.0*d*d+19<=k; if(d<=LIM||mal)v=min(v,2*k/d+2+2.0/d); if(mal&&d>=2)v=min(v,d%2?k/d+9.0*d+2-6.5/d:k/d+6.5*d+7-14.0/d); return v; } // M(d): мест одного класса по модулю d на крайней строке, где разность занята (без потерь)
 // p, q номера строк (с учётом строк под скоплением), R оценка потерь строки p, sg = sigma' пары
 double Z(int R,int p,int q,int sg,int d){ const double N=min((2*q+sg-2*POR_C)/2.0,(double)d); double z=N*klass(d)+l; if(d<=LIM){ const double x=(1+R/2.0)/2; z=min(z,N*(k/d+20+47.0/d)+(2.0*d+p+2)*max(3.0,x)+l+1); z=min(z,N*(k/d+2+2.0/d)+3.5*(2.0*d+5)+3*(2.0*d+2+p)+x*(2.0*d+2)+l+1); } return z; }
 // наибольшая цена по расстояниям от lo до hi (hi < 0: без верхней границы). За LIM цена с ростом d падает (там N = J/2, потому что J/2 < LIM).
 double maxZ(int R,int p,int q,int sg,int lo,int hi){ if(lo<1)return 1e18; if(hi<0)hi=INT_MAX; double m=0; for(int d=lo;d<=min(hi,LIM);d++)m=max(m,Z(R,p,q,sg,d)); if(hi>LIM)m=max(m,Z(R,p,q,sg,max(lo,LIM+1))); return m; } };
struct Tabl{ Cena C; double k; int L,SG,H,n0,A,B; bool sk; vector<vector<float>> z,s; float Z0[PV][HM],Z0S[PV][HM]; // z цена пары, s хвост (все расстояния >= d, верхняя строка на любой высоте); Z0, Z0S до строки f_0 (режим скоплений)
 int Rr(int p){ p+=n0; return p?2*p+SG:L; }
 // Верхняя строка хвоста может стоять выше k-1, тогда вместо sigma берётся 8; нижняя строка пары не выше niz.
 float vysoko(int R,int p,int q,int niz){ if(SG>=8)return 0; int d=(int)k-1-niz; if(d<=C.LIM)return 1e9f; return (float)C.Z(R,p,n0+q,8,d); }
 void init(double k_,int L_,int SG_,int H_,int n0_,bool sk_,int A_,int B_){ k=k_;L=L_;SG=SG_;H=H_;n0=n0_;sk=sk_;A=A_;B=B_; C.init(k,L); z.assign(PR*PV,{}); s.assign(PR*PV,{}); if(sk)for(int q=0;q<PV;q++){ for(int d=0;d<=H+1;d++)Z0[q][d]=(float)C.maxZ(L,0,n0+q,SG,A+d,B<0?-1:B+d); float m=max((float)C.maxZ(L,0,n0+q,SG,A+H+2,-1),vysoko(L,0,q,0)); for(int d=H+1;d>=0;d--){ m=max(m,(float)C.Z(L,0,n0+q,SG,max(1,A+d))); Z0S[q][d]=m; } } }
 void zap(int p,int q){ auto&a=z[p*PV+q]; auto&b=s[p*PV+q]; a.assign(HM+32,1e9f); b.assign(HM+32,1e9f); int R=Rr(p); for(int d=max(1,q-p);d<=H+1;d++)a[d]=(float)C.Z(R,n0+p,n0+q,SG,d); float m=max((float)C.maxZ(R,n0+p,n0+q,SG,H+2,-1),vysoko(R,n0+p,q,sk?max(B,0)+H:H)); for(int d=H+1;d>=0;d--){ if(d>=q-p)m=max(m,a[d]); b[d]=m; } }
 const float* ZT(int p,int q){ auto&a=z[p*PV+q]; if(a.empty())zap(p,q); return a.data(); }
 const float* SZ(int p,int q){ auto&a=z[p*PV+q]; if(a.empty())zap(p,q); return s[p*PV+q].data(); } };

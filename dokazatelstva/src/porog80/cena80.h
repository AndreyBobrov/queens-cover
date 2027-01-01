// Цена пары строк Z_pq: лемма 11 единого текста (числа 1, 2, 3), надбавка F из леммы 10, перелив из леммы 9.
// C0: уже доказанная оценка m_A <= C0*k (0: нет). SG: sigma. R_p = l при p = 0, иначе 2p+sigma.
#include <bits/stdc++.h>
using namespace std;
double K_=0, C0_=getenv("C0")?atof(getenv("C0")):0; int SG_=0, LIM_=0;
double perelev(int d,int p){ double a=2+2.0/d,b=2+4.0/d,c=b+2*a-2,w=0; for(int q=1;q<=d;q++){ double P=1+(d-q)*b; w=max(w,1.5*P+min(P,c*q)+2.5*(d-q)*a+(3.5+a/2-2.0/d)*q); } return w+1.5*p; }
double nadbavka(int R,int d,int p){ double a=2+2.0/d,b=2+4.0/d,kap=4+10.0/d,g=d%2?1:2; double t=C0_>0?max(1.0,floor(((1-C0_)*K_-1)*d/(K_+d))):1; // t опор с каждой стороны
 double w1=R/(2*t),w2=1.5*min((double)R,2*t)/t,w3=min(1.0,g*R/t),w4=min(2.0,g*R/t);
 return min(max({w1,w2,w3})*(2*d+p+2)+3*kap*R+R, w1*d*a+w2*(d*a+p)+w4*(d*b+1)+R); }
vector<double> PER; map<pair<int,int>,vector<double>> TRI; // третье число леммы 11 для (R, p) по d
void nachat(double k,int sg){ K_=k; SG_=sg; LIM_=(int)floor(0.0107*(4*k+1)); PER.assign(LIM_+1,0); for(int d=1;d<=LIM_;d++)PER[d]=perelev(d,0); }
double cena(int R,int p,int q,int d){ double N=2*K_/d, z=(2*q+SG_)*(N+1); if(d>LIM_)return z; auto&v=TRI[{R,p}]; if(v.empty()){ v.assign(LIM_+1,0); for(int e=1;e<=LIM_;e++)v[e]=R*K_/e+2*(PER[e]+1.5*p)+e+nadbavka(R,e,p); }
 double h=min(N/2+4,N+1); return min({z,(2*q+SG_-R)*h+R*(N+1),v[d]}); }
// наибольшая цена по расстояниям от lo до hi (hi < 0: без верхней границы); при d > LIM_ цена с ростом d убывает
double max_Z(double,int R,int p,int q,int lo,int hi){ if(lo<1)return 1e18; if(hi<0)hi=INT_MAX; double m=0; for(int d=lo;d<=min(hi,LIM_);d++)m=max(m,cena(R,p,q,d)); if(hi>LIM_)m=max(m,cena(R,p,q,max(lo,LIM_+1))); return m; }

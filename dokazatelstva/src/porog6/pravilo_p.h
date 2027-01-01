// Правило П (период), recenzent4/ITOG5.md, раздел 4. Выведен период q: мест x с b(x)=1, b(x+q)=0 не больше F, клетки от x-L до x+P.
// Строки p < j, h = t_j-t_p = q*i, N = n_j+n_p+sigma', h > N, 3q^2+19 <= k, okno = L+max(P,t_p) мест строки p, где период не проверен (рецензия: слева L+t_p, справа P-t_p), T = k-4,5-1,5n_p-okno, m = m(q)+1,5n_p, T_s = T-(s*m+R_p при s > 0).
// Края нет, если при всех целых s >= 0, s < q, s*i <= N: F+q < s+T_s/(i+min(i-1,(m+R_p)(N-s*i)/T_s)); при q = 1 вместо второго числа в min стоит N.
#pragma once
#include <cmath>
#include <algorithm>
using namespace std;
inline bool praviloP1(double k,double mq,int q,int i,int np,int nj,int R,int sg,int okno,double F,int por){ static const bool L7=getenv("L7P")&&atoi(getenv("L7P")); if(3.0*q*q+19>k&&!(L7&&q<=0.039*(4*k+1)))return false; /* нужно хотя бы второе число леммы К */ const int N=nj+np+sg-(por==1); if(q*i<=N)return false; const double T=k-4.5-1.5*np-okno, m=mq+1.5*np; for(int s=0;s<q&&s*i<=N;s++){ const double Ts=T-(s?s*m+R:0); if(Ts<=0)return false; const double w=min((double)(i-1),q==1?(double)N:(m+R)*(N-s*i)/Ts); if(!(F+q<s+Ts/(i+(por==2?0:w))-1e-6))return false; } return true; }
// Рост по k (рецензия ITOG_MERA.md, раздел 4): m(q) меньшее из двух прямых; пока меньше второе число (2k+2)/q+2, оценка может падать, поэтому проверяем и k0, и точку перелома k*, где сравнивается третье. Дальше k* она растёт.
inline double mKlass(double k,int q){ static const bool L7=getenv("L7P")&&atoi(getenv("L7P")); double v=4*k/q+1; if(3.0*q*q+19<=k||L7&&q<=0.039*(4*k+1))v=min(v,(2*k+2)/q+2); if(3.0*q*q+19<=k){ if(q>=2)v=min(v,q%2?k/q+9.0*q+2-6.5/q:k/q+6.5*q+7-14.0/q); } return v; }
inline bool praviloP(double k,int q,int i,int np,int nj,int R,int sg,int okno,double F,int por){ if(!praviloP1(k,mKlass(k,q),q,i,np,nj,R,sg,okno,F,por))return false; if(q<2)return true; const double kz=q%2?9.0*q*q-8.5:6.5*q*q+5.0*q-16; return kz<=k||praviloP1(kz,mKlass(kz,q),q,i,np,nj,R,sg,okno,F,por); }

// Постоянные заново по тексту: перелив W(q), alpha = 2+2/d, далёкие строки II', надбавка по общему бюджету. T: потери верха >= L.
#include <bits/stdc++.h>
using namespace std;
#ifndef DAL
#define DAL 0.0039
#endif
struct Tab{ double k,n;int M,M2,L=0; map<int,vector<double>> psi; map<pair<int,int>,vector<double>> II,HH; map<int,double> mr; vector<vector<double>> c;
 Tab(double k_):k(k_){n=4*k+1;M=M2=(int)floor(DAL*n); int X=1400;c.assign(5,vector<double>(X,0));for(int i=0;i<X;i++)c[1][i]=i;for(int j=2;j<5;j++)for(int i=0;i<X;i++){c[j][i]=c[j-1][i];for(int m=1;m<i;m++)c[j][i]=min(c[j][i],c[j-1][m]+(double)(i-m)/m);} }
 double al(int d){return 2+2./d;} double a2(int d){return 2+4./d;}
 double perel(int d,int p){double A=al(d),B=a2(d),C=B+2*A-2,w=0;for(int q=1;q<=d;q++){double P=1+(d-q)*B;auto f=[&](double v){return 1.5*P+v+2.5*(d-q)*(A-max(0.,v-C*q)/d)+1.5*p+(4.5+A/2)*q;};w=max({w,f(0),f(P),f(min(P,C*q))});}return w;} // по v кусочно-линейно
 vector<double>&Ps(int p){auto it=psi.find(p);if(it!=psi.end())return it->second;auto&v=psi[p];v.assign(M+1,0);for(int d=1;d<=M;d++)v[d]=perel(d,p);return v;}
 double MR(int R){auto it=mr.find(R);if(it!=mr.end())return it->second;double w=0;for(int a=0;a<=R;a++){int b=R-a;double z=1e300;for(int i=a?1:0;i<=(a?4:0);i++)for(int j=b?1:0;j<=(b?4:0);j++)z=min(z,max((c[i][a]+c[j][b])/2,1.5*(i+j)));w=max(w,z);}return mr[R]=w;}
 double f(int m,double cx,double W){if(!m)return 0;double r=1e300;for(int j=1;j<5;j++)r=min(r,c[j][m]*cx+j*W);return r;}
 vector<double>&FF(int R,int p){auto key=make_pair(R,p);auto it=HH.find(key);if(it!=HH.end())return it->second;auto&v=HH[key];v.assign(M+1,0);for(int d=1;d<=M;d++){double A=al(d),B=a2(d),ka=2*A+2*B-min(A,B)-2; double nov=MR(R)*(2*d+p+2)+3*ka*R; double cx=d*A/2,W=d*B+1+1.5*(d*A+p),st=0;for(int a=0;a<=R;a++)st=max(st,f(a,cx,W)+f(R-a,cx,W)); (void)st;v[d]=nov+3*R;}return v;}
 double IIn(int R,int p,int q,long d){double N=2*k/d,o=(2.*(4+q)-L)*(N+1);if(d>M2)return o;double h=min(N/2+al(d)+2,N+1);return min(o,(2.*(4+q)-R-L)*h+R*(N+1));}
 vector<double>&I(int R,int p){auto key=make_pair(R,p);auto it=II.find(key);if(it!=II.end())return it->second;auto&v=II[key];auto&a=Ps(p);auto&h=FF(R,p);v.assign(M+1,0);for(int d=1;d<=M;d++)v[d]=min(R*(2*k/d+1)+2*a[d]+d,R*k/d+2*a[d]+d+h[d]);return v;}
 double ap(int R,int p,int d){assert(2*d<=M);auto&a=Ps(p);auto&h=FF(R,p);return min(R*(2*k/d+1)+2*a[d]+2*a[2*d]+2*d,1.5*R*k/d+2*a[d]+2*a[2*d]+h[d]+h[2*d]+2*d+5*R);}
 double ad(int R,int p,int a,int b){int t=a+b;assert(t<=M);auto&s=Ps(p);auto&h=FF(R,p);double z=2*(s[a]+s[b]+s[t]);return min(R*(2*k/a+4*k/b+2*k/t+4)+z+2*t,R*(k/a+k/b+k/t)+z+h[a]+h[b]+h[t]+2*t+9*R);}
};

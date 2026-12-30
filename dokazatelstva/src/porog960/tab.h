// Мои таблицы: всё из текста porog960.md, разделы 1-3
#include <bits/stdc++.h>
using namespace std; typedef double D_; int MLIM=1<<30;
struct Par{double aA,aB,a2;int eA,eB;};
struct Tab{ double k,n;int M; vector<vector<Par>> P; vector<double> Cx,Zx; map<int,vector<double>> psi,psc; map<pair<int,int>,vector<double>> II,HH; vector<vector<double>> c; double lam0=6,lam1=13,dl=.25,b0=.12,b1=.48,db=.01;
 Tab(double k_):k(k_){n=4*k+1;M=min(MLIM,(int)floor(.002*n));P.resize(M+1);Cx.assign(M+1,0);Zx.assign(M+1,0);
  for(int d=1;d<=M;d++){double N=2*k/d;int e1=(int)floor((double)((long)d*d+d)/(k-1+d));for(int a=0;a<=e1;a++)for(int b=0;b<=e1;b++){double aA=2+(b*N/d+2./d)/(1-(double)b/d),aB=2+(a*N/d+2./d)/(1-(double)a/d),a2=2+4./d+(a+b)*(N+max(aA,aB))/d; if((a+b)*(2*k-2+2.*d)-2.*min(a,b)*(max(a,b)*(N+1)+d*a2+1)<=2.*d*d+2*d){P[d].push_back({aA,aB,a2,a,b});Cx[d]=max(Cx[d],d*max(aA,aB));Zx[d]=max(Zx[d],d*a2+1);}}}
  int X=1400;c.assign(5,vector<double>(X));for(int i=0;i<X;i++)c[1][i]=i;for(int j=2;j<5;j++)for(int i=0;i<X;i++){c[j][i]=c[j-1][i];for(int m=1;m<i;m++)c[j][i]=min(c[j][i],c[j-1][m]+(double)(i-m)/m);} }
 double one(int d,int p,bool C){double N=2*k/d,w=0;for(auto&q:P[d]){double X=d*q.aA,Y=d*q.aB+p,Z=d*q.a2+1,best=1e300;for(double l=lam0;l<=lam1+1e-9;l+=dl)for(double be=b0;be<=b1+1e-9;be+=db){double ka=l/(l-1);double V1=l*Y*(.5+(q.aA+1.5)/(N-1))+(C?1.5*Z:0),V2=4.5*be*d+(1.5+ka)*Z+ka*(X+1.5*Y);auto V3=[&](double Q){return(2.5+q.aA/2)*Q+2*ka*((double)d*d+d)/Q+(C?1.5:.5)*Z+ka*Y/2+ka*p;};best=min(best,max({V1,V2,V3(be*d),V3(d)}));}w=max(w,best);}return w;}
 vector<double>&Ps(int p,bool C){auto&m=C?psc:psi;auto it=m.find(p);if(it!=m.end())return it->second;auto&v=m[p];v.assign(M+1,0);for(int d=1;d<=M;d++)v[d]=one(d,p,C);return v;}
 double f(int n_,double cx,double W){if(!n_)return 0;double r=1e300;for(int j=1;j<5;j++)r=min(r,c[j][n_]*cx+j*W);return r;}
 // F(R)+3,5R
 vector<double>&FF(int R,int p){auto key=make_pair(R,p);auto it=HH.find(key);if(it!=HH.end())return it->second;auto&v=HH[key];v.assign(M+1,0);for(int d=1;d<=M;d++){double W=Zx[d]+1.5*(Cx[d]+p),b=0;for(int a=0;a<=R;a++)b=max(b,f(a,Cx[d],W)+f(R-a,Cx[d],W));v[d]=b+3.5*R;}return v;}
 vector<double>&I(int R,int p){auto key=make_pair(R,p);auto it=II.find(key);if(it!=II.end())return it->second;auto&v=II[key];auto&a=Ps(p,false);auto&b=Ps(p,true);auto&h=FF(R,p);v.assign(M+1,0);for(int d=1;d<=M;d++)v[d]=min(R*(2*k/d+1)+2*a[d]+d,R*k/d+2*b[d]+d+h[d]);return v;}
 double Z(int R,int p,int q,long d){assert(d>=1&&q>p);double z=2.*(4+q)*(2*k/d+1);if(d<=M)z=min(z,I(R,p)[d]);return z;}
 double ap(int R,int p,int d){assert(2*d<=M);auto&a=Ps(p,false);auto&b=Ps(p,true);auto&h=FF(R,p);double s=R*(2*k/d+1)+2*a[d]+2*a[2*d]+2*d,t=1.5*R*k/d+2*b[d]+2*b[2*d]+h[d]+h[2*d]+2*d+5*R;return min(s,t);}
 double ad(int R,int p,int a,int b){int t=a+b;assert(t<=M);auto&s=Ps(p,false);auto&c=Ps(p,true);auto&h=FF(R,p);double o=R*(2*k/a+4*k/b+2*k/t+4)+2*(s[a]+s[b]+s[t])+2*t,w=R*(k/a+k/b+k/t)+2*(c[a]+c[b]+c[t])+h[a]+h[b]+h[t]+2*t+9*R;return min(o,w);}
};

// Лемма 4 (общий бюджет) на произвольных отклонениях по модулю m. запуск: ./abstr зерно секунд
#include <bits/stdc++.h>
using namespace std; mt19937 rn; double U(){return rn()/4294967296.0;}
int m; typedef vector<double> V;
void nul(V&a){double s=0;for(double x:a)s+=x;for(double&x:a)x-=s/m;}
void nul2(V&a){if(m%2){nul(a);return;}for(int q=0;q<2;q++){double s=0;for(int i=q;i<m;i+=2)s+=a[i];for(int i=q;i<m;i+=2)a[i]-=2*s/m;}}
void no(array<V,4>&f){nul(f[0]);nul(f[1]);nul2(f[2]);nul2(f[3]);}
double val(const array<V,4>&f,const double*kp,double*res){double c=0;for(int i=0;i<m;i++)for(int j=0;j<m;j++)c=max(c,f[0][i]+f[1][j]-f[2][(i+j)%m]-f[3][(j-i+m)%m]);if(c<1e-3)return 0;double t=2/c;for(int q=0;q<6;q++)res[q]=0;for(int z=0;z<4;z++)for(double x:f[z]){double w=(z<2?-x:x)*t;for(int q=0;q<6;q++)res[q]+=max(0.0,w-kp[q]);}for(int q=0;q<6;q++)res[q]/=2*m;return 1;}
int main(int c,char**v){rn.seed(atoi(v[1]));double sek=atof(v[2]);double kp[6]={0,1,2,3,3.5,4};double best[6]={0};int bm[6]={0};long n=0;auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el()<sek){m=3+rn()%(rn()%2?14:60);array<V,4>f;int kind=rn()%4;double sh=pow(U(),2);for(auto&a:f){a.assign(m,0);double w=U()<.3?0:U();int g=1;if(kind==1){do g=1+rn()%m;while(m%g);}int e=1+(int)(sh*U()*m);if(kind==2){int L=rn()%m;for(int i=0;i<e;i++)a[(L+i)%m]=1;}else if(kind==1&&g>1){int r=rn()%g;for(int i=r;i<m;i+=g)a[i]=1;}else for(int i=0;i<e;i++)a[rn()%m]+=1+U()*(rn()%5);for(double&x:a)x*=w;}for(int z=0;z<2;z++)for(double&x:f[z])x=-x;no(f);
  int tq=rn()%6;double r[6];if(!val(f,kp,r))continue;double cur=r[tq];auto upd=[&]{n++;for(int q=0;q<6;q++)if(r[q]>best[q]){best[q]=r[q];bm[q]=m;}};upd();
  for(int st=0;st<400;st++){auto g=f;int w=1+rn()%3;for(int i=0;i<w;i++)g[rn()%4][rn()%m]+=(U()-.5)*(rn()%2?1:.1)*3;no(g);if(!val(g,kp,r))continue;upd();if(r[tq]>=cur){cur=r[tq];f=g;}}}
 printf("наборов %ld\n",n);for(int q=0;q<6;q++)printf("kap=%.1f  наибольшее/(2m) = %.4f при m=%d\n",kp[q],best[q],bm[q]);}

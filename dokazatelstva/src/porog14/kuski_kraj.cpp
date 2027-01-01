// Своя проверка главного шага лемм КР/КП/КП*: строки f, f+d, f+2d (и, может быть, ещё f+jd) свободны, V, U любые, столбцы окна [0,w] свободны где накрыты (или реже).
// 1) лемма о кусках: короткие внутренние куски строки f (длина <= Nm) вместе с платой длинных: сумма <= rho*l+d;
// 2) те же куски на строке B = f+s: короткие (< 4i) внутренние вне первых s мест не больше rho*l+d+min(s,q)(4i-1) при s > 0 и rho*l+d+|s| при s < 0;
// 3) лемма С(б): строки B и B+qi, число плохих классов; 4) С(а) с набором номеров, чётных и нечётных.
#include <bits/stdc++.h>
using namespace std; mt19937 g(11); int R_(int a){return g()%a;}
int main(){ auto t0=chrono::steady_clock::now(); auto sek=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; const int O=150; static char V[500],U[500],E[500]; long n[6]={},b[6]={},eq[6]={}; double mx2=-1e9,zay=-1e9;
 while(sek()<55){ int d=1+R_(3),q=2*d,i=1+R_(2),w=q*(4*i+2)+R_(q*8*i+20),s=R_(3)?R_(2*q*i+3)-q:0; vector<int> J{2}; for(int j=3;j<=4*i+1;j++)if(R_(3)==0)J.push_back(j); if(s<0&&R_(2))s=-s;
  // клетка строки f+h, столбец x: разность стоит на строке f в месте x-h, сумма в x+h
  vector<int> st{0,d}; for(int j:J)st.push_back(j*d); bool par=R_(2); if(par){st.push_back(s);st.push_back(s+q*i);}
  for(int z=0;z<500;z++){V[z]=U[z]=0;} int vid=R_(5),m=R_(w+1),kl=R_(q); for(int z=0;z<500;z++){int x=z-O; V[z]=vid==0?x>m:vid==1?x<m:vid==2?R_(2):vid==3?((x+10*q)/q%(4*i+1)!=0):(x+10*q)%q==kl;U[z]=vid==0?x<=m:vid==1?x>=m:vid==2?R_(2):1-V[z];}
  auto ocen=[&](double&cel){ auto D=[&](int x){return V[x+O];}; auto S=[&](int x){return U[x+O];}; for(int x=0;x<=w;x++){bool o=true;for(int h:st)o=o&&(D(x-h)||S(x+h));E[x]=o;}
   auto pot=[&](int h){int c=0;for(int x=0;x<=w;x++)c+=D(x-h)+S(x+h)-E[x];return c;}; int l=pot(0)+pot(d); cel=-1e9;
   auto c=[&](int N){int z=0;for(int j:J)z+=j<=N+1;return z;}; double ro=1;for(int N=1;N<=4*i;N++)ro=max(ro,N/(double)c(N));
   // куски строки f
   double sh=0; for(int k=0;k<q;k++)for(int x=k;x<=w;){ if(!D(x)){x+=q;continue;} int y=x,N=0;while(y<=w&&D(y)){N++;y+=q;} if(x-q>=0)sh+=min(N,4*i-1); x=y; } n[0]++;b[0]+=sh>ro*l+d+1e-9;eq[0]+=sh>=ro*l+d-1e-9&&l>0;
   double ss=0; for(int k=0;k<q;k++)for(int x=k;x<=w;){ if(!D(x-s)){x+=q;continue;} int y=x,N=0,nn=0;while(y<=w&&D(y-s)){N++;nn+=y>=max(s,0);y+=q;} if(x-q>=0&&N<4*i)ss+=nn; x=y; }
   double gr=ro*l+d+(s>0?min(s,q)*(4*i-1):-s),grT=ro*l+d+abs(s)+4*i*q; n[1]++;b[1]+=ss>gr+1e-9;eq[1]+=ss>=gr-1e-9&&ss>0;b[2]+=ss>grT+1e-9;n[2]++; mx2=max(mx2,ss-gr); cel=max(cel,(ss-gr)/3); cel=max(cel,(sh-ro*l-d)/3);
   if(par){ int RB=pot(s),pl=0; for(int t=0;t<2;t++)for(int k=0;k<q;k++){ auto T=[&](int x){return t?S(w-x+s):D(x-s);}; int pu=0;bool ok=false; for(int x=k;x<=w;){ if(!T(x)){if(++pu>=i)ok=true;x+=q;continue;} int N=0;while(x<=w&&T(x)){N++;x+=q;} pu=0; if(ok&&N>=4*i){pl++;break;} } } n[3]++;b[3]+=RB<pl*i;eq[3]+=pl&&RB==pl*i; if(pl)cel=max(cel,(double)pl*i-RB); }
   { int jm=J.back(),e=0,r=J.size(),pl=0;for(int j:J)e+=j%2==0; for(int t=0;t<2;t++)for(int k=0;k<q;k++){auto T=[&](int x){return t?S(w-x):D(x);}; for(int x=k;x<=w;){if(!T(x)){x+=q;continue;}int x0=x,N=0;while(x<=w&&T(x)){N++;x+=q;} if(x0-q>=0&&N>=2*jm){pl++;break;}}} n[4]++;b[4]+=pot(0)<e*pl||l<r*pl;eq[4]+=pl&&(pot(0)==e*pl||l==r*pl); if(pl)cel=max(cel,(double)max(e*pl-pot(0),r*pl-l)); } };
  double pr;ocen(pr); double te=1; for(int it=0;it<700;it++){ int k=1+R_(2),me[3],ti[3]; for(int z=0;z<k;z++){me[z]=O-40+R_(w+80);ti[z]=R_(2);(ti[z]?V:U)[me[z]]^=1;} double c;ocen(c); te*=.995; if(c>=pr||exp((c-pr)/max(.05,te))*4294967295.0>g())pr=c;else for(int z=0;z<k;z++)(ti[z]?V:U)[me[z]]^=1; } }
 const char*im[]={"короткие куски и плата длинных на строке f","короткие на строке B, моя граница","то же, граница из текста (с 4iq)","С(б)","С(а), чётные и нечётные номера"}; for(int z=0;z<5;z++)printf("%s: состояний %ld, нарушений %ld, равенств %ld\n",im[z],n[z],b[z],eq[z]); printf("наибольшее превышение моей границы %.2f\n",mx2); }

// К ugol-poteri.md, раздел 4: каждый шаг теоремы 1 на случайных накрытиях или на списках наборов линий (первая программа, автор теоремы).
// Запуск: ./ugol1 зерно секунды [файлы списков]. Строки «порча» обязаны давать нарушения, остальные нет. Строки 2б и 9 относятся к варианту теоремы, который в тексте не нужен.
// Угол: S,T отступы свободных столбцов и строк (0 в обоих), P занятые суммы >=0, W занятые разности. Каждая клетка S x T накрыта.
#include <bits/stdc++.h>
using namespace std; typedef long long ll; mt19937_64 G;
struct St{ll n=0,v=0,e=0;}; map<string,St> Z; void z(const string&s,ll l,ll r){auto&a=Z[s];a.n++;a.v+=l>r;a.e+=l==r;}
int rnd(int a,int b){return a+G()%(b-a+1);} double ur(){return (G()>>11)*0x1.0p-53;}
ll usl=0,d2=0,sP=0,sD=0; bool spis=0;
void ugol(int M,vector<char>&S,vector<char>&T,vector<char>&P,vector<char>&W,int OFF){
  vector<int> pP(2*M+3); for(int i=0;i<=2*M+1;i++)pP[i+1]=pP[i]+P[i]; auto cP=[&](int a,int b){a=max(a,0);b=min(b,2*M+2);return b>a?pP[b]-pP[a]:0;};
  for(int l=1;l<=M;l++){ if(!S[l]&&!T[l])continue; if(!spis&&rnd(0,3)) continue;
   for(int per=0;per<2;per++){ auto&A=per?T:S; auto&B=per?S:T; auto w=[&](int i){return per?W[OFF-i]:W[OFF+i];}; if(!A[l])continue;
    vector<int>a,b; for(int i=0;i<l;i++){if(A[i])a.push_back(i);if(B[i])b.push_back(i);} int N=a.size(); if((int)b.size()<N)continue;
    ll lam=!w(0); for(int x=0;x<=l;x++)lam+=P[x]+w(-x)-A[x]; for(int y=0;y<l;y++)lam+=P[y]+w(y)-B[y];
    int p1=cP(0,l),p2=cP(l,2*l); vector<char>R(l); int nW=0; for(int i=-l;i<l;i++)if(w(i)){nW++;R[(i+l)%l]=1;} int Wb=accumulate(R.begin(),R.end(),0);
    z("1. |W| <= N+|B|-2p1+lam",nW,N+(ll)b.size()-2*p1+lam); z("   порча: lam-1",nW,N+(ll)b.size()-2*p1+lam-1);
    z("2. остатков <= N+lam+p2-p1",Wb,N+lam+p2-p1); z("   порча: без p2",Wb,N+lam-p1);
    int pm=0; for(int y:b)pm=max(pm,cP(y,y+l)); for(int x:a)pm=max(pm,cP(x,x+l)); ll nu=max(1LL,lam+max(0,p2-p1)+2*pm);
    { int be=0; for(int y:b)be+=!P[y]&&P[y+l]; int q1=0; for(int y:b)q1=max(q1,cP(y,y+l)); z("2б. остатков <= N-p1+lam+beta",Wb,N-p1+lam+be); z("   порча: 2б без beta",Wb,N-p1+lam);
      ll nb=max(1LL,lam+be-p1+2*q1); if(N>=3*nb&&N>4*pm&&N>pm+lam+1){ vector<char>H(l); int Lq=0; for(int i:b)for(int j:b)H[(i-j+l)%l]=1; for(int i=0;i<l;i++)Lq+=H[i]; bool g=l%Lq==0; int Dq=g?l/Lq:1; for(int i=0;i<l;i++)g&=(i%Dq==0)==(bool)H[i]; for(int i:a)g&=i%Dq==0; for(int i:b)g&=i%Dq==0; z(N<3*nu?"9. вариант с beta, где основной молчит":"9. вариант с beta",!g,0); } }
    if(!(N>=3*nu)||N<2)continue; usl++; sP+=pm>0;
    vector<char>H(l); int Lp=0; for(int i:b)for(int j:b)H[(i-j+l)%l]=1; for(int i=0;i<l;i++)Lp+=H[i];
    z("3. |B-B|*2 < 3N",2*Lp+1,3*N); if(l%Lp){z("4. подгруппа",1,0);continue;} int D=l/Lp; d2+=D>1; bool ok=1; for(int i=0;i<l;i++)if((i%D==0)!=(bool)H[i])ok=0; z("4. подгруппа",!ok,0);
    bool in=1; for(int i:a)in&=i%D==0; for(int i:b)in&=i%D==0; z("5. S и T кратны d",!in,0);
    int hs=Lp-N,ht=Lp-b.size(); z("6. дыр S <= lam+p2-p1",hs,lam+p2-p1); z("   порча: -1",hs,lam+p2-p1-1);
    int p=p1+p2,J=Lp-hs-ht-p-1; if(J<1)continue; bool al=1; for(int j=-J;j<=J;j++)al&=(bool)w(j*D); z("7. все jd заняты разностью",!al,0);
    int h=0; for(int j=0;j<=J;j++)h+=!A[j*D]+!B[j*D]; int pi=cP(0,J*D+1); sD+=h+pi>0; z("8. дыры+2*суммы <= lam",h+2*pi,lam); z("   порча: 3*суммы",h+3*pi,lam); z("   порча: -1",h+2*pi,lam-1);
   } }
}
int main(int c,char**v){ G.seed(atoi(v[1])); double T0=atof(v[2]); auto t0=chrono::steady_clock::now(); ll nn=0;

 if(c>3){ spis=1; nn=0; for(int q=3;q<c;q++){ ifstream in(v[q]); string g,A,B,V,U,m; while(in>>g>>A>>B>>V>>U>>m){ if((A+B+V+U).find('?')!=string::npos)continue; int n=A.size(); nn++;
   set<int>E,F,u,w; for(int i=0;i<n;i++){if(A[i]=='.')E.insert(i);if(B[i]=='.')F.insert(i);} for(int i=0;i<(int)U.size();i++)if(U[i]=='#')u.insert(i); for(int i=0;i<(int)V.size();i++)if(V[i]=='#')w.insert(n-1-i);
   for(int fx:{1,-1})for(int fy:{1,-1}){ set<int>E1,F1,u1,w1; for(int x:E)E1.insert(fx*x); for(int y:F)F1.insert(fy*y); if(fx*fy==1){for(int s:u)u1.insert(fx*s);for(int s:w)w1.insert(fx*s);} else {for(int s:w)u1.insert(-fx*s);for(int s:u)w1.insert(-fx*s);}
     int a=*E1.begin(),b=*F1.begin(),M=max(*E1.rbegin()-a,*F1.rbegin()-b),OFF=2*M+4; vector<char>S(M+1),T(M+1),P(2*M+2),W(2*OFF+1); for(int x:E1)S[x-a]=1; for(int y:F1)T[y-b]=1; for(int s:u1)if(s-a-b>=0&&s-a-b<=2*M+1)P[s-a-b]=1; for(int s:w1)if(abs(s-b+a)<=OFF)W[s-b+a+OFF]=1;
     M=min(*E1.rbegin()-a,*F1.rbegin()-b); ugol(M,S,T,P,W,OFF); } } } }
 else while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){ nn++;
  int d=rnd(1,4), M=rnd(20,110)*d; vector<char> S(M+1),T(M+1); double ps=ur()<.5?0:ur()*.05, pt=ur()<.5?0:ur()*.05, q=ur()<.6?0:ur()*.02; int e=rnd(0,d-1), m0=rnd(0,2)?M+1:rnd(0,M);
  for(int i=0;i<=M;i++){ S[i]=(i%d==0&&ur()>ps)||ur()<q; T[i]=(i%d==0&&ur()>pt)||ur()<q; if(i>=m0&&i%d==e)S[i]=T[i]=1; } S[0]=T[0]=1;
  int OFF=M+2; vector<char> P(2*M+2),W(2*OFF+1);
  int np=rnd(0,2)?rnd(0,3):0; for(int i=0;i<np;i++)P[rnd(0,2*M)]=1; int nw=rnd(0,2)?0:rnd(1,3); for(int i=0;i<nw;i++)W[rnd(0,2*OFF)]=1;
  if(m0<=M&&e) for(int s=m0;s<=2*M;s++) if(s%d==e)P[s]=1;
  for(int x=0;x<=M;x++)if(S[x])for(int y=0;y<=M;y++)if(T[y]&&!P[x+y]&&!W[y-x+OFF]){ if(ur()<.0005)P[x+y]=1; else W[y-x+OFF]=1; }
  ugol(M,S,T,P,W,OFF); }
 printf("накрытий %lld, условие выполнено %lld (с суммами %lld, d>1 %lld, с дырами или суммами внутри %lld)\n",nn,usl,sP,d2,sD);
 for(auto&[k,s]:Z)printf("%-40s случаев %10lld нарушений %8lld равенств %8lld\n",k.c_str(),s.n,s.v,s.e);
}

// Леммы 8 и 9 (ITOG7) на настоящих накрытиях из ~/poisk14/dannye/simm_*.txt (все 8 поворотов) и на испорченных (лишние линии вычеркнуты).
// Лемма 9: строка p, модуль m, класс строк j, его нижняя свободная строка z. Разностей строки p класса l на [a1,a2] не больше M(l,j)+(потери строки z на занятых столбцах + диагонали через a1 на строках (z,p]).
// Лемма 8: опора столбец a1, строки не ниже p: разностей класса l не больше M-1, кроме класса диагонали через (a1,f_p), там M. Для сумм отражение (его дают повороты).
// ./opory_doski секунд вычерк файлы...; PORCHA=1: M меньше на 1; PORCHA=2: поправка C забыта
#include <bits/stdc++.h>
using namespace std; typedef vector<char> VC; struct N4{int n;VC E,F,U,V;}; mt19937 g(3); int PORCHA=0; map<string,array<long long,3>> st;
void chk(const char*s,double l,double r){auto&z=st[s];z[0]++;if(l>r+1e-9){if(!z[2])printf("НАРУШЕНИЕ %s %g > %g\n",s,l,r);z[2]++;}else if(l>r-0.6)z[1]++;}
int cnt(const VC&a){int s=0;for(char c:a)s+=c;return s;}
N4 pov(const N4&q,int w){ N4 r=q;int n=q.n; if(w&1){reverse(r.F.begin(),r.F.end());for(int s=0;s<2*n-1;s++){r.U[s]=q.V[2*n-2-s];r.V[s]=q.U[2*n-2-s];}} N4 z=r; if(w&2){reverse(z.E.begin(),z.E.end());for(int s=0;s<2*n-1;s++){z.U[s]=r.V[s];z.V[s]=r.U[s];}} r=z; if(w&4){swap(z.E,z.F);reverse(z.V.begin(),z.V.end());} return z;}
bool nakr(const N4&q){for(int x=0;x<q.n;x++)if(q.E[x])for(int y=0;y<q.n;y++)if(q.F[y]&&!q.U[x+y]&&!q.V[y-x+q.n-1])return false;return true;}
void test(const N4&q){ int n=q.n; if(cnt(q.E)<4||cnt(q.F)<6)return; int a=0,b=n-1,c=0,t=n-1; while(!q.E[a])a++;while(!q.E[b])b--;while(!q.F[c])c++;while(!q.F[t])t--; vector<int> R; for(int y=c;y<=t;y++)if(q.F[y])R.push_back(y);
  auto D=[&](int X,int y){int v=y-X+n-1;return v>=0&&v<2*n-1?(int)q.V[v]:0;}; auto S=[&](int X,int y){int v=y+X;return v>=0&&v<2*n-1?(int)q.U[v]:0;};
  for(int m=2;m<=16;m++){ vector<int> A(m,0),mn(m,INT_MAX),Ss(m,0),Dl(m,0); for(int x=a;x<=b;x++)if(q.E[x]){A[x%m]++;mn[x%m]=min(mn[x%m],x);} for(int s=0;s<2*n-1;s++){Ss[s%m]+=q.U[s];Dl[((s-(n-1))%m+m)%m]+=q.V[s];}
    for(int pi=0;pi<(int)R.size()&&pi<9;pi++){ const int p=R[pi]; vector<int> cn(m,0); for(int X=a;X<=b;X++)if(D(X,p))cn[((p-X)%m+m)%m]++;
      set<int> bylo; for(int zi=0;zi<(int)R.size()&&zi<12;zi++){ const int z=R[zi],j=z%m; if(!bylo.insert(j).second)continue; int B=0; for(int y:R)B+=y%m==j; int vsego=0; 
        for(int l=0;l<m;l++){ const int i=((j-l)%m+m)%m; if(!A[i])continue; const int gg=Ss[(i+j)%m]+Dl[l]+2-A[i]-B; if(gg<0){chk("g >= 0",-gg,0);continue;} const double M=max((Dl[l]+gg+1)/2.0,(Dl[l]+A[i]-B)/2.0+gg)-(PORCHA==1); int C=0; for(int X=a;X<mn[i];X++)if((X-i)%m==0&&D(X,z)&&!q.E[X])C++; for(int y=z+1;y<=p;y++)if(D(a,y)&&((y-a-l)%m+m)%m==0)C++; vsego+=C; if(PORCHA==2)C=0; chk("лемма 9: класс",cn[l],M+C); }
        int lam=0; for(int X=a;X<=b;X++)lam+=D(X,z)+S(X,z)-q.E[X]; int bok=0; for(int y=c+1;y<=p;y++)if(y>z)bok+=D(a,y); chk("лемма 9: поправка",vsego,lam+bok); }
      { const int i=a%m; for(int l=0;l<m;l++){ const int j=(i+l)%m; int B=0,mb=INT_MAX; for(int y:R)if(y>=p&&y%m==j){B++;mb=min(mb,y);} if(!B)continue; const int gg=Ss[(i+j)%m]+Dl[l]+2-A[i]-B; const double M=max((Dl[l]+gg+1)/2.0,(Dl[l]+A[i]-B)/2.0+gg)-(PORCHA==1); chk("лемма 8: опора a1",cn[l],mb==p?M:M-1); } } } } }
int main(int c,char**v){ double sek=atof(v[1]);int vy=atoi(v[2]); if(getenv("PORCHA"))PORCHA=atoi(getenv("PORCHA")); vector<N4> sp; for(int i=3;i<c;i++){ifstream f(v[i]);string l,a[6];while(getline(f,l)){stringstream s(l);for(auto&z:a)z="";for(auto&z:a)s>>z;int n=a[1].size();N4 q;q.n=n;q.E.resize(n);q.F.resize(n);q.U.resize(2*n-1);q.V.resize(2*n-1);for(int j=0;j<n;j++){q.E[j]=a[1][j]=='.';q.F[j]=a[2][j]=='.';}for(int j=0;j<2*n-1;j++){q.V[j]=a[3][j]=='#';q.U[j]=a[4][j]=='#';}if(nakr(q))sp.push_back(q);}}
  auto t0=clock(); long it=0; while((clock()-t0)/double(CLOCKS_PER_SEC)<sek){ N4 z=pov(sp[g()%sp.size()],g()%8); if(it<50&&!nakr(z))puts("плохой поворот"); for(int j=0;j<vy;j++)(g()%2?z.E:z.F)[g()%z.n]=0; test(z); it++; }
  printf("досок в списке %zu, проверено %ld\n",sp.size(),it); for(auto&r:st)printf("  %s: случаев %lld, равенств %lld, нарушений %lld\n",r.first.c_str(),r.second[0],r.second[1],r.second[2]); }

// Настоящие (ортодоксальные) расстановки из queens-cover/rezultaty: проверяем всё, на чём стоит ITOG5.md, на всех четырёх краях.
// Числа для размеров классов берём настоящие. Цена тройки и пары обязана быть НЕ меньше порога: иначе способ "закрыл" бы настоящую расстановку.
#include <bits/stdc++.h>
using namespace std; typedef vector<char> V; map<string,array<long,3>> ch;
void chk(const string&s,double lev,double prav){auto&c=ch[s];c[0]++;if(lev>prav+1e-9)c[2]++;if(fabs(lev-prav)<1e-9)c[1]++;}
int M_=26; bool IST=false; double hud=1e18; long zakrN=0,trn=0;
int main(int c,char**v){ for(int f=1;f<c;f++){ ifstream in(v[f]); string s((istreambuf_iterator<char>(in)),{}); size_t i=s.find("\"queens\""); if(i==string::npos)continue; vector<int> a; for(size_t j=i;j<s.size();){ if(isdigit(s[j])){int z=0;while(isdigit(s[j]))z=z*10+s[j++]-'0';a.push_back(z);}else {if(s[j]=='}')break;j++;} } int n=0; {size_t j=s.find("\"n\"");j=s.find(':',j)+1;n=atoi(s.c_str()+j);} if(n%4!=1||(int)a.size()!=2*(n/2+1)){continue;} const int k=n/4; ch["dosok"][0]++;
  for(int kraj=0;kraj<4;kraj++){ vector<pair<int,int>> q; for(size_t j=0;j<a.size();j+=2){int x=a[j],y=a[j+1];if(kraj&1)swap(x,y);if(kraj&2)y=n-1-y;q.push_back({x,y});}
    V E(n,1),F(n,1),U(2*n,0),D(2*n,0); for(auto&p:q){E[p.first]=0;F[p.second]=0;U[p.first+p.second]=1;D[p.second-p.first+n]=1;}
    int a1=0,a2=n-1,f0=0,ft=n-1; while(!E[a1])a1++;while(!E[a2])a2--;while(!F[f0])f0++;while(!F[ft])ft--; auto S_=[&](int z){return z>=0&&z<2*n?(int)U[z]:0;}; auto D_=[&](int z){return z+n>=0&&z+n<2*n?(int)D[z+n]:0;};
    auto r=[&](int X,int y){return S_(X+y)+D_(y-X)-(E[X]&&y>=0&&y<n&&F[y]);}; auto b=[&](int x){return D_(f0-x);}; auto A=[&](int x){return S_(f0+x);};
    int l=0,nA=0,sum=0; for(int X=a1;X<=a2;X++){l+=r(X,f0);nA+=E[X];sum+=b(X)+A(X);} chk("1: raznosti+summy = |A|+L0",abs(sum-(nA+l)),0); chk("1: |A| >= 2k",2*k,nA);
    vector<int> bok(ft-f0+1,0); for(int y=f0;y<=ft;y++)bok[y-f0]=r(a1,y)+r(a2,y); int sg=l,s8=0; for(int j=1;j<=ft-f0;j++){if(j<=k-1)sg+=bok[j];} if(sg<=4)ch["kraev s sigma<=4"][0]++;
    vector<int> T; for(int y=f0;y<=ft&&(int)T.size()<M_;y++)if(F[y])T.push_back(y-f0); const int m=T.size(); vector<int> R(m,0); for(int p=0;p<m;p++){for(int X=a1;X<=a2;X++)R[p]+=r(X,f0+T[p]); chk("3: R_p <= 2p+sigma",R[p],p?2*p+sg:l);}
    vector<vector<double>> Z(m,vector<double>(m,0)),Zn=Z; vector<vector<int>> Cn(m,vector<int>(m,0));
    for(int j=1;j<m;j++)for(int p=0;p<j;p++){ const int d=T[j]-T[p]; vector<char> mi(d,0),pl(d,0),ne(d,0); vector<int> raz(d,0); for(int X=a1;X<=a2;X++)raz[X%d]+=E[X]; int M=*max_element(raz.begin(),raz.end()),nep=0; for(int z:raz)nep+=z>0; int zm=0;
        for(int X=a1;X<=a2;X++){ int y=f0+T[j],yp=f0+T[p]; if(S_(X+y)-D_(yp-X)<0){mi[X%d]=1;if(X-T[p]>=a1)zm++;} int X2=X-d; if(S_(X2+y)-D_(yp-X2)>0){pl[X%d]=1;if(X+T[p]<=a2)zm++;} }
        int N=0; for(int z=0;z<d;z++)N+=mi[z]+pl[z]; const int J=2*j+sg; chk("2: plohih klassov <= 2q+sigma",N,J); const double Nz=min(J/2.0,(double)nep); Z[p][j]=Nz*M+l; chk("2: minusy+plusy <= 2(N*M+l)",zm,2*Z[p][j]);
        const double kk=k; double Mn=4*kk/d+1; Mn=min(Mn,2*kk/d+2+2.0/d); if(3L*d*d+19<=k)Mn=min(Mn,d&1?kk/d+9*d+2-6.5/d:kk/d+6.5*d+7-14.0/d); Zn[p][j]=min(J/2.0,(double)d)*Mn+l; chk("4: razmer klassa kak u narushitelya",M,2*kk/d+2+2.0/d); }
    for(int x=2;x<m;x++)for(int j=1;j<x;j++)for(int p=0;p<j;p++){ const double cen=(p?2*p+sg:l)+Z[j][x]+Z[p][x]+Z[p][j], por=k-(2*x+2*max(sg,8)); chk("5: cena trojki >= k-kraya",por,cen); if(por>0.5*k)hud=min(hud,cen/por); }
  } }
  for(auto&x:ch)printf("%-42s sluchaev %ld ravenstv %ld narushenij %ld\n",x.first.c_str(),x.second[0],x.second[1],x.second[2]); printf("naimenshee otnoshenie cena/porog (gde porog > k/2) %.3f\n",hud); }

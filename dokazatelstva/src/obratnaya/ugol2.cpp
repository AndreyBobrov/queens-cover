// Угол без потерь, полный перебор. p[0..2h]: суммы от угла, w[-h..h]: разности (строка минус столбец). S(i)=p(i)+w(-i), T(j)=p(j)+w(j), 0<=i,j<=h.
// Для каждой свободной строки j из T и всех i: p(i+j)+w(j-i)=S(i); для каждого свободного столбца i из S и всех j: p(i+j)+w(j-i)=T(j).
// Печатает все пары (S,T). ./ugol h
#include <bits/stdc++.h>
using namespace std; int h; vector<int> p,w,S,T; map<string,set<string>> R; long kol=0;
bool ok(int m){ // проверить все клетки, где уже всё известно: i,j<=m, i+j<=m
  for(int i=0;i<=m;i++)for(int j=0;i+j<=m;j++){int z=p[i+j]+w[h+j-i];if(T[j]&&z!=S[i])return false;if(S[i]&&z!=T[j])return false;}return true;}
bool ok2(int m,int s){ // клетки с i+j=s>h, i,j<=h
  for(int i=max(0,s-h);i<=min(h,s);i++){int j=s-i;int z=p[s]+w[h+j-i];if(T[j]&&z!=S[i])return false;if(S[i]&&z!=T[j])return false;}return true;}
// нет "плюса" у левого и нижнего края: i и i+d не могут оба быть суммами, если d свободный отступ (иначе класс по модулю d целиком накрыт суммами)
int BEZPL=1;
bool plus_(){for(int i=0;i<=h;i++)if(p[i])for(int d=1;d<=h&&i+d<=2*h;d++)if((S[d]||T[d])&&p[i+d])return true;return false;}
long otbr=0;
void fin(int s){if(s>2*h){if(BEZPL&&plus_()){otbr++;return;}kol++;string a,b,c;for(int i=0;i<=h;i++){a+=S[i]?'#':'.';b+=T[i]?'#':'.';c+=p[i]?'+':'-';}R[a+" "+b].insert(c);return;}for(int x=0;x<2;x++){p[s]=x;if(ok2(h,s))fin(s+1);}}
void go(int m){if(m>h){fin(h+1);return;}for(int x=0;x<2;x++)for(int a=0;a<2;a++)for(int b=0;b<2;b++){if(x&&(a||b))continue;if(m==0&&a!=b)continue;p[m]=x;w[h+m]=a;w[h-m]=b;S[m]=x+b;T[m]=x+a;if(m==0&&S[0]!=1)continue;if(ok(m))go(m+1);}}
int main(int c,char**v){h=atoi(v[1]);if(c>2)BEZPL=atoi(v[2]);p.assign(2*h+1,0);w.assign(2*h+1,0);S.assign(h+1,0);T.assign(h+1,0);go(0);
  map<string,long> cl;long tri=0;printf("h=%d, без плюсов: решений %ld (отброшено с плюсами %ld), пар (S,T) %zu\n",h,kol,otbr,R.size());
  for(auto&[k,q]:R)for(auto&pp:q){string a=k.substr(0,h+1),b=k.substr(h+2);int A=count(a.begin(),a.end(),'#'),B=count(b.begin(),b.end(),'#');bool est=pp.find('+')!=string::npos;
    if(!est)cl["без сумм (решётки)"]++;else if(min(A,B)<=2)cl[pp[0]=='+'?"сумма в самом углу, мало линий":"есть суммы, но с одной стороны не больше двух линий"]++;else{tri++;cl[pp[0]=='+'?"сумма в самом углу, линий по 3 и больше":"ЕСТЬ СУММЫ и линий по 3 и больше"]++;if(tri<=12)printf("   %s  суммы %s\n",k.c_str(),pp.c_str());}}
  for(auto&[k,n]:cl)printf("  %s: %ld\n",k.c_str(),n);}

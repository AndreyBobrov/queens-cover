// Точный наибольший счёт пустых мест участка без потерь. запуск: ./slova e T длина строки..., например: ./slova 4 34 200 1 3 4 5 7 8 9 10
// Точный максимум числа пустых мест на участке без потерь (слово из 0,S,D любой длины до N), если нет T нулей подряд, строки R.
// Правило: w[u]!=0, i из R, u-i и u+i внутри => w[u+i]=S или w[u-i]=D. Динамика по последним 2*max(R) буквам.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U;
int main(int ac,char**av){ int e=atoi(av[1]),T=atoi(av[2]),N=atoi(av[3]); vector<int>R; for(int i=4;i<ac;i++)R.push_back(atoi(av[i])); sort(R.begin(),R.end()); int mx=R.back(),w=2*mx; if(w>31){puts("wide");return 1;}
 // граница
 int ML=0,MR=0; for(int t=1;t<e;t++){int a=0,b=0;for(int x:R){if(!a&&x%e==t)a=x;if(!b&&x%e==(e-t)%e)b=x;} if(!a||!b){puts("нет вычета");return 1;} int m=(a+b)/e; ML=max(ML,b+m*e);MR=max(MR,a+max(m+1,3)*e);} int bd=ML+MR+T-2+2*e; if(e==1)bd=T;
 // состояние: 2 бита на букву, последние w букв (младшие = последние), старшие биты: run нулей (до T-1); до начала участка буква 3 = "вне"
 U mask=(w==32)?~0ull:((1ull<<(2*w))-1); if(w>28){puts("wide2");return 1;}
 unordered_map<U,int> cur,nx; cur[mask]=0; int best=0,bl=0; size_t mxs=0;
 for(int p=0;p<N;p++){ nx.clear(); nx.reserve(cur.size()*2); for(auto&kv:cur){ U s=kv.first&mask; int run=kv.first>>(2*w); for(int c=0;c<3;c++){ if(c==0&&run+1>=T)continue; bool ok=true; for(int i:R){ int a=(s>>(2*(i-1)))&3, b=(s>>(2*(2*i-1)))&3; if(a==3||b==3)continue; /* a=w[p-i], b=w[p-2i] */ if(a!=0&&c!=1&&b!=2){ok=false;break;} } if(!ok)continue; U ns=((s<<2)|c)&mask; U key=ns|((U)(c==0?run+1:0)<<(2*w)); int v=kv.second+(c==0); auto it=nx.find(key); if(it==nx.end())nx[key]=v; else it->second=max(it->second,v); if(v>best){best=v;bl=p+1;} } } swap(cur,nx); mxs=max(mxs,cur.size()); if(cur.size()>30000000){puts("много состояний");break;} }
 printf("e=%d T=%d R={",e,T);for(int x:R)printf("%d ",x);printf("}: наиб. пустых %d (длина %d из %d), граница %d%s, состояний %zu\n",best,bl,N,bd,best>bd?"  НАРУШЕНИЕ":"",mxs); }

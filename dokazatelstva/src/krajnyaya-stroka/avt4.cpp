// К krajnyaya-stroka.md, раздел 4: цена узора на крайней строке, модуль 2 (первая программа, автор теорем). ./avt4 L a b c ...
// Строки 0,a,b,c (или больше) известны, прочие неизвестны. Потери строки c не больше L. Можно ли побывать в бесплатных циклах с разностями и суммами обеих чётностей (сплошные циклы не в счёт)?
// Если нельзя: B = наибольшее число мест недостающего вида вне сплошных кусков. avt4 L y1 y2 ...
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; int main(int c,char**v){ int Lm=atoi(v[1]); u t=0;int Y=0; for(int i=2;i<c;i++){int y=atoi(v[i]);t|=1u<<(y-1);Y=max(Y,y);} const int m=2; u Q=1u<<Y; size_t N=(size_t)Q*Q*m;
 auto krok=[&](u s,int a,int b,int&w)->u{ u qb=s/Q,rb=s%Q; int r0=rb&1; u rr=(rb>>1)|(u(b)<<(Y-1)); bool e=(a||r0)&&((t&~(qb|rr))==0); w=a+r0-(e?1:0); return (((qb<<1)|a)&(Q-1))*Q+rr; };
 vector<u> idx(N),low(N); vector<int> comp(N,-1); vector<unsigned char> K; u cnt=0; int nc=0; vector<u> st; vector<pair<u,int>> cs;
 for(size_t n0=0;n0<N;n0++){ if(idx[n0])continue; cs.push_back({(u)n0,0}); idx[n0]=low[n0]=++cnt; st.push_back(n0); while(!cs.empty()){ u n=cs.back().first;int&i=cs.back().second; if(i<4){int a=i&1,b=i>>1;i++;int w;u s2=krok(n/m,a,b,w);if(w)continue;u n2=s2*m+(n%m+1)%m; if(!idx[n2]){idx[n2]=low[n2]=++cnt;st.push_back(n2);cs.push_back({n2,0});}else if(comp[n2]<0)low[n]=min(low[n],idx[n2]);} else { if(low[n]==idx[n]){while(1){u z=st.back();st.pop_back();comp[z]=nc;if(z==n)break;}nc++;K.push_back(0);} cs.pop_back(); if(!cs.empty())low[cs.back().first]=min(low[cs.back().first],low[n]);} } }
 auto ves=[&](u n,int i,int kl){ int f=n%m; if(kl<2)return (i&1)&&f==kl; return ((n/m)%Q&1)&&f==kl-2; };
 for(size_t n=0;n<N;n++)for(int i=0;i<4;i++){int w;u s2=krok(n/m,i&1,i>>1,w);if(w)continue;u n2=s2*m+(n%m+1)%m;if(comp[n2]!=comp[n])continue;for(int kl=0;kl<4;kl++)if(ves(n,i,kl))K[comp[n]]|=1<<kl;}
 for(int f=0;f<m;f++){K[comp[(size_t)(Q-1)*Q*m+f]]=0;K[comp[(size_t)(Q-1)*m+f]]=0;} // сплошные D и сплошные P
 { size_t ks=0; for(size_t n=0;n<N;n++){int z=comp[n]; if(z==comp[(size_t)(Q-1)*Q*m]||z==comp[(size_t)(Q-1)*m])ks++;} if(ks!=2*m){printf("SPLOSHNYE NE ODNI %zu\n",ks);return 1;} int spl[4]={comp[(size_t)(Q-1)*Q*m],comp[(size_t)(Q-1)*Q*m+1],comp[(size_t)(Q-1)*m],comp[(size_t)(Q-1)*m+1]}; if(spl[0]==spl[2]){puts("sploshnye svyazany");} }
 // начальные состояния: каждая известная строка накрыта у столбца a; r(Y) неизвестно, поэтому строка Y не проверяется
 auto nach=[&](u s){u qb=s/Q,rb=s%Q; for(int y=1;y<Y;y++)if(t>>(y-1)&1)if(!((qb>>(y-1)&1)||(rb>>y&1)))return false; return true;};
 vector<vector<size_t>> oc(Lm+3); vector<unsigned char> dist(N*16,255); auto push=[&](u n,u M,int w){M|=K[comp[n]];size_t z=(size_t)n*16+M;if(w<=Lm&&dist[z]>w){dist[z]=w;oc[w].push_back(z);}};
 for(size_t s=0;s<(size_t)Q*Q;s++)if(nach(s))push(s*m,0,0);
 int za=-1; for(int w=0;w<=Lm&&za<0;w++)for(size_t j=0;j<oc[w].size();j++){size_t z=oc[w][j];u n=z/16,M=z%16;if(dist[z]<w)continue;if(M==15){za=w;break;}for(int i=0;i<4;i++){int ww;u s2=krok(n/m,i&1,i>>1,ww);if(w+ww<=Lm)push(s2*m+(n%m+1)%m,M,w+ww);}}
 printf("T 0");for(int y=1;y<=Y;y++)if(t>>(y-1)&1)printf(" %d",y); if(za>=0){printf(" : mozhno pri %d\n",za);return 0;} 
 // B: самый длинный путь по мере kl, не заходя в циклы с kl; comp идёт в обратном топологическом порядке
 vector<vector<u>> ch(nc); { vector<u> r(nc); for(size_t n=0;n<N;n++)r[comp[n]]++; for(int i=0;i<nc;i++)ch[i].reserve(r[i]); for(size_t n=0;n<N;n++)ch[comp[n]].push_back(n);} vector<unsigned char>().swap(dist);
 int B=0; for(int kl=0;kl<4;kl++){ vector<vector<short>> V(Lm+3,vector<short>(nc,-1)); for(size_t s=0;s<(size_t)Q*Q;s++)if(nach(s))for(int f=0;f<1;f++)V[0][comp[s*m]]=0; for(int w=0;w<=Lm;w++)for(int q=nc-1;q>=0;q--){ if(V[w][q]<0||(K[q]>>kl&1))continue; B=max(B,(int)V[w][q]); for(u n:ch[q])for(int i=0;i<4;i++){int ww;u s2=krok(n/m,i&1,i>>1,ww);u n2=s2*m+(n%m+1)%m;int q2=comp[n2]; if(w+ww>Lm||(ww==0&&q2==q))continue; short z=V[w][q]+ves(n,i,kl); if(V[w+ww][q2]<z)V[w+ww][q2]=z;} } }
 
 // NZ: наибольшее число занятых столбцов до сплошного куска разностей (начало любое); 30000 = сколько угодно
 int NZ=-1; { const int INF=30000; vector<char> blk(nc,0); auto zan=[&](u n,int i){u s=n/m,qb=s/Q,rb=s%Q;int a=i&1;u rr=(rb>>1)|(u(i>>1)<<(Y-1));return !((a||(rb&1))&&((t&~(qb|rr))==0));};
  for(size_t n=0;n<N;n++)for(int i=0;i<4;i++){int w;u s2=krok(n/m,i&1,i>>1,w);if(w)continue;u n2=s2*m+(n%m+1)%m;if(comp[n2]==comp[n]&&zan(n,i))blk[comp[n]]=1;}
  vector<vector<short>> V(Lm+3,vector<short>(nc,-1)); for(size_t n=0;n<N;n++)V[0][comp[n]]=0; int cD[2]={comp[(size_t)(Q-1)*Q*m],comp[(size_t)(Q-1)*Q*m+1]};
  for(int w=0;w<=Lm;w++)for(int q=nc-1;q>=0;q--){ if(V[w][q]<0)continue; if(blk[q])V[w][q]=INF; if(q==cD[0]||q==cD[1])NZ=max(NZ,(int)V[w][q]+Lm-w); for(u n:ch[q])for(int i=0;i<4;i++){int ww;u s2=krok(n/m,i&1,i>>1,ww);u n2=s2*m+(n%m+1)%m;int q2=comp[n2];if(w+ww>Lm||(ww==0&&q2==q))continue; short z=min(INF,V[w][q]+(int)zan(n,i)); if(V[w+ww][q2]<z)V[w+ww][q2]=z;} } }
 printf(" : NELZYA pri %d poteryakh, B = %d, NZ = %d\n",Lm,B,NZ); }

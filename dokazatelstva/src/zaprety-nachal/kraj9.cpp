// Крайняя строка с учётом углов: строки с отступами из T свободны, остальные от 1 до H заняты (H наибольший в T).
// Потери: l строки c (вместе с углами) не больше lm, l + потери столбцов a1 и a2 на строках 1..H не больше sm. Случаи (2,4) и (3,3).
// ./kraj9 lm sm набор...   набор 1,9 . Печатает, сколько состояний живо (достижимы слева и справа в пределах потерь) и какие есть узоры.
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long U; typedef long long ll;
int H,lm,sm,SMV=-1; U T; // бит y-1; SMV: полный запас потерь для отсечения (если не задан, sm)
inline int ix(int l,int s){ return l*6+s; } u DOP; // допустимые пары (потери строки, потери боков)
inline u sdv(u m,int dl,int ds){ u r=0; for(int l=0;l+dl<=lm;l++) for(int s=0;s+ds<=5;s++) if(m>>ix(l,s)&1){ int a=l+dl,b=s+ds; if(a+b<=sm) r|=1u<<ix(a,b);} return r; }
struct KH{ size_t operator()(const array<U,2>&k)const{ U h=k[0]*0x9E3779B97F4A7C15ull^(k[1]+0x7F4A7C15)*0xBF58476D1CE4E5B9ull; return h^(h>>29); } };
struct Graf{ vector<U> ky; unordered_map<U,int> no; vector<u> vp,nz; vector<array<int,8>> go; };
int ML=0,MR=0; // 1: у левого (правого) края этого класса столбцов нет ни самого крайнего столбца, ни свободных строк: все его диагонали там потери
U M; inline bool hod(U s,int o,U&s2){ U Q=s&M,F=s>>32; int q=o&1,r=o>>1&1,e=o>>2; if((F&1)&&!r) return false; if(e&&!q&&!r) return false; U F2=F>>1; if(e) F2|=T&~Q; s2=(((Q<<1)|q)&M)|(F2<<32); return true; }
inline int cost(int o){ return (o&1)+(o>>1&1)-(o>>2&1); }
// Отсечение. Для свободной строки y пусть N(x) число мест z из [x-y,x), где q(z) = 0 и r(z+y) = 1. Вдоль класса по модулю y величина q(z)-r(z+y) растёт только за счёт потерь строки c,
// а у правого края N не больше числа свободных строк в (0,y] и потерь столбца a2 на них. Значит, N(x) - (свободных в (0,y]) не больше оставшихся потерь.
U RV[33]; inline U obr(U q,int y){ U r=0; for(int i=0;i<y;i++) r|=(q>>i&1)<<(y-1-i); return r; }
// LMV >= 0 (полный запас потерь строки c): если вынуждены две суммы подряд и строка 1 свободна, впереди есть ещё потеря строки c (иначе суммы идут сплошь до правого края). Только вдали от правого края.
int LMV=-1,NARA=1;
inline u otsech(U s,u m){ U Q=s&M,F=s>>32; int nu=0; if(LMV>=0&&(T&1)&&(F&(F>>1))){ for(int l=LMV;l<4;l++) for(int q=0;q<=5;q++) m&=~(1u<<ix(l,q)); if(!m) return 0; } for(U t=T;t;t&=t-1){ int y=__builtin_ctzll(t)+1; U w=(1ull<<y)-1; int tc=MR?0:__builtin_popcountll(T&w); int f=__builtin_popcountll(F&w)-tc; if(f<=nu) continue; nu=max(nu,__builtin_popcountll(F&w&~obr(Q&w,y))-tc); } // то же для пары строк y < y2: q(z-y)-r(z+y2) растёт за счёт потерь строки y, а их впереди не больше (потерь строки 0) + F_y(x) - F_y(конец)
 if(NARA) for(U t=T;t;t&=t-1){ int y=__builtin_ctzll(t)+1; U wy=(1ull<<y)-1; int Fv=__builtin_popcountll(Q&wy)-__builtin_popcountll(F&wy); for(U t2=t&(t-1);t2;t2&=t2-1){ int y2=__builtin_ctzll(t2)+1,d=y2-y; U w=(1ull<<d)-1; /* z от x-d до x-1: q(z-y) биты Q с y..y2-1, r(z+y2) биты F с y..y2-1 */ int N=__builtin_popcountll((F>>y)&w&~obr((Q>>y)&w,d)); int sv=MR?0:__builtin_popcountll((T>>y)&w)+__builtin_popcountll(T&wy); int X=N-sv-max(Fv,MR?0:-__builtin_popcountll(T&wy)); if(X>0) nu=max(nu,(X+1)/2); } }
 if(nu<=0) return m; u r=0; for(int l=0;l<=lm;l++) for(int q=0;q<=5;q++) if((m>>ix(l,q)&1)&&l+q+nu<=(SMV<0?sm:SMV)) r|=1u<<ix(l,q); return r; }
vector<pair<int,u>> NACH; vector<int> NSV,NMN; // наибольшее и наименьшее число свободных среди первых H+1 столбцов
 // состояния после первых H+1 столбцов
bool vpered(Graf&G,size_t pred){ NACH.clear(); NSV.clear(); NMN.clear(); M=(1ull<<H)-1; G=Graf(); typedef array<U,2> K2; unordered_map<K2,u,KH> a,b; unordered_map<K2,int,KH> ca,cb,ma,mb; // ca: наибольшее число свободных среди пройденных столбцов // ключ: Q|F<<32, остаток начального ряда (биты y-1 для y >= x)
  // начальные ряды
  function<void(int,U,int)> f=[&](int y,U I,int c){ if(c>min(sm,5)) return; if(y>H){ a[{I,I}]|=1u<<ix(0,0); /* c здесь только отсечение: сами потери столбца a1 считаются ниже, на столбце x = y (до 14:00 01.01 считались дважды) */ ca[{I,I}]=0; ma[{I,I}]=0; return; } f(y+1,I,c); f(y+1,I|(1ull<<(y-1)),c+((!ML&&(T>>(y-1)&1))?0:1)); }; f(1,0,0);
  for(int x=ML?1:0;x<=H;x++){ b.clear(); cb.clear(); mb.clear(); for(auto&p:a){ int sv=ca[p.first],mv=ma[p.first]; U s=p.first[0],I=p.first[1]; for(int o=0;o<8;o++){ U s2; if(x==0&&!(o>>2)) continue; if(!hod(s,o,s2)) continue; int ds=0; if(x>=1){ int v=(I>>(x-1)&1)+(o>>1&1)-(ML?0:(int)(T>>(x-1)&1)); if(v<0) continue; ds=v; } u m=otsech(s2,sdv(p.second,cost(o),ds)); if(!m) continue; U I2= x>=1? I&~((1ull<<x)-1):I; b[{s2,I2}]|=m; int&w=cb[{s2,I2}]; w=max(w,sv+(o>>2)); auto im=mb.find({s2,I2}); if(im==mb.end()) mb[{s2,I2}]=mv+(o>>2); else im->second=min(im->second,mv+(o>>2)); } } a.swap(b); ca.swap(cb); ma.swap(mb); if(a.size()>pred) return false; }
  vector<int> och; auto dob=[&](U s,u m){ auto it=G.no.find(s); int i; if(it==G.no.end()){ i=G.ky.size(); G.no[s]=i; G.ky.push_back(s); G.vp.push_back(0);} else i=it->second; if(m&~G.vp[i]){ G.vp[i]|=m; och.push_back(i);} };
  for(auto&p:a){ dob(p.first[0],p.second); NACH.push_back({G.no[p.first[0]],p.second}); NSV.push_back(ca[p.first]); NMN.push_back(ma[p.first]); } for(size_t j=0;j<och.size();j++){ int i=och[j]; if(G.ky.size()>pred) return false; U s=G.ky[i]; u m=G.vp[i]; for(int o=0;o<8;o++){ U s2; if(!hod(s,o,s2)) continue; u r=otsech(s2,sdv(m,cost(o),0)); if(r) dob(s2,r); } if(j>50000000) return false; }
  return true; }
bool post(Graf&G,size_t pred){ if(!vpered(G,pred)) return false; vector<int> och;
  int n=G.ky.size(); G.go.assign(n,{}); vector<vector<int>> ob(n); for(int i=0;i<n;i++) for(int o=0;o<8;o++){ U s2; G.go[i][o]=-1; if(!hod(G.ky[i],o,s2)) continue; auto it=G.no.find(s2); if(it!=G.no.end()){ G.go[i][o]=it->second; ob[it->second].push_back(i*8+o);} }
  // назад: nz[i] пары потерь, которых хватает от состояния i до правого края
  G.nz.assign(n,0); och.clear(); if(MR) for(int i=0;i<n;i++){ int c=__builtin_popcountll(G.ky[i]&M)+__builtin_popcountll(G.ky[i]>>32); if(c<=5&&c<=sm) G.nz[i]|=1u<<ix(0,c); if(G.nz[i]) och.push_back(i); }
  if(!MR) for(int i=0;i<n;i++){ U Q=G.ky[i]&M,F=G.ky[i]>>32; for(int o=4;o<8;o++){ U s2; if(!hod(G.ky[i],o,s2)) continue; U F2=s2>>32; int c=0; for(int y=1;y<=H;y++){ int q=Q>>(y-1)&1,r=F2>>(y-1)&1,t=T>>(y-1)&1; c+=q+r-t; } if(c<0){ puts("oshibka"); exit(1);} if(c<=5&&cost(o)<=lm&&cost(o)+c<=sm) G.nz[i]|=1u<<ix(cost(o),c); } if(G.nz[i]) och.push_back(i); }
  for(size_t j=0;j<och.size();j++){ int i=och[j]; u m=G.nz[i]; for(int e:ob[i]){ int k=e/8; u r=sdv(m,cost(e%8),0); if(r&~G.nz[k]){ G.nz[k]|=r; och.push_back(k);} } }
  return true; }
// совместимы ли потери слева (m1) и справа (m2)
bool sovm(u m1,u m2){ for(int l=0;l<=lm;l++) for(int s=0;s<=5;s++) if(m1>>ix(l,s)&1) for(int a=0;a+l<=lm;a++) for(int b=0;b+s<=5;b++) if((m2>>ix(a,b)&1)&&l+a+s+b<=sm) return true; return false; }
#ifndef BIBL
int main(int c,char**v){ lm=atoi(v[1]);sm=atoi(v[2]); for(int i=3;i<c;i++){ vector<int> t; string z=v[i]; for(char&h:z) if(h==',') h=' '; stringstream q(z); int x; while(q>>x) t.push_back(x); H=t.back(); T=0; for(int y:t) T|=1ull<<(y-1); Graf G; auto t0=clock(); if(!post(G,8000000)){ printf("0,%s (%d,%d): slishkom mnogo, %zu\n",v[i],lm,sm,G.ky.size()); continue; } int n=G.ky.size(); vector<char> zh(n); int nj=0; for(int j=0;j<n;j++){ zh[j]=sovm(G.vp[j],G.nz[j]); nj+=zh[j]; }
   // простые циклы цены 0 среди живых
   vector<int> num(n,0),low(n),comp(n,-1); vector<char> it(n,0); vector<int> st,cs; int cnt=0,nc=0; for(int r=0;r<n;r++) if(zh[r]&&!num[r]){ cs.push_back(r); num[r]=low[r]=++cnt; st.push_back(r); while(!cs.empty()){ int a=cs.back(); if(it[a]<8){ int o=it[a]++; if(cost(o)) continue; int w=G.go[a][o]; if(w<0||!zh[w]) continue; if(!num[w]){num[w]=low[w]=++cnt;st.push_back(w);cs.push_back(w);} else if(comp[w]<0) low[a]=min(low[a],num[w]); } else { cs.pop_back(); if(low[a]==num[a]){ int w; do{w=st.back();st.pop_back();comp[w]=nc;}while(w!=a); nc++; } if(!cs.empty()) low[cs.back()]=min(low[cs.back()],low[a]); } } }
   vector<array<int,4>> K(nc,{0,0,0,0}); for(int a=0;a<n;a++) if(comp[a]>=0) for(int o=0;o<8;o++) if(!cost(o)){ int w=G.go[a][o]; if(w>=0&&comp[w]==comp[a]){ auto&k=K[comp[a]]; k[0]++;k[1]+=o&1;k[2]+=o>>1&1;k[3]+=o>>2; } } map<array<int,4>,int> uz; double mx=0; for(auto&k:K) if(k[0]){ uz[k]++; mx=max(mx,(double)k[3]/k[0]); } printf("0,%s (%d,%d): sost %d zhivyh %d | uzorov %zu, naib. dolya svobodnyh %.3f | %.1f s |",v[i],lm,sm,n,nj,uz.size(),mx,(clock()-t0)/1e6); int p=0; for(auto&k:uz) if(p++<14) printf(" %d:%d/%d/%d x%d",k.first[0],k.first[1],k.first[2],k.first[3],k.second); puts(""); fflush(stdout); } }
#endif

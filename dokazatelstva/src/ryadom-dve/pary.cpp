// Сколько классов по модулю m (b или b-1) занимают вместе узоры периода m на одном пути. Отдельный счёт числа u_m из леммы 30, своя запись: узоры заданы списком из леммы 28, компонент связности нет.
// Строки 0, 1, b. Состояние перед столбцом x: q на [x-b,x), r на [x,x+b), x mod m, потери l и s, множество занятых классов. ./pary b lm sm
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef unsigned u32;
int main(int c,char**v){ const int b=atoi(v[1]),lm=atoi(v[2]),sm=atoi(v[3]); const u32 mk=(1u<<b)-1,sred=mk&~1u&~(1u<<(b-1)); auto pc=[](u32 x){return __builtin_popcount(x);};
  for(int m:{b,b-1}){ // узор: множество P классов без соседних; разность в z, если z из P, сумма в z, если z-1 из P
    map<array<u32,3>,u32> uz; for(u32 P=1;P<(1u<<m);P++){ u32 S=(P<<1|P>>(m-1))&((1u<<m)-1); if(P&S)continue; for(int x=0;x<m;x++){ u32 Q=0,R=0; for(int i=1;i<=b;i++)Q|=(P>>(((x-i)%m+m)%m)&1)<<(i-1); for(int i=0;i<b;i++)R|=(S>>((x+i)%m)&1)<<i; uz[{Q,R,(u32)x}]=P|S; } }
    unordered_set<U> vid; vector<U> och; int mx=0; long fin=0; auto pol=[&](u32 Q,u32 R,int x,int l,int s,u32 M){ if(l>lm||l+s>sm)return; auto t=uz.find({Q,R,(u32)x}); if(t!=uz.end())M|=t->second; U w=Q|(U)R<<b|(U)x<<2*b|(U)l<<(2*b+4)|(U)s<<(2*b+7)|(U)M<<(2*b+10); if(vid.insert(w).second)och.push_back(w); };
    auto shag=[&](u32 Q,u32 R,int q,int rb,int&e){ const u32 R1=R>>1|(u32)rb<<(b-1); e=(q|(R&1))&&((Q&1)|(R1&1))&&((Q>>(b-1)&1)|rb); return make_pair((Q<<1|q)&mk,R1); };
    for(u32 Q=0;Q<=mk;Q++)if(pc(Q&sred)<=sm)for(u32 R=0;R<=mk;R++)for(int z=0;z<4;z++){ int e; auto [Q2,R2]=shag(Q,R,z&1,z>>1,e); if(!e)continue; pol(Q2,R2,1%m,(z&1)+(int)(R&1)-1,pc(Q)+pc(R2)-2,0); } // R2 = r(1..b)
    for(size_t i=0;i<och.size();i++){ const U w=och[i]; const u32 Q=w&mk,R=w>>b&mk,M=w>>(2*b+10); const int x=w>>2*b&15,l=w>>(2*b+4)&7,s=w>>(2*b+7)&7; for(int z=0;z<4;z++){ int e; auto [Q2,R2]=shag(Q,R,z&1,z>>1,e); const int l2=l+(z&1)+(int)(R&1)-e; pol(Q2,R2,(x+1)%m,l2,s,M); if(e&&l2<=lm&&l2+s+pc(Q)+pc(R2)-2<=sm){fin++;mx=max(mx,pc(M));} } }
    printf("0,1,%d (%d,%d): по модулю %d узоры на одном пути занимают не больше %d классов; состояний %zu, концов %ld\n",b,lm,sm,m,mx,och.size(),fin); fflush(stdout); } }

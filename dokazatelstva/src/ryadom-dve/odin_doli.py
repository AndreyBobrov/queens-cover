"""Правило долей для первых трёх строк ровно 0, a, b (данные от ./odin_moy d ...), точные дроби. Ограничения: разности и суммы по классам (E, E' из trojki), свободные столбцы по классам не больше 2k/d+2+2/d и всего не меньше 2k, ширина не больше 4k+1."""
import sys
from fractions import Fraction as F
from trojki_lp import simplex
from trojki_doli import E,Everh
Ev={}
def reshit(f):
    uz=[];B={};mn=[]
    for l in open(f):
        t=l.split()
        if t[0]=='nabor': T,M,lm,sm,h=t[1],int(t[3]),int(t[5]),int(t[7]),int(t[9])
        elif t[0]=='uzor': uz.append(list(map(int,t[1:])))
        elif t[0]=='B': B[int(t[1]),int(t[2])]=F(t[3])+F(1,10**5)
        elif t[0]=='mnozh': mn.append(list(map(int,t[1:])))
    D=[d for d in range(2,14) if M%d==0]; kr=lambda d:2*((21+11*h+d-1)//d)
    for d in D:
        if d not in Ev: Ev[d]=Everh(d)
    def st(z):
        p=z[-1]; o=[]
        for d in D:
            for s in (0,1):
                for i in range(d): g=F(sum(z[s*M+i:(s+1)*M:d]),p); o+=[-g,g]
            for i in range(d): o.append(F(sum(z[2*M+i:3*M:d]),p))
        return o+[-F(sum(z[:M]),p),-F(sum(z[M:2*M]),p),-F(sum(z[2*M:3*M]),p),F(1)]
    S=[st(z) for z in uz]; b=[];kk=[]
    for d in D:
        for s in (0,1):
            for i in range(d): b+=[E[d]+B[d,s]+kr(d),Ev[d]+lm+B[d,s]]; kk+=[F(1,d),F(-1,d)]
        for i in range(d): b.append(2+F(2,d)+B[d,2]); kk.append(F(-2,d))
    ob=2*(21+11*h); b+=[F(9,2)+B[1,0]+ob,F(9,2)+B[1,1]+ob,B[1,2]+ob,F(1)]; kk+=[F(1),F(1),F(2),F(-4)]
    hud=(F(-1),None)
    for m in mn:
        try: z=-simplex([-x for x in b],[[-x for x in S[j]] for j in m]+[[-x for x in kk]],[F(0)]*len(m)+[F(-1)])[0]
        except AssertionError: z=F(10**9)
        if z>hud[0]: hud=(z,m)
    print(f'{{0,{T}}} ({lm},{sm}) M={M} h={h}: узоров {len(uz)}, множеств {len(mn)}, наибольшее допустимое k = {float(hud[0]):.2f}',flush=True)
for f in sys.argv[1:]: reshit(f)

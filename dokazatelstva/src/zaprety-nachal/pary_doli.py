"""Правило долей, точные дроби, для данных ./pary_moy d ... (как odin_doli.py, но и для класса столбцов по модулю g). Ограничения в классе: разностей и сумм в столбцах одного класса по модулю gd не меньше k/(gd)-E(gd) и не больше k/(gd)+E'(gd)+потери (gd <= 12);
свободных в подклассе не больше 2k/(gd)+2+2/(gd), во всём классе не меньше 2k/g-(g-1)(2+2/g); мест не больше (4k+1)/g+1. При g = 1 ещё края 21+11h и всего разностей и сумм не меньше k-4,5."""
import sys
from fractions import Fraction as F
from trojki_lp import simplex
from trojki_doli import E,Everh
Ev={}
def reshit(f,pech=True):
    uz=[];B={};mn=[]
    for l in open(f):
        t=l.split()
        if t[0]=='nabor': T,M,lm,sm,h,g,kr=t[1],int(t[3]),int(t[5]),int(t[7]),int(t[9]),int(t[13]),t[15]; KU=(int(t[17]),int(t[18]))
        elif t[0]=='uzor': uz.append(list(map(int,t[1:])))
        elif t[0]=='B': B[int(t[1]),int(t[2])]=F(t[3])+F(1,10**5)
        elif t[0]=='mnozh': mn.append(list(map(int,t[1:])))
        else: return None
    D=[d for d in range(1,14) if M%d==0 and (d,0) in B]; rs=all(2*sum(z[:M])==2*sum(z[M:2*M])==z[-1] for z in uz if sum(z[2*M:3*M])==z[-1]); kraj=lambda d,vid=2:0 if g>1 else sum(x//(d*(2 if rs and d%2 and vid<2 else 1))+2 for x in KU) if h<0 else 2*((21+11*h+d-1)//d)
    DE=[d for d in D if g*d in E]
    for d in DE:
        if g*d not in Ev: Ev[g*d]=Everh(g*d)
    def st(z):
        p=z[-1]; o=[]
        for d in DE:
            for s in (0,1):
                for i in range(d): x=F(sum(z[s*M+i:(s+1)*M:d]),p); o+=[-x,x]
        for d in D:
            for i in range(d): o.append(F(sum(z[2*M+i:3*M:d]),p))
        o.append(-F(sum(z[2*M:3*M]),p)); o.append(F(1))
        if g==1: o+=[-F(sum(z[:M]),p),-F(sum(z[M:2*M]),p)]
        return o
    S=[st(z) for z in uz]; b=[];kk=[]
    for d in DE:
        for s in (0,1):
            for i in range(d): b+=[E[g*d]+B[d,s]+kraj(d,0),Ev[g*d]+lm+B[d,s]]; kk+=[F(1,g*d),F(-1,g*d)]
    for d in D:
        for i in range(d): b.append(2+F(2,g*d)+B[d,2]); kk.append(F(-2,g*d))
    ob=0 if g>1 else sum(KU) if h<0 else 2*(21+11*h)
    b+=[(g-1)*(2+F(2,g))+B[1,2]+ob,1+F(1,g) if g>1 else F(1)]; kk+=[F(2,g),F(-4,g)]
    if g==1: o2=ob//2+2 if h<0 and rs else ob; b+=[F(9,2)+B[1,0]+o2,F(9,2)+B[1,1]+o2]; kk+=[F(1),F(1)]
    hud=(F(-1),None)
    for m in mn:
        try: z=-simplex([-x for x in b],[[-x for x in S[j]] for j in m]+[[-x for x in kk]],[F(0)]*len(m)+[F(-1)])[0]
        except AssertionError: z=F(10**9)
        if z>hud[0]: hud=(z,m)
    if pech: print(f'{{0,{T}}} g={g} край {kr} ({lm},{sm}) M={M} h={h}: узоров {len(uz)}, множеств {len(mn)}, наибольшее допустимое k = {float(hud[0]):.2f}',flush=True)
    return hud[0]
if __name__=='__main__':
    for f in sys.argv[1:]: reshit(f)

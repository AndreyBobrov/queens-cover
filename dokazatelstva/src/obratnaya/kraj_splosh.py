"""Шаги А и Б обратной теоремы для сплошных краёв, проверка на накрытиях. python3 kraj_splosh.py секунд файл...
Нижняя строка c, u(x)=1[x+c в U], v(x)=1[c-x в V], r0, r1 потери строк c и c+1. Нужны свободные строки c, c+1, c+2.
А: обрыв куска сумм (u(x)=1, u(x+2)=0, a<=x<=b-2) бывает не больше R0+R1+1 раз; так же начало куска разностей.
Б: в оборванном куске из N мест потерь не меньше половины числа чётных m<=N, для которых строка c+m свободна."""
import os,sys,time
from collections import Counter
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','stroenie'))
ar=sys.argv[:]; sys.argv=['x']
from stroenie import nabory,mnozh,storona
st={};dol=Counter()
def ch(n,l,r,inf=None):
    s=st.setdefault(n,[0,0,-10**9]); s[0]+=1; s[2]=max(s[2],l-r)
    if l>r:
        s[1]+=1
        if n[0]!='X' and s[1]<3: print('НАРУШЕНИЕ',n,l,r,inf)
def kraj(E,F,U,V):
    a,b,c=min(E),max(E),min(F)
    if not (c+1 in F and c+2 in F) or b-a<4 or max(F)<c+4: return False
    u=lambda x:(x+c) in U; v=lambda x:(c-x) in V
    r0={x:u(x)+v(x)-(x in E) for x in range(a,b+1)}; R0=sum(r0.values()); R1=sum((x+c+1 in U)+(c+1-x in V)-(x in E) for x in range(a,b+1))
    ob=[x for x in range(a,b-1) if u(x) and not u(x+2)]; na=[x for x in range(a+2,b+1) if v(x) and not v(x-2)]
    ch('А суммы',len(ob),R0+R1+1,(E,F,U,V)); ch('А разности',len(na),R0+R1+1); ch('X А без R1',len(ob),R0+1); ch('X А без единицы',len(ob),R0+R1); ch('X А без R0',len(ob),R1+1)
    for q in ob:
        N=0
        while q-2*N>=a and u(q-2*N): N+=1
        L=sum(r0[q-2*i]>0 for i in range(N)); T=sum(1 for m in range(2,N+1,2) if c+m in F)
        ch('Б',T,2*L,(E,F,U,V)); ch('X Б: T<=L',T,L); ch('X Б: T<=2L-1',T,2*L-1 if L else 0)
        dol['оборванных кусков']+=1; dol['наибольшая длина оборванного']=max(dol['наибольшая длина оборванного'],N)
    return True
def ravn(X,m): c=[sum(1 for t in X if t%m==r) for r in range(m)]; return max(c)-min(c)
def spl(F,h): c=min(F); return all(c+i in F for i in range(h))
t0=time.time(); srok=float(ar[1])
for f in ar[2:]:
    D=Counter(); L=list(nabory(f)); sh=max(1,len(L)//4000); t1=time.time()
    for p in L[::sh]:
        if time.time()-t1>srok/len(ar[2:]): break
        E,F,U,V=mnozh(p); k=(len(p[0])-1)//4
        if '?' in p[0] or '?' in p[1]: continue
        bl=ravn(E,3)<=4 and ravn(F,3)<=4 and ravn(E,2)<=4 and ravn(F,2)<=4
        D['наборов']+=1; D['равномерных']+=bl
        S4=[storona(E,F,U,V,s) for s in range(4)]
        for S in S4: kraj(*S)
        if bl:
            for h in (3,4,6): D[f'все 4 края сплошные на {h}']+=all(spl(S[1],h) for S in S4)
            D['у каждого края три подряд среди первых 6 свободных']+=all(any(all(sorted(S[1])[j]+i in S[1] for i in range(3)) for j in range(4)) for S in S4)
    print(f.split('/')[-1],dict(D),flush=True)
for n,(z,b_,d) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b_}, ближе всего {d}')
print(dict(dol))

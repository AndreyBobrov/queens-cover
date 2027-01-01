"""Лемма 28: полный перебор узоров без потерь для первых свободных строк 0, a, b (a = 1 или b = a+1). python3 uzory.py
Узор: периодичные q, r; свободен столбец x, если q(x)+r(x) = 1 (обе сразу нельзя, это потеря строки 0); на строках a и b свободный столбец тоже накрыт. Длина L: перебираются все узоры, у которых L это период."""
import sys
def uzory(a,b,L):
    v=[None]*L; out=[]
    # цвет места: 0 пусто, 1 разность, 2 сумма. Для свободного x (цвет не 0) при y = a, b: разность в x-y или сумма в x+y
    def ok(x):
        if not v[x]: return True
        for y in (a,b):
            p,q=v[(x-y)%L],v[(x+y)%L]
            if p is not None and q is not None and p!=1 and q!=2: return False
        return True
    def idi(i):
        if i==L: out.append(tuple(v)); return
        for c in (0,1,2):
            v[i]=c
            if all(ok(x) for x in {i,(i-a)%L,(i+a)%L,(i-b)%L,(i+b)%L} if v[x] is not None): idi(i+1)
        v[i]=None
    idi(0); return out
def vid(a,b,u):
    L=len(u); p=b-1 if a==1 else a; e=[c>0 for c in u]; per=lambda m:all(u[i]==u[(i+m)%L] for i in range(L)); E=e*(p*b); rav=lambda m:len({sum(E[i::m]) for i in range(m)})==1
    if not any(e): return 'пустой'
    if all(e): return 'сплошной'
    P,B=per(p),per(b); assert P!=B,(a,b,u); m,w=(p,b) if P else (b,p); assert rav(w) and not rav(m); return f'период {m}'
if __name__=='__main__':
    sys.setrecursionlimit(10000)
    for a,b,L in ((1,3,12),(1,4,12),(1,5,20),(1,6,15),(1,6,18),(1,7,21),(1,8,21),(2,3,12),(3,4,12),(4,5,20),(5,6,15),(5,6,18),(6,7,21)):
        n={}
        for u in uzory(a,b,L): z=vid(a,b,u); n[z]=n.get(z,0)+1
        print(f'0,{a},{b}, длина {L}:',n,flush=True)
    print('ВЕРНО: каждый узор пустой, сплошной или ровно с одним из двух периодов; равномерен только по чужому модулю')

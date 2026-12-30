from math import gcd,ceil
def lcm(*a):
    r=1
    for t in a: r=r*t//gcd(r,t)
    return r
def om(q):
    c=0;p=2
    while q>1:
        if q%p==0:
            c+=1
            while q%p==0:q//=p
        p+=1
    return c
ms={(p,h-p):lcm(p,h-p,h) for h in range(2,31) for p in range(1,h)}
print('max m',max(ms.values()),'max omega',max(om(m) for m in ms.values()))
Q1={q for q in range(1,481) if 33<=2**om(q)*ceil(481/q)}; Q2={q for q in Q1 if any(m%q==0 for m in ms.values())}
print('допустимых Q',len(Q1),'наибольший',max(Q1),'; с делимостью на m:',len(Q2)); print('M_max',max(lcm(2,a,b) for a in Q1 for b in Q1),'с делимостью',max(lcm(2,a,b) for a in Q2 for b in Q2))
def summa(n,M,X,short,dF,tau,C,err,fi):
    N0=n/(2*M); assert M<=.002*n and n>4.31*M*(M+1) and (4*M+3)/n<=tau
    Eg=2+(2+dF)/M; be=(X+2+7)//2; G0=((1/34-tau)*N0-20-dF)/44; assert 8*G0+6<=(1-tau)*N0-dF and G0>1
    E=4*(3*Eg+2)+2*be*(74*Eg+31)+2*short/M
    return 5*(56*M+70)/(tau*n)+fi*Eg/G0+C*E/N0+err+(240*M+384+6*M+8+2)/n,N0
n=2.8*10**12; L=max(3*6630-2*30,2*480+6630); print('L_crit',L); short=5042*19890+60
r=max((summa(n,M,2328,short,188,6e-4,18.99,.00044,2.356)[0],M) for M in range(2,6271,2)); print('теорема C: худшая поправка',r,'< 1/24 =',1/24,r[0]<1/24,' N0 мин',n/2/6270)
n=9.4*10**10; r=max((summa(n,M,168,170*540,8,1e-3,19.02,.00121,2.357)[0],M) for M in range(2,2521,2)); print('теорема B (5,9): худшая поправка',r,r[0]<1/24)
# что даёт с делимостью Q | m
from itertools import product
for M,nn in ((max(lcm(2,a,b) for a in Q2 for b in Q2),None),(6,None),(2,None)):
    lo,hi=10**9,10**14
    while hi/lo>1.001:
        mid=(lo*hi)**.5
        try: ok=summa(mid,M,2328,short,188,6e-4,18.99,.00044,2.356)[0]<1/24
        except AssertionError: ok=False
        lo,hi=(lo,mid) if ok else (mid,hi)
    print('порог при M =',M,': %.3g'%hi)

# К kraj-bez-progressij.md: лемма 9 (все l до 10), 7а при любом d, теоремы 4 и 5 на списках наборов линий. Запуск: python3 raznoe.py [файлы]
import sys, collections
from chisla import m, Q
def lemma9(l):
    vse=range(l); kol=collections.Counter()
    for A in range(1,1<<l):
        P=A
        while True:                       # P подмножество A, D=A\P
            D=A&~P; p=[i for i in vse if P>>i&1]; q=[i for i in vse if D>>i&1]; B=set(p)|{-i%l for i in q}
            if 0 in B:
                a=set(p)|set(q)
                if all(len({(i-y)%l for i in p}|{(i+y)%l for i in q})==len(a) and {(i-y)%l for i in p}|{(i+y)%l for i in q}==a for y in B):
                    # классы по одной подгруппе?
                    per=[g for g in vse if {(i+g)%l for i in p}==set(p) and {(i+g)%l for i in q}==set(q)]
                    ok=all(len(x) in (0,len(per)) for x in (p,q)); kol[ok]+=1
            if P==0: break
            P=(P-1)&A
    return dict(kol)
for l in range(2,11): print('лемма 9, l',l,lemma9(l))
# 7а без дыр: любое d, для которого 34 шага помещаются (34d<=4k)
for k in (587,588,700,1000,3000,20000):
    hud=min((float(k-Q(9,2)-((1 if d==2 else 2)*(m(d,k)+8)+2*(d-1)+16+18+2*(d>2)+d)),d) for d in range(2,4*k//34+1)); print('7а: k',k,'наименьший запас по всем d до',4*k//34,hud)
n4=n5=0; mn=9
for fn in sys.argv[1:]:
    for s in open(fn):
        if '?' in s: continue
        _,A,B=s.split()[:3]; n=len(A); k=(n-1)//4; E=[i for i in range(n) if A[i]=='.']; F=[i for i in range(n) if B[i]=='.']
        for X,Y in ((E,F),(F,E)):
            a,b,c,t=X[0],X[-1],Y[0],Y[-1]; W,H=b-a,t-c; mm=min(W,H)
            for S in ([x-a for x in X],[b-x for x in X]):
                r=sum(x<=mm for x in S); assert 2*r>=k-3; mn=min(mn,2*r/(k-3)); n4+=1
                if W>H: assert sum(x<W-H for x in S)<=6; n5+=1
if n4: print('теоремы 4, 5 на списках: сторон',n4,', из них W>H',n5,', наименьшее отношение к границе %.2f'%mn)

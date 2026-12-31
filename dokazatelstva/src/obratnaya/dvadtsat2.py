"""Своя проверка числа 22: на сколько мест U и V отличаются от двух отрезков длины 2k (наборы без ? в столбцах и строках, равномерные по модулям 2 и 3)."""
import sys
from collections import Counter
def ln(f):
    for l in open(f):
        if l[0]=='L': yield l.split()[1:5]
def bal(z,m,r):   # разброс классов: занятые точно и с учётом ? в лучшую сторону
    c=[0]*m;q=[0]*m
    for i,ch in enumerate(z):
        if ch=='#': c[i%m]+=1
        elif ch=='?': q[i%m]+=1
    return max(c)-min(a+b for a,b in zip(c,q))<=r
def dist(z,k):   # наименьшее |U отличие I| по отрезкам I длины 2k; ? не считаются ни за что
    n=len(z); P=[0]
    N=[0]
    for ch in z: P.append(P[-1]+(ch=='#')); N.append(N[-1]+(ch=='.'))
    return min(P[n]-(P[i+2*k]-P[i])+(N[i+2*k]-N[i]) for i in range(n-2*k+1))
for f in sys.argv[1:]:
    al=pr=0; g={'с балансом':Counter(),'без модуля 3':Counter()}; prim={}
    for x,y,d,s in ln(f):
        al+=1; k=(len(x)-1)//4
        if '?' in x or '?' in y: pr+=1; continue
        inv=lambda z:z.translate(str.maketrans('.#','#.'))
        if not all(bal(inv(z),2,4) for z in (x,y)) or not all(bal(z,2,4) for z in (d,s)): continue
        t=dist(s,k)+dist(d,k); g['без модуля 3'][t]+=1
        if all(bal(inv(z),3,4) for z in (x,y)) and all(bal(z,3,4) for z in (d,s)):
            g['с балансом'][t]+=1
            if t>=prim.get('t',-1): prim={'t':t,'n':(x,y,d,s)}
    print(f.split('/')[-1],'наборов',al,'пропущено из-за ?',pr,'; '.join(f'{a}: {sum(c.values())}, наибольшее {max(c) if c else None}' for a,c in g.items())); print('   худший:',*prim.get('n',()))

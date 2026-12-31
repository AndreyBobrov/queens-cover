"""okno.md: лемма о двух строках и теорема о чистом окне на настоящих наборах и на случайных накрытиях. python3 okno.py СЕКУНД [файл набора]"""
import os,sys,random,time
D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(D,'..','stroenie')); A=sys.argv; sys.argv=['x']
from stroenie import nabory,mnozh
srok=float(A[1]); rn=random.Random(5); st={}
def ch(n,ok): s=st.setdefault(n,[0,0]); s[0]+=1; s[1]+=not ok
def prov(E,F,U,V):
    a,b=min(E),max(E); X=range(a,b+1); f=sorted(F)
    v=lambda y,x:(y-x) in V
    u=lambda y,x:(y+x) in U
    r={y:{x:v(y,x)+u(y,x)-(x in E) for x in X} for y in f}
    for i,y in enumerate(f):
        for z in f[i+1:i+7]:
            t=z-y; ph=lambda x:v(y,x)-u(z,x)
            for x in range(a+t,b+1): ch('лемма 1: разность сдвигов',ph(x)-ph(x-t)==r[y][x]-r[z][x]); ch('X лемма 1 без верхней строки',ph(x)-ph(x-t)==r[y][x])
            for x in range(a,b+1-t):
                if ph(x)==-1:
                    q=x+t
                    while q<=b and r[y][q]==0: ch('следствие: цепочка сумм',u(y,q)); q+=t
            if y+2*t in F:
                R=[y,y+t,y+2*t]; x=a
                while x<=b:
                    e=x
                    while e<=b and not any(r[q][e] for q in R): e+=1
                    if e-x>=3*t:
                        for q in range(x,e):
                            if q+2*t<e: ch('теорема: период 2t',v(y,q+2*t)==v(y,q) and u(y,q+2*t)==u(y,q))
                            if q+t<e: ch('теорема: класс столбцов весь свободен или весь занят',(q in E)==(q+t in E)); ch('X период t у разностей',v(y,q+t)==v(y,q))
                    x=e+1
t0=time.time()
if len(A)>2:
    N=[q for q in nabory(A[2]) if '?' not in q[0]+q[1]]; rn.shuffle(N)
    for q in N:
        if time.time()-t0>srok: break
        prov(*mnozh(q))
else:
    while time.time()-t0<srok:
        w,h=rn.randint(8,60),rn.randint(4,12); m=rn.choice((1,1,2,3,4,5)); s=rn.randrange(m); de=rn.choice((1,1,.9))
        E={x for x in range(w+1) if (x%m in (0,s) or rn.random()<.03) and rn.random()<de}|{0,w}; F={y for y in range(h+1) if (y%m in (0,s) or rn.random()<.03) and rn.random()<de}|{0,h}
        U,V=set(),set(); C=[(x,y) for x in E for y in F]; rn.shuffle(C); c=rn.uniform(-w/4,w); z=rn.random()
        for x,y in C:
            if x+y in U or y-x in V: continue
            su=((x+y)%m==s and s) if z<.6 and m>1 else x>c
            (U.add(x+y) if su else V.add(y-x))
        prov(E,F,U,V)
for n,(z,b) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}')

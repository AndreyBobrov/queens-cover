"""Проверка лемм porog80.md на случайных накрытиях и на списках досок. python3 proverka.py зерно секунды [файл списка]
Строки с X это нарочно испорченные варианты: у них нарушения обязаны находиться."""
import random,sys,time
from math import gcd
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,-10**9]); s[0]+=1; s[1]+=l>r+1e-9; s[2]=max(s[2],l-r)
def polov(E,F,U,V):
    a,b,c,t=min(E),max(E),min(F),max(F); g=len(U)+len(V)+2-len(E)-len(F)
    v=sum(1 for d in V if d<c-a); w=sum(1 for d in V if d<t-b)
    ch('лемма 2: две стороны',v+w,len(V)+g-1); ch('X лемма 2: две стороны, -1',v+w,len(V)+g-2)
    if b-a<=t-c: ch('лемма 2, не шире',2*v,len(V)+g-1); ch('X лемма 2, не шире, -1',2*v,len(V)+g-2)
    else: ch('лемма 2, шире',2*v,len(V)+len(E)-len(F)+2*g-2); ch('X лемма 2, шире, -1',2*v,len(V)+len(E)-len(F)+2*g-3)
def prov(E,F,U,V):
    if any(x+y not in U and y-x not in V for x in E for y in F): st.setdefault('не накрытие, пропущено',[0,0,0])[0]+=1; return
    polov(E,F,U,V); a,b=min(E),max(E); f=sorted(F)
    if a==b or len(f)<2: return
    r=lambda x,y:(x+y in U)+(y-x in V)-(x in E and y in F)
    # лемма 4: концы и плохие классы, верхняя строка пары может быть и последней
    for _ in range(3):
        p,q=sorted(rn.sample(range(len(f)),2)); y,z=f[p],f[q]; d=z-y
        G=lambda x:(x+z in U)-(y-x in V)
        R1=sum(r(x,y) for x in range(a,b+1)); R2=sum(r(x,z) for x in range(a,b+1)); L=sum(r(a,h)+r(b,h) for h in range(y+1,z))
        kon=pl=0
        for x0 in range(a,min(b,a+d-1)+1):
            kl=list(range(x0,b+1,d)); w=[G(x0-d)]+[G(x) for x in kl]; kon+=(w[0]!=0)+(w[-1]!=0); pl+=any(w)
        ch('лемма 4: концы',kon,2*(q-p)+L); ch('X лемма 4: концы, -1',kon,2*(q-p)+L-1)
        ch('лемма 4: плохие классы, вдвое',2*pl,2*(q-p)+L+R1+R2); ch('X то же без R верхней строки',2*pl,2*(q-p)+L+R1)
    # лемма 10: половина класса при любой опоре левее
    for _ in range(3):
        d=rn.randint(1,6); p=rn.randrange(len(f)); y=f[p]; B=[h for h in f if h>=y]
        kl={}
        for M,n in ((E,'A'),(B,'B'),(U,'S'),(V,'D')):
            for x in M: kl.setdefault((n,x%d),[]).append(x)
        s=lambda n,i:len(kl.get((n,i%d),[]))
        for i in range(d):
            ro=rn.randrange(d)
            if not s('A',ro): continue
            m=min(kl['A',ro]); u=sum(1 for v in V if (y-v)%d==i and y-v>m); l=(y-i)%d; j=ro+l
            if not s('B',j): ch('лемма 10, пустой класс строк',u,s('D',l)); continue
            N=rn.uniform(0,8); dl,sl,x,yy=s('D',l)-N,s('S',ro+j)-N,s('A',ro)-N,s('B',j)-N; po=lambda t:max(0,t)
            ch('лемма 10',u-N/2,1+1.5*po(dl)+po(sl)+po(-x)/2+1.5*po(-yy)); ch('X лемма 10, без 1',u-N/2,1.5*po(dl)+po(sl)+po(-x)/2+1.5*po(-yy)-.5)
def konech():
    # лемма 6: квадрат на Z/m
    m=rn.randint(2,14); F=[rn.random()<.4 for _ in range(m)]; v=[rn.uniform(0,2) for _ in range(m)]
    p=sum(F)/m; c=sum(v)/m; q=p*(1-p)
    if q==0: return
    t=max(abs(sum(v[(w+2*y)%m]-c for y in range(m))) for w in range(m))/m; W=sum((x-c)**2 for x in v)/m
    fi=[x-p for x in F]; s=sum((v[(x+y)%m]-c)*fi[x]*fi[y] for x in range(m) for y in range(m)); la=.7
    prav=m*m*q*((1+2*la*la*W+2*la*t)/(4*la))
    ch('лемма 6: квадрат',s,prav); ch('X лемма 6 без чётности',s,m*m*q*.45*(1+2*la*la*W)/(4*la))
def sluch():
    w,h=rn.randint(0,34),rn.randint(0,34); pl=rn.choice((1,.7,.4)); E={x for x in range(w+1) if rn.random()<pl}|{0,w}; F={y for y in range(h+1) if rn.random()<rn.choice((1,.7,.4))}|{0,h}
    U,V=set(),set(); C=[(x,y) for x in E for y in F]; rn.shuffle(C); c=rn.uniform(0,w+h)
    for x,y in C:
        if x+y in U or y-x in V: continue
        (U.add(x+y) if (x+y>c)!=(rn.random()<.2) else V.add(y-x))
    if rn.random()<.3: V|={rn.randint(-w-3,h+3) for _ in range(3)}
    return E,F,U,V
t0=time.time()
if len(sys.argv)>3:
    for s in open(sys.argv[3]):
        if time.time()-t0>srok: break
        z=s.split()
        if len(z)<5 or '?' in ''.join(z[1:5]): continue
        n=len(z[1]) # '.' свободная линия, '#' занятая; поле 4 суммы x+y, поле 3 разности: место i это y-x = n-1-i
        prov({i for i,x in enumerate(z[1]) if x=='.'},{i for i,x in enumerate(z[2]) if x=='.'},{i for i,x in enumerate(z[4]) if x=='#'},{n-1-i for i,x in enumerate(z[3]) if x=='#'})
else:
    while time.time()-t0<srok: prov(*sluch()); konech()
for n,(z,b,d) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}, ближе всего {d:.3g}')

"""Потери строки: R_p <= L_c + 2p + (потери столбцов a, b на строках выше нижней до f_p). Потери четырёх сторон, углы дважды, не больше 2g."""
import os,sys,random,time
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','stroenie')); A=sys.argv; sys.argv=['x']
from stroenie import nabory,mnozh
rn=random.Random(int(A[1])); srok=float(A[2]); st={}
def ch(n,l,r): s=st.setdefault(n,[0,0,-10**9]); s[0]+=1; s[1]+=l>r; s[2]=max(s[2],l-r)
def prov(E,F,U,V):
    a,b,c,t=min(E),max(E),min(F),max(F)
    if a>=b or c>=t: return
    R=lambda y:sum((x+y in U)+(y-x in V)-(x in E) for x in range(a,b+1)); C=lambda x,y0,y1:sum((x+y in U)+(y-x in V)-(y in F) for y in range(y0,y1+1))
    g=len(U)+len(V)+2-len(E)-len(F); f=sorted(F); L=R(c)
    ch('четыре стороны, углы дважды <= 2g',L+R(t)+C(a,c,t)+C(b,c,t),2*g); ch('X то же <= 2g-1',L+R(t)+C(a,c,t)+C(b,c,t),2*g-1)
    for p,y in enumerate(f[1:12],1):
        r=R(y); ch('строка p',r,L+2*p+C(a,c+1,y)+C(b,c+1,y)); ch('X строка p, минус 1',r,L+2*p-1+C(a,c+1,y)+C(b,c+1,y))
t0=time.time()
if len(A)>3:
    N=[q for q in nabory(A[3]) if '?' not in q[0]+q[1]]; rn.shuffle(N)
    for q in N:
        if time.time()-t0>srok: break
        prov(*mnozh(q))
else:
    while time.time()-t0<srok:
        w,h=rn.randint(3,40),rn.randint(3,40); E={x for x in range(w+1) if rn.random()<rn.choice((1,.7,.4))}|{0,w}; F={y for y in range(h+1) if rn.random()<rn.choice((1,.7,.4))}|{0,h}
        U,V=set(),set(); C_=[(x,y) for x in E for y in F]; rn.shuffle(C_); c=rn.uniform(0,w+h)
        for x,y in C_:
            if x+y in U or y-x in V: continue
            (U.add(x+y) if (x+y>c)!=(rn.random()<.2) else V.add(y-x))
        prov(E,F,U,V)
for n,(z,b,d) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}, ближе всего {d}')

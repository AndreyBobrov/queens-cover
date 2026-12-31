"""pochti.md: согласование четырёх краёв на случайных накрытиях и на списках. python3 pochti.py зерно секунд [файл списка]
Куски J, K определены как в splosh.md (лемма 3) через хорошие прямые; сплошность краёв не требуется. m середина куска, Δ разность между чётностями.
1: |Δ(m_J+m_K)| <= 2|E0-E1| + 2 + (потери строк c и t) + (лишние);  2: |Δ(m_J-m_K)| <= 2|F0-F1| + 2 + (потери столбцов a и b) + (лишние).
3: дыра строки y в крайнем куске (y-a в K и y+b в J) стоит потери на обоих столбцах."""
import os,random,sys,time
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); st={}
def ch(n,l,r,inf=None):
    s=st.setdefault(n,[0,0,-10**9]); s[0]+=1; s[2]=max(s[2],l-r)
    if l>r:
        s[1]+=1
        if n[0]!='X' and s[1]<3: print('НАРУШЕНИЕ',n,l,r,inf)
def kuski(U,l,p,q,r):   # наименьшее и наибольшее хорошее в каждой чётности; лишние
    ho={0:[],1:[]}; L=0
    for u in U:
        ok=l<=u<=r and all(w in U for w in range(u,q+1,2)) and all(w in U for w in range(u,p-1,-2))
        if ok: ho[u%2].append(u)
        else: L+=1
    return None if not ho[0] or not ho[1] else ({i:min(ho[i]) for i in ho},{i:max(ho[i]) for i in ho},L)
def prov(E,F,U,V):
    if max(F)-min(F)>max(E)-min(E): E,F,V=F,E,{-v for v in V}
    a,b,c,t=min(E),max(E),min(F),max(F)
    if a>=b or c>=t: return
    J=kuski(U,a+c,a+t,b+c,b+t); K=kuski(V,c-b,t-b,c-a,t-a)
    if not J or not K: return
    R=lambda y:sum((x+y in U)+(y-x in V)-(x in E) for x in range(a,b+1)); C=lambda x:sum((x+y in U)+(y-x in V)-(y in F) for y in range(c,t+1))
    mJ=[(J[0][i]+J[1][i])/2 for i in (0,1)]; mK=[(K[0][i]+K[1][i])/2 for i in (0,1)]; L=J[2]+K[2]
    e=abs(sum(1 for x in E if x%2==0)-sum(1 for x in E if x%2)); f=abs(sum(1 for y in F if y%2==0)-sum(1 for y in F if y%2)); rs=R(c)+R(t); cs=C(a)+C(b)
    A=abs(mJ[0]+mK[0]-mJ[1]-mK[1]); B=abs(mJ[0]-mK[0]-mJ[1]+mK[1])
    ch('1 сумма середин',A,2*e+2+rs+L,(E,F,U,V)); ch('2 разность середин',B,2*f+2+cs+L,(E,F,U,V)); ch('X 1 без чётности столбцов',A,2+rs+L); ch('X 1 без потерь и лишних',A,2*e+2); ch('X 2 без чётности строк',B,2+cs+L); ch('X 2 без потерь и лишних',B,2*f+2)
    ch('итог: сдвиг J',abs(mJ[0]-mJ[1]),e+f+2+(rs+cs)/2+L)
    for y in range(c+1,t):
        if y in F: continue
        kA=K[0][(y-a)%2]<=y-a<=K[1][(y-a)%2]; jB=J[0][(y+b)%2]<=y+b<=J[1][(y+b)%2]
        if kA and jB: ch('3 дыра стоит двух потерь',2,(a+y in U)+(y-a in V)+(b+y in U)+(y-b in V))
t0=time.time()
if len(sys.argv)>3:
    sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','stroenie')); f=sys.argv[3]; sys.argv=['x']
    from stroenie import nabory,mnozh
    N=[q for q in nabory(f) if '?' not in q[0]+q[1]]; rn.shuffle(N)
    for q in N:
        if time.time()-t0>srok: break
        prov(*mnozh(q))
while len(sys.argv)<=3 and len(sys.argv)>1 and time.time()-t0<srok:
    w=rn.randint(4,24); h=rn.randint(3,w); u=rn.random()
    E={0,w}|{x for x in range(w+1) if rn.random()<(1 if u<.3 else .85 if u<.6 else .5)}
    if u>.75: g1=rn.randint(0,w//2); g2=rn.randint(w//2,w); E={0,w}|{x for x in range(w+1) if x<=g1 or x>=g2}
    if u>.9: E={x for x in E if x%2==0 or 3<x<w-3}|{0,w}
    F={0,h}|{y for y in range(h+1) if rn.random()<rn.choice((1,.9,.5))}
    U,V=set(),set(); C=[(x,y) for x in E for y in F]; rn.shuffle(C); cut=[rn.uniform(0,w) for _ in (0,1)]; q=rn.choice((0,0,.02,.1))
    m=[(w+h)/2+rn.uniform(-3,3) for _ in (0,1)]; k=[(h-w)/2+rn.uniform(-3,3) for _ in (0,1)]; pol=[rn.uniform(.3,.7)*(w+h) for _ in (0,1)]
    if rn.random()<.7: U={s for s in range(w+h+1) if abs(s-m[s%2])<=pol[s%2]/2}; V={d for d in range(-w,h+1) if abs(d-k[d%2])<=(w+h-pol[d%2])/2}
    for x,y in C:
        if x+y in U or y-x in V: continue
        z=(x>cut[(x+y)%2])!=(rn.random()<q); U.add(x+y) if z else V.add(y-x)
    for S in rn.sample((U,V),2):
        for z in sorted(S,key=lambda _:rn.random()):
            S.discard(z)
            if not all(x+y in U or y-x in V for x in E for y in F if x+y==z or y-x==z): S.add(z)
    prov(E,F,U,V)
for n,(z,b_,d) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b_}, ближе всего {d:g}')

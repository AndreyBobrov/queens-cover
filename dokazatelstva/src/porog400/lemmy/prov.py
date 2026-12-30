"""Потери строки f_b и число плохих классов (лемма A1) с вычетом потерь противоположной стороны. python3 prov.py зерно"""
import random,sys,time
rn=random.Random(int(sys.argv[1])); t0=time.time(); st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,-99]); s[0]+=1; s[1]+=l>r; s[2]=max(s[2],l-r)
while time.time()-t0<28:
    R=rn.choice([3,5,8,12]); 
    def mk(lo):
        t=rn.random()
        if t<.4: return set(range(rn.randint(lo,9)))
        if t<.7: return set(range(0,2*rn.randint(lo,8),2))|({rn.randint(-3,18)} if rn.random()<.5 else set())
        return set(rn.sample(range(-R,R+1),rn.randint(lo,min(9,2*R))))
    E,F=mk(2),mk(3)
    if len(E)<2 or len(F)<3: continue
    U=set();V=set(); C=[(x,y) for x in E for y in F]; rn.shuffle(C); pr=rn.choice([.5,rn.random()])
    for x,y in C:
        if x+y in U or y-x in V: continue
        U.add(x+y) if rn.random()<pr else V.add(y-x)
    for S in (U,V):
        for z in list(S):
            S.discard(z)
            if not all(x+y in U or y-x in V for x,y in C): S.add(z)
    for _ in range(rn.choice([0,0,1,2])): (U if rn.random()<.5 else V).add(rn.randint(-2*R,2*R))
    e1,e2=min(E),max(E); f=sorted(F); g=len(U)+len(V)+2-len(E)-len(F); X=range(e1,e2+1)
    r=lambda y:sum((x+y in U)+(y-x in V)-(x in E) for x in X)
    T=r(f[-1])
    if T<r(f[0]) and rn.random()<.7:   # чаще смотрим случаи, где сверху потерь не меньше
        f=[-y for y in reversed(f)]; U,V={-d for d in V},{-s for s in U}; T=r(f[-1])
    m=len(f)
    for b in range(1,m-1):
        ch('R_b',r(f[b]),2*(g+b)-T); ch('X R_b на 1 сильнее',r(f[b]),2*(g+b)-T-1)
        for a in range(b):
            d=f[b]-f[a]; G=lambda x:(x+f[b] in U)-(f[a]-x in V)
            bad=len({x%d for x in X if G(x) or G(x-d)})
            ch('A1',bad,2*(g+b)-T); ch('X A1 на 1 сильнее',bad,2*(g+b)-T-1)
for n,v in st.items(): print(n,'случаев',v[0],'нарушений',v[1],'ближе всего',v[2])

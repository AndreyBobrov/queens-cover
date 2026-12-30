"""Теорема T3, точечная часть: три строки подряд f, f+1, f+2; w(x)=a(x+2)-a(x). python3 t3.py зерно (30 секунд)"""
import random,sys,time
rn=random.Random(int(sys.argv[1])); t0=time.time(); st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,-99]); s[0]+=1; s[1]+=l>r; s[2]=max(s[2],l-r)
while time.time()-t0<30:
    t=rn.random(); K=rn.randint(3,16)
    E=set(range(K)) if t<.3 else set(range(0,2*K,2)) if t<.45 else set(rn.sample(range(26),rn.randint(2,14)))
    low=[-y for y in rn.sample(range(1,8),rn.randint(0,3))]; hi=rn.sample(range(3,24),rn.randint(1,8)); F=set(low)|{0,1,2}|set(hi)
    U=set();V=set(); C=[(x,y) for x in E for y in F]; rn.shuffle(C); pr=rn.choice([.5,rn.random()])
    if rn.random()<.5: C.sort(key=lambda c:(c[0]*rn.choice([1,1,-1]),c[1]))
    for x,y in C:
        if x+y in U or y-x in V: continue
        U.add(x+y) if rn.random()<pr else V.add(y-x)
    for S in (U,V):
        for z in list(S):
            S.discard(z)
            if not all(x+y in U or y-x in V for x,y in C): S.add(z)
    a1,a2=min(E),max(E); f=sorted(F); X=range(a1,a2+1); r=lambda y:sum((x+y in U)+(y-x in V)-(x in E) for x in X)
    R0,R1,R2=r(0),r(1),r(2); XX=R0+2*R1+R2; a=lambda x:(x in U); w=[x for x in X if a(x+2)!=a(x)]
    ch('мест w<>0 <= 2(X+1), как в отчёте',len(w),2*(XX+1)); ch('мест w<>0 <= X+2 (вдвое меньше)',len(w),XX+2); ch('X испорчено: X+1',len(w),XX+1)
    for q in f:
        if q<=2 or q==f[-1]: continue
        for s in (0,1):
            d=q-s
            if d%2 or d>a2-a1: continue
            bad=[x for x in X if x+1+d-2+(s) <= a2 and a(x+s+d)!=a(x+s)]
            ch('нарушений за шаг d <= d(X+2)/2',len(bad),d*(XX+2)/2)
            G=lambda x:(x+q in U)-(s-x in V); left=[x for x in E if x+s+d-1<=a2 and x not in set(bad) and G(x)==0]
            ch('столбцов A с G=0 вне нарушений <= потерь строки',len(left),r(s)); ch('X испорчено: <= потерь-1',len(left),r(s)-1)
for n,v in st.items(): print(n,'| случаев',v[0],'нарушений',v[1],'ближе всего',v[2])

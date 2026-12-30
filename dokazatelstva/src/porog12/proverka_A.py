# независимая проверка лемм A1, A2 (Gemini): случайные наборы из списков и случайные накрытия, не похожие на настоящие
import sys,random
def ceil(a,b): return -(-a//b)
def prov(E,F,U,V,st):
    E=sorted(E);F=sorted(F);U=set(U);V=set(V)
    if len(E)<2 or len(F)<4: return
    assert all(x+y in U or y-x in V for x in E for y in F)
    g=len(U)+len(V)+2-len(E)-len(F); L=E[-1]-E[0]+1; R=range(E[0],E[-1]+1); Es=set(E)
    N=min(len(F)-1,8); Y={}
    for a in range(N):
        for b in range(a+1,N):
            D=F[b]-F[a]; bad={x for x in R if ((x+F[b]) in U)!=((F[a]-x) in V) or ((x+F[a]) in U)!=((F[b]-x) in V)}
            gr=2*(g+b)*ceil(L,D); assert len(bad)<=gr,('A1',g,a,b,len(bad),gr); Y[a,b]=gr; st[0]+=1; st[2]=max(st[2],len(bad)/gr if gr else 0)
    for a in range(N):
        for b in range(a+1,N):
            for c in range(b+1,N):
                t=2*(g+a)+Y[a,b]+2*(g+c)*ceil(L,F[c]-F[a])+2*(g+c)*ceil(L,F[c]-F[b]); assert len(E)<=t,('A2',g,a,b,c,len(E),t); st[1]+=1; st[3]=max(st[3],len(E)/t)
def stor(E,F,U,V):
    for t in (0,1):
        for s in (0,1):
            e,f,u,v=(F,E,U,{-z for z in V}) if t else (E,F,U,V)
            if s: f,u,v={-y for y in f},{-z for z in v},{-z for z in u}
            yield e,f,u,v
rn=random.Random(int(sys.argv[1])); st=[0,0,0,0]
if sys.argv[2]=='sl':  # случайные E,F с пустыми краями; жадное накрытие, малый запас ищем случайными попытками
    zap={}
    for _ in range(6000):
        n=rn.choice((8,12,20,30)); st0=rn.random()
        E={x for x in range(n) if rn.random()<rn.choice((.3,.6,1))}|{0,n-1}; h=rn.choice((1,2,3,5,9)); F={0,h}|{h+rn.choice((1,2,4,7))+i for i in range(rn.randint(2,n)) if rn.random()<.8}
        if len(F)<4: continue
        U=set();V=set(); C=[(x,y) for x in E for y in F]; rn.shuffle(C)
        kr=lambda c:-(c[0] in(min(E),max(E)))-(c[1] in(min(F),max(F)))
        C.sort(key=kr)
        for x,y in C:
            if x+y in U or y-x in V: continue
            cu=sum((x+y-b) in E and (x+y-b) not in () for b in F); cv=sum((b-(y-x)) in E for b in F)
            if cu+rn.random()>cv+rn.random(): U.add(x+y)
            else: V.add(y-x)
        for q in stor(E,F,U,V): prov(*q,st)
        g=len(U)+len(V)+2-len(E)-len(F); zap[min(g,9)]=zap.get(min(g,9),0)+1
    print('случайные накрытия, запас:',sorted(zap.items()))
else:
    d=float(sys.argv[3])
    for l in open(sys.argv[2]):
        if l[0]!='L' or rn.random()>d: continue
        x,y,dd,s=l.split()[1:5]; h=(len(x)-1)//2
        E={i-h for i,c in enumerate(x) if c=='.'};F={i-h for i,c in enumerate(y) if c=='.'};U={i-2*h for i,c in enumerate(s) if c=='#'};V={2*h-i for i,c in enumerate(dd) if c=='#'}
        for q in stor(E,F,U,V): prov(*q,st)
print(sys.argv[2],'пар',st[0],'троек',st[1],'нарушений нет; доля оценки A1 %.3f A2 %.3f'%(st[2],st[3]),flush=True)

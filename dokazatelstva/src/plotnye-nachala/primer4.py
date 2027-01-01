# Явный путь наименьшей цены: лево (9 занятых) -> бесплатные циклы, вместе дающие все 2m видов -> право (9 занятых). Потом проверка по определению, без графа.
# python3 primer4.py m повторов y1 y2 ...
import sys,heapq,itertools
m,pov=int(sys.argv[1]),int(sys.argv[2]); ys=list(map(int,sys.argv[3:])); Y=max(ys); K=1<<Y; NS=K*K*m
def shagi(s):
    e=s%m; s//=m; b=s%K; a=s//K; r=b&1; o=[]
    for q in (0,1):
        for rn in (0,1):
            R=lambda j: rn if j==Y else b>>j&1
            mog=q+r>=1 and all((a>>(y-1)&1)+R(y)>=1 for y in ys)
            to=((((a<<1)|q)%K)*K+((b>>1)|(rn<<(Y-1))))*m+(e+1)%m
            if mog: o.append((to,q+r-1,q,r,1))
            o.append((to,q+r,q,r,0))
    return o
G=[shagi(s) for s in range(NS)]
# бесплатные циклы: кратчайший возврат в s
cyk={}
for s in range(NS):
    pr={}; oc=[s]; nash=None
    for u in oc:
        for i,(t,c,q,r,e) in enumerate(G[u]):
            if c: continue
            if t==s: nash=(u,i); break
            if t not in pr: pr[t]=(u,i); oc.append(t)
        if nash: break
    if not nash: continue
    p=[nash]
    while p[-1][0]!=s: p.append(pr[p[-1][0]])
    p.reverse(); v=frozenset([(0,u%m) for u,i in p if G[u][i][2]]+[(1,u%m) for u,i in p if G[u][i][3]]); key=frozenset(u for u,i in p)
    if key not in cyk: cyk[key]=(s,p,v)
C=list(cyk.values()); print('бесплатных циклов',len(C),'длины',sorted({len(p) for s,p,v in C}))
def dij(st,zan=0,cel=0): # из множества начал; zan: сколько занятых надо увидеть
    d={(s,0):0 for s in st}; pr={}; Q=[(0,s,0) for s in st]; heapq.heapify(Q)
    while Q:
        w,s,z=heapq.heappop(Q)
        if w>d[s,z]: continue
        for i,(t,c,q,r,e) in enumerate(G[s]):
            if w+c>5: continue
            k=(t,min(zan,z+1-e))
            if w+c<d.get(k,99): d[k]=w+c; pr[k]=((s,z),i); heapq.heappush(Q,(w+c,*k))
    return d,pr
def put(pr,k):
    o=[]
    while k in pr: k,i=pr[k]; o.append((k[0],i))
    return o[::-1]
vse=2*m; H=9
dl,pl=dij(range(NS),H)
V=[c for c in C if c[2]]; best=(99,)
D=[]
for s,p,v in V:
    d,pr=dij([s]); d2,pr2=dij([s],H); r=min(((w,k) for k,w in d2.items() if k[1]==H),default=(99,None)); D.append((d,pr,r,pr2))
for n in (1,2,3,4):
    import functools
    cand=[i for i in range(len(V))]
    def rec(ch,w,v):
        global best
        if len(v)==vse:
            z=w+D[ch[-1]][2][0]
            if z<best[0]: best=(z,ch)
            return
        if len(ch)==n: return
        for j in cand:
            if ch and V[j][2]<=v: continue
            w2=dl.get((V[j][0],H),99) if not ch else w+min(D[ch[-1]][0].get((V[j][0],0),99),99)
            if w2<best[0] and w2<=4: rec(ch+[j],w2,v|V[j][2])
    rec([],0,frozenset())
print('наименьшая цена по циклам',best[0],'циклов',len(best[1]) if len(best)>1 else 0)
if best[0]<99:
    z,ch=best; P=put(pl,(V[ch[0]][0],H))
    for a,i in enumerate(ch):
        P+=V[i][1]*(pov*max(1,m//len(V[i][1])))
        P+=put(D[i][1],(V[ch[a+1]][0],0)) if a+1<len(ch) else put(D[i][3],D[i][2][1])
    q={};r={};e={}; s0=P[0][0]; b=s0//m%K; a=s0//m//K; x0=s0%m
    for j in range(1,Y+1): q[-j]=a>>(j-1)&1
    for j in range(Y): r[j]=b>>j&1
    for x,(u,i) in enumerate(P): t,c,qq,rr,ee=G[u][i]; q[x]=qq; e[x]=ee; r[x+Y]=(t//m%K)>>(Y-1)&1
    N=len(P); pot=0
    for x in range(N):
        pot+=q[x]+r[x]-e[x]; assert not e[x] or (q[x]+r[x]>=1 and all(q[x-y]+r[x+y]>=1 for y in ys)),x
    zan=[x for x in range(N) if not e[x]]; L,Rr=zan[H-1],zan[-H]
    cnt=[sum(1 for x in range(L+1,Rr) if (x+x0)%m==c and z[x]) for z in (q,r) for c in range(m)]
    sl=''.join('#' if q[x]and r[x] else 'D' if q[x] else 'P' if r[x] else '.' for x in range(N)); sl2=''.join(c if e[x] else c.lower() if c!='.' else '.' for x,c in enumerate(sl))
    print('длина',N,'потерь по определению',pot,'; занятых слева и справа',sum(x<=L for x in zan),sum(x>=Rr for x in zan),'; каждый вид в середине не меньше',min(cnt)); print(sl2 if N<260 else sl2[:120]+' ... '+sl2[-120:])

"""General solver for boards n=4k+1: centre queen + a knot of 4, 6 or 8 queens from the catalogue + symmetric pairs.
usage: reshatel.py n_lo n_hi seconds workers seed [tries]      or  reshatel.py n,n,... - seconds workers seed [tries]
Knots are ranked by the estimated number of completions; the best knot of each quadruple is tried first."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from nabory import req
from katalog import knots
from poisk import covers
from obzor import second, name
def instance(k,o,Q):
    d={abs(y-x) for x,y in Q}; s=[y+x for x,y in Q]; paired={abs(z) for z in s if s.count(z)==1 and s.count(-z)==1}
    V=req(o[2],o[3]); need=len(Q)//2-2                       # the knot also supplies m-2 pairs of required sums
    return [u for u in req(o[0],o[1]) if u not in d],V,sorted(paired&set(V)),need
def build_instance(k,o,q4,Q):
    U,V,_,_=instance(k,o,Q); rest=[y+x for x,y in Q]
    for z in q4: rest.remove(z)
    V=[v for v in V if v not in {abs(z) for z in rest}]
    return U,V,[abs(x) for x,_ in Q if x>0]+[abs(y) for _,y in Q if y>0]
def flips(Q):
    """The core falls into groups of queens that share no opposite rows, columns, differences or sums. Transposing a group keeps its diagonals and the magnitudes it uses, so a solution
    for the pairs stays valid, but rows and columns change places. -> all versions of the core that keep every row and column single"""
    n=len(Q); g=list(range(n))
    def top(i):
        while g[i]!=i: i=g[i]
        return i
    zero=[i for i,(x,y) in enumerate(Q) if 0 in (x,y,y-x,x+y)]
    for i in zero[1:]: g[top(i)]=top(zero[0])
    for i in range(n):
        for j in range(i):
            (a,b),(c,d)=Q[i],Q[j]
            if a==-c or b==-d or b-a==c-d or a+b==-c-d: g[top(i)]=top(j)
    P=sorted({top(i) for i in range(n)}); out=[]
    for m in range(1<<max(0,len(P)-1)):
        R=[(y,x) if m>>P.index(top(i))&1 else (x,y) for i,(x,y) in enumerate(Q)]
        if len({x for x,_ in R})==n==len({y for _,y in R}): out.append(R)
    return out or [list(Q)]
def place(k,Q,pairs):
    """the queens for a solution of the pairs, with some version of the core; None if no version fits"""
    for R in flips(Q):
        q=place1(k,R,pairs)
        if q: return q
    return None
def place1(k,Q,pairs):
    """Orient the pairs so that every magnitude is a column once and a row once; None if the paths do not fit."""
    nx={m:1 for m in range(1,k+1)}; ny=dict(nx); adj={}
    for x,y in Q:
        if x>0: nx[x]-=1
        if y>0: ny[y]-=1
    for i,(u,v) in enumerate(pairs):
        for m in ((u+v)//2,abs(u-v)//2): adj.setdefault(m,[]).append(i)
    used=[False]*len(pairs); q=([] if any(x==0 for x,_ in Q) else [(0,0)])+list(Q)       # a core with a queen in column 0 leaves the centre empty
    for m in sorted(adj,key=lambda m:(not(nx[m] and not ny[m]),m)):
        while nx[m]:
            i=next((i for i in adj[m] if not used[i]),None)
            if i is None: return None
            used[i]=True; u,v=pairs[i]; a,b=(u+v)//2,abs(u-v)//2; y=b if m==a else a
            if not ny[y]: return None
            nx[m]-=1; ny[y]-=1; x=next(x for x in (m,-m) if abs(y-x)==u and abs(y+x)==v); q+=[(x,y),(-x,-y)]; m=y
    return [(2*x+2*k,2*y+2*k) for x,y in q] if all(used) else None
def candidates(n,ms=(2,3,4),w=1,cap=1500):
    k=(n-1)//4; C=[]
    for m in ms:
        for o,q4,e,Q in knots(n,m,w,limit=60 if m==4 else 200)[1]:
            U,V,A=build_instance(k,o,q4,Q)
            if len(U)==len(V)==k-m: C.append((o,q4,Q,U,V,A))
    C=C[:cap]
    if not C: return []
    line=lambda c:f"{k} {len(c[3])} {' '.join(map(str,c[3]))} {len(c[4])} {' '.join(map(str,c[4]))} {len(c[5])} {' '.join(map(str,c[5]))}"
    r=subprocess.run([B+'/ocenka'],input='\n'.join(f'{i} {line(c)}' for i,c in enumerate(C)),capture_output=True,text=True).stdout
    S=sorted(((float(b),int(a)) for a,b,z in (l.split() for l in r.strip().split('\n')) if float(z)<.002),reverse=True)
    if not S: return []
    v=subprocess.run([B+'/zapret'],input='\n'.join(f'{n} {line(C[i])}' for _,i in S),capture_output=True,text=True).stdout.strip().split('\n')
    S=[(e,C[i]) for (e,i),z in zip(S,v) if z.endswith('ok')]; seen=set(); first=[]; later=[]
    for x in S: (later if x[1][1] in seen else first).append(x); seen.add(x[1][1])
    return first+later
def attempt(n,c,seed,sec):
    k=(n-1)//4; o,q4,Q,U,V,A=c; t=time.time(); j=0; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A)); left=sec
    while left>.2:
        r=subprocess.run([B+'/otzhig2',str(seed+j),str(left),'0.6','0.02'],input=inp,capture_output=True,text=True).stdout.split('\n')
        if not r[0].startswith('FOUND'): return None,r[0],seed+j
        q=place(k,Q,[tuple(map(int,l.split())) for l in r[1:] if l.strip()])
        if q: return q,r[0],seed+j
        j+=100000; left=sec-(time.time()-t)
    return None,'NONE best=orientation',seed
if __name__=='__main__':
    a=sys.argv; Ns=list(map(int,a[1].split(','))) if a[2]=='-' else [n for n in range(int(a[1]),int(a[2])+1) if n%4==1]
    sec,w,seed=float(a[3]),int(a[4]),int(a[5]); tries=int(a[6]) if len(a)>6 else 5
    Ns=[n for n in Ns if os.environ.get('ALL') or not os.path.exists(name(n))]; t=time.time()
    with ThreadPoolExecutor(w) as ex:
        G=dict(zip(Ns,ex.map(candidates,Ns))); solved=set(); info={n:[] for n in Ns}
        print('usable knots:',' '.join(f'{n}:{len(G[n])}' for n in Ns),'%.0fs'%(time.time()-t),flush=True)
        def one(z):
            n,e,c,sd=z
            return z,(None,'skip',sd) if n in solved else attempt(n,c,sd,sec)
        for f in as_completed([ex.submit(one,(n,*G[n][j],seed+97*n+j)) for j in range(tries) for n in Ns if j<len(G[n])]):
            (n,e,c,_),(q,r,sd)=f.result()
            if q is None:
                if r!='skip': info[n].append(r.split()[1].split('=')[1] if 'best' in r else r)
                continue
            if n in solved: continue
            ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
            print(n,'FOUND knot of',len(c[2]),'excess',c[1],'lnN',e,'seed',sd,r,'both checks',ok,flush=True)
            if ok:
                solved.add(n)
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':f'knot{len(c[2])}','option':c[0],'excess':c[1],'knot':c[2],'queens':sorted(q)},open(name(n),'w'))
    print('not found:',' '.join(f"{n}[{' '.join(info[n])}]" for n in Ns if n not in solved)); print(f'boards {len(Ns)}, found {len(solved)}, {sec}s per knot, up to {tries} knots, seed {seed}, wall {time.time()-t:.0f}s',flush=True)

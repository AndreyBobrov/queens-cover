"""Boards n=4k+3, placements on the odd rows and columns: no centre queen, difference 0 used twice, sums 0 and three excess sums.
Knot (from the four sums 0,e1,e2,e3) plus symmetric pairs.  usage: reshatel3.py n,n,... seconds workers seed [tries] [sample_seconds for 12-queen knots]
environment: LIMIT knots per size (400), RATE processes per board for the estimate (1)"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from vidy2 import analyse
from reshatel import place
from poisk import covers
from obzor import second, name
def sets(n):
    out=[]
    for e,c in analyse(n,1,1)[3]:
        D,S,_,_,x,y=c
        if len(x)==3: D,S,x,y=S,D,y,x                                   # mirror image: put the three excess labels among the sums
        if x!=(0,): continue
        miss=lambda L,p:min(z//2 for z in range(0,4*n,2) if (z//2)%2==p and z not in L)
        out.append((e,[miss(D,0),miss(D,1),miss(S,0),miss(S,1)],tuple(y)))
    return out
def knots(n,ms,limit,sample,seed):
    h=(n-1)//2; K=[]
    for e,o,y in sets(n):
        for m in ms:
            a=[B+'/uzly',str(m),str(limit),str(seed)]+([str(sample)] if m>=6 else ['0'])+['odd']
            r=subprocess.run(a,input=' '.join(map(str,(0,h,*o,0,*y))),capture_output=True,text=True).stdout
            K+=[(o,y,[(z[i],z[i+1]) for i in range(1,len(z),2)]) for z in (list(map(int,l.split())) for l in r.split('\n') if l)]
    return K
def instance(h,o,y,Q):
    need=lambda e,d:[2*i for i in range(1,max(e,d)) if (i%2==0 and i<e) or (i%2 and i<d)]
    d={abs(b-a) for a,b in Q}; s=[a+b for a,b in Q]
    for z in (0,)+tuple(y): s.remove(z)
    U=([] if 0 in d else [0])+[u for u in need(o[0],o[1]) if u not in d]; V=[v for v in need(o[2],o[3]) if v not in {abs(z) for z in s}]
    A=[abs(a) for a,b in Q if a>0]+[b for a,b in Q if b>0]+[m for m in range(2,h+1,2) for _ in (0,1)]
    return U,V,A
def attempt(n,c,seed,sec):
    h=(n-1)//2; o,y,Q,U,V,A=c; t=time.time(); j=0; left=sec; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A))
    while left>.2:
        r=subprocess.run([B+'/skachki2',str(seed+j),str(left),'0.6','0.05','odd'],input=inp,capture_output=True,text=True).stdout.split('\n')
        if not r[0].startswith('FOUND'): return None,r[0],seed+j
        q=place(h,Q,[tuple(map(int,l.split())) for l in r[1:] if l.strip()])
        if q: return [(a//2,b//2) for a,b in q[1:]],r[0],seed+j          # drop the centre queen, undo the doubling
        j+=100000; left=sec-(time.time()-t)
    return None,'NONE best=orientation',seed
def candidates(n,sample,seed):
    h=(n-1)//2; C=[]
    for o,y,Q in knots(n,(2,3,4)+((6,) if sample else ()),int(os.environ.get('LIMIT','400')),sample,seed):
        U,V,A=instance(h,o,y,Q)
        if len(U)==len(V)==(n+1)//4-len(Q)//2: C.append((o,y,Q,U,V,A))
    if not C: return 0,[]
    line=lambda c:f"{h} {len(c[3])} {' '.join(map(str,c[3]))} {len(c[4])} {' '.join(map(str,c[4]))} {len(c[5])} {' '.join(map(str,c[5]))}"
    P=int(os.environ.get('RATE','1'))                                 # processes for rating the knots of one board
    rate=lambda j:subprocess.run([B+'/ocenka'],input='\n'.join(f'{i} {line(C[i])}' for i in range(j,len(C),P)),capture_output=True,text=True).stdout
    with ThreadPoolExecutor(P) as ex: r='\n'.join(x.strip() for x in ex.map(rate,range(P)) if x.strip())
    return len(C),[(e,C[i]) for e,i in sorted(((float(b),int(a)) for a,b,z in (l.split() for l in r.strip().split('\n')) if float(z)<.002),reverse=True)]
if __name__=='__main__':
    a=sys.argv; Ns=list(map(int,a[1].split(','))); sec,w,seed=float(a[2]),int(a[3]),int(a[4]); tries=int(a[5]) if len(a)>5 else w; sample=float(a[6]) if len(a)>6 else 0; t=time.time()
    with ThreadPoolExecutor(w) as ex:
        G=dict(zip(Ns,ex.map(lambda n:candidates(n,sample,seed),Ns))); print('usable/all knots:',' '.join(f'{n}:{len(G[n][1])}/{G[n][0]}' for n in Ns),'%.0fs'%(time.time()-t),flush=True); solved=set(); info={n:[] for n in Ns}
        def one(z): return z,(None,'skip',0) if z[0] in solved else attempt(z[0],z[2],z[3],sec)
        for f in as_completed([ex.submit(one,(n,*G[n][1][j],seed+97*n+j)) for j in range(tries) for n in Ns if j<len(G[n][1])]):
            (n,e,c,_),(q,r,sd)=f.result()
            if q is None:
                if r!='skip': info[n].append(r.split()[1].split('=')[1] if 'best' in r else r)
                continue
            if n in solved: continue
            ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q); print(n,'FOUND knot of',len(c[2]),'excess',c[1],'lnN',e,'seed',sd,r,'both checks',ok,flush=True)
            if ok:
                solved.add(n)
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':f'odd lines, knot{len(c[2])}','option':c[0],'excess':c[1],'knot':c[2],'queens':sorted(q)},open(name(n),'w'))
    print('not found:',' '.join(f"{n}[{' '.join(info[n])}]" for n in Ns if n not in solved),'wall %.0fs'%(time.time()-t))

"""General method for Q_{4k+1}: centre queen + a knot of four queens + symmetric pairs.
Halved coordinates. Knot: (p,a),(q,b),(-p,-b),(-q,-a) with a+b=p+q=P. With al=a-q, be=a-p its differences are +-al,+-be,
its sums P+al, P-al, -(P+be), -(P-be), and the sum-of-squares identity becomes R = 2P^2 + al^2 + be^2.
P=0 gives two symmetric pairs, i.e. the fully symmetric method (R = al^2 + be^2).
usage: uzel.py n_lo n_hi seconds workers seed [per_board]"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from nabory import req
from yadra import options
from poisk import covers
from obzor import second, name
B=os.environ.get('BUILD',H+'/../../build')
def knots(k):
    out=[]
    for o in options(k):
        U,V=set(req(o[0],o[1])),req(o[2],o[3]); R=o[4]; P=0
        while 2*P*P<R:
            r=R-2*P*P
            for al in range(1,int(r**.5)+1):
                b2=r-al*al
                if b2<=0: break
                be=int(b2**.5+.5)
                if be*be!=b2 or (P+al+be)%2 or al==be or al not in U or be not in U: continue
                for x,y in ((al,be),(al,-be)):               # other signs give images of the same knot
                    p,q,a,b=(P+x-y)//2,(P-x+y)//2,(P+x+y)//2,(P-x-y)//2
                    if 0 in (p,q,a,b) or max(map(abs,(p,q,a,b)))>k: continue
                    if P==0 and y<0: continue
                    Q=[(p,a),(q,b),(-p,-b),(-q,-a)]
                    if len({c for c,_ in Q})<4 or len({c for _,c in Q})<4: continue
                    out.append((o,P,x,y,Q,sorted(U-{al,be}),V))
            P+=1
    return out
def text(k,c):
    o,P,x,y,Q,U,V=c; A=[abs(Q[0][0]),abs(Q[1][0]),abs(Q[0][1]),abs(Q[1][1])]
    return f"{k} {len(U)} {' '.join(map(str,U))} {len(V)} {' '.join(map(str,V))} 4 {' '.join(map(str,A))}"
def usable(n):
    k=(n-1)//4; C=knots(k)
    if not C: return C,[]
    r=subprocess.run([B+'/ocenka'],input='\n'.join(f'{i} {text(k,c)}' for i,c in enumerate(C)),capture_output=True,text=True).stdout
    S=sorted(((float(b),int(a)) for a,b,c in (l.split() for l in r.strip().split('\n')) if float(c)<.002),reverse=True)
    if not S: return C,[]
    v=subprocess.run([B+'/zapret'],input='\n'.join(f'{n} {text(k,C[i])}' for _,i in S),capture_output=True,text=True).stdout.strip().split('\n')
    return C,[(e,C[i]) for (e,i),z in zip(S,v) if z.endswith('ok')]
def place(k,Q,pairs):
    """Orient the pairs so that every magnitude is a column once and a row once; None if the paths do not fit."""
    nx={m:1 for m in range(1,k+1)}; ny=dict(nx)
    for x,y in Q[:2]: nx[abs(x)]-=1; ny[abs(y)]-=1
    adj={}
    for i,(u,v) in enumerate(pairs):
        for m in ((u+v)//2,abs(u-v)//2): adj.setdefault(m,[]).append(i)
    used=[False]*len(pairs); q=[(0,0)]+list(Q)
    for m in sorted(adj,key=lambda m:(not(nx[m] and not ny[m]),m)):   # paths first, from ends that only need a column
        while nx[m]:
            i=next((i for i in adj[m] if not used[i]),None)
            if i is None: return None
            used[i]=True; u,v=pairs[i]; a,b=(u+v)//2,abs(u-v)//2; y=b if m==a else a
            if not ny[y]: return None
            nx[m]-=1; ny[y]-=1; x=next(x for x in (m,-m) if abs(y-x)==u and abs(y+x)==v); q+=[(x,y),(-x,-y)]; m=y
    return [(2*x+2*k,2*y+2*k) for x,y in q] if all(used) else None
def attempt(n,c,seed,sec):
    k=(n-1)//4; o,P,x,y,Q,U,V=c; t=time.time(); j=0
    while time.time()-t<sec:                                     # repeat when the orientation does not close
        r=subprocess.run([B+'/otzhig2',str(seed+j),str(max(.1,sec-(time.time()-t))),'0.6','0.02'],input=' '.join(map(str,[k-2]+U+V+[4]+[abs(z) for z in (Q[0][0],Q[1][0],Q[0][1],Q[1][1])])),capture_output=True,text=True).stdout.split('\n')
        if not r[0].startswith('FOUND'): return None,r[0],seed+j
        q=place(k,Q,[tuple(map(int,l.split())) for l in r[1:] if l.strip()])
        if q: return q,r[0],seed+j
        j+=100000
    return None,'NONE best=orientation',seed
if __name__=='__main__':
    lo,hi,sec,w,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); per=int(sys.argv[6]) if len(sys.argv)>6 else 5
    Ns=[n for n in range(lo,hi+1) if n%4==1 and (os.environ.get('ALL') or not os.path.exists(name(n)))]; t=time.time()
    with ThreadPoolExecutor(w) as ex:
        G=dict(zip(Ns,ex.map(usable,Ns))); solved=set(); info={n:[] for n in Ns}
        print(' '.join(f'{n}:{len(G[n][1])}/{len(G[n][0])}' for n in Ns),'(usable/all knots) %.0fs'%(time.time()-t),flush=True)
        jobs=[(n,c,e,seed+97*n+j) for j in range(per) for n in Ns for (e,c) in G[n][1][j:j+1]]
        def one(z):
            n,c,e,sd=z
            return z,(None,'skip',sd) if n in solved else attempt(n,c,sd,sec)
        for f in as_completed([ex.submit(one,z) for z in jobs]):
            (n,c,e,_),(q,r,sd)=f.result()
            if q is None:
                if r!='skip': info[n].append(r.split()[1].split('=')[1] if 'best' in r else r)
                continue
            ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
            if ok and n not in solved:
                solved.add(n); print(n,'FOUND P',c[1],'al,be',c[2:4],'lnN',e,'seed',sd,r,'both checks',ok,flush=True)
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':'knot4','option':c[0],'P':c[1],'alpha_beta':c[2:4],'knot':c[4],'queens':sorted(q)},open(name(n),'w'))
            elif not ok: print(n,'BAD PLACEMENT',c,flush=True)
    print('not found:',' '.join(f"{n}[{' '.join(info[n])}]" for n in Ns if n not in solved)); print(f'range {lo}-{hi}: boards {len(Ns)}, found {len(solved)}, {sec}s per knot, up to {per} knots, wall {time.time()-t:.0f}s',flush=True)

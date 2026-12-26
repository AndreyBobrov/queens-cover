"""Boards n=4k+1, quarter-turn symmetry outside a small knot: half-turn symmetric line sets, knots (uzly90), estimate, search (otzhig90).
usage: povorot.py n,n,... knot_seconds search_seconds workers seed [T] [knots per set]        ALL=1 repeats boards already solved"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from nabory import sets, req
from reshatel import place
from poisk import covers
from obzor import second, name
run=lambda a,i:subprocess.run(a,input=i,capture_output=True,text=True).stdout
def estimate(k,items):
    """items: (U,V,A) -> [(lnN,residual)]"""
    r=run([B+'/ocenka'],'\n'.join(f"{i} {k} {len(U)} {' '.join(map(str,U))} {len(V)} {' '.join(map(str,V))} {len(A)} {' '.join(map(str,A))}" for i,(U,V,A) in enumerate(items)))
    return [tuple(map(float,l.split()[1:])) for l in r.strip().split('\n') if l]
def turnsets(n):
    """half-turn symmetric line sets with a fractional solution: (difference labels, sum labels, excess); mirror images are listed once"""
    k=(n-1)//4; S=[(req(s[0],s[1])+s[4],req(s[2],s[3])+s[5],(s[4],s[5])) for s in sets(k,0) if len(s[4])!=1 or s[4][0]<=s[5][0]]
    if not S: return []
    return [s for s,(e,r) in zip(S,estimate(k,[(U,V,[]) for U,V,_ in S])) if r<.0005]
def parse(k,s,l):
    """-> knot pairs (u,v), remaining labels, magnitudes used by the knot"""
    segs=[]; 
    for x in l[1:]:
        if x in (-1,-2) or not segs: segs.append([])
        if x>=0: segs[-1].append(x)
    P=[(g[i+1],g[i]) for g in segs for i in range(len(g)-1)]; used={x for g in segs for x in g}
    com=set(s[0])&set(s[1]); return P,sorted(com-used),sorted({m for u,v in P for m in ((u+v)//2,abs(u-v)//2)})
def knots(n,s,sec,seed,limit=400,cs=range(1,11),want=60):
    k=(n-1)//4; U,V,_=s; out={}
    for c in cs:
        if (k-c)%2: continue
        for l in run([B+'/uzly90',str(c),str(c),str(sec),str(limit),str(seed),'1'],' '.join(map(str,[k,len(U)]+U+[len(V)]+V))).split('\n'):
            if l.strip() and l[0].isdigit(): P,L,M=parse(k,s,list(map(int,l.split()))); out.setdefault((tuple(L),tuple(M)),P)
        if len(out)>=want: break
    K=[(P,L,M) for (L,M),P in out.items()]
    if not K: return 0,[]
    E=estimate(k,[(list(L),list(L),[m for m in M for _ in (0,1)]) for _,L,M in K])
    return len(K),sorted(((e/2,s)+x for (e,r),x in zip(E,K) if r<.0005),key=lambda z:-z[0])
def attempt(n,c,seed,sec,T):
    k=(n-1)//4; _,s,P,L,M=c; r=run([B+'/otzhig90',str(seed),str(sec),T,'0.3'],' '.join(map(str,[len(L),*L,*(m for m in range(1,k+1) if m not in M)]))).split('\n')
    if not r[0].startswith('FOUND'): return None,r[0]
    O=[tuple(map(int,l.split())) for l in r[1:] if l.strip()]; return place(k,[],P+O+[(v,u) for u,v in O]),r[0]
if __name__=='__main__':
    Ns=[n for n in map(int,sys.argv[1].split(',')) if os.environ.get('ALL') or not os.path.exists(name(n))]; ks,sec,w,seed=float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); T=sys.argv[6] if len(sys.argv)>6 else '0.5'; per=int(sys.argv[7]) if len(sys.argv)>7 else 4; t=time.time()
    with ThreadPoolExecutor(w) as ex:
        S={n:s for n,s in zip(Ns,ex.map(turnsets,Ns))}; J=[(n,s) for n in Ns for s in S[n]]; tasks=[]
        for (n,s),(m,K) in zip(J,ex.map(lambda a:knots(*a,ks,seed),J)):
            print(n,s[2],'knots',m,'usable',len(K),'lnN',[round(x[0],1) for x in K[:3]],'%.0fs'%(time.time()-t),flush=True); tasks+=[(i,n,c) for i,c in enumerate((K*per)[:per])]
        print('no symmetric line set:',[n for n in Ns if not S[n]]); done=set(); best={}
        def one(z): i,n,c=z; return z,((None,'skip') if n in done else attempt(n,c,seed+1000*i+n,sec,T))
        for f in as_completed([ex.submit(one,z) for z in sorted(tasks,key=lambda z:z[:2])]):
            (i,n,c),(q,r)=f.result()
            if q is None:
                if r!='skip': best.setdefault(n,[]).append(r)
                continue
            ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
            if n not in done: print(n,'FOUND',r,'knot',c[2],'excess',c[1][2],'both checks',ok,'%.0fs'%(time.time()-t),flush=True)
            if ok:
                done.add(n)
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':seed+1000*i+n,'method':'quarter turn outside a knot','excess':c[1][2],'knot':c[2],'queens':sorted(q)},open(name(n),'w'))
    for n in Ns:
        if n not in done and n in best: print(n,'not found:',*best[n],sep='\n   ')
    print('found',len(done),'wall %.0fs'%(time.time()-t))

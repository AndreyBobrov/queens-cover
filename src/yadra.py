"""General method: asymmetric core of 7 queens plus symmetric pairs.
usage: yadra.py n sample seconds workers seed   -> estimate, pick the best cores, search, check, save"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from nabory import req
from poisk import covers
from obzor import second, name
def options(k):
    N=2*k+1; T=4*k*(k+1)*(2*k+1)//6; out=[]
    for d0 in range(2,N,2):
        for d1 in range(1,N,2):
            s1,s0=N-d0,N-d1
            if s0<2 or s1<1: continue
            U,V=req(d0,d1),req(s0,s1)
            if len(U)!=k or len(V)!=k-2: continue
            R=T-sum(i*i for i in U)-sum(i*i for i in V)
            if 0<R<=2*(2*k)**2: out.append((d0,d1,s0,s1,R))
    return out
def cores(k,sample,seed,w):
    O=options(k); inp='\n'.join(' '.join(map(str,o)) for o in O)
    def f(i): return subprocess.run([H+'/../build/yadro',str(k),str(seed+i),str(sample//w+1),str(i),str(w)],input=inp,capture_output=True,text=True)
    with ThreadPoolExecutor(w) as ex: rs=list(ex.map(f,range(w)))
    L=[l for r in rs for l in r.stdout.split('\n') if l.strip()]
    return O,sum(int(r.stderr) for r in rs),[(O[int(a)],b.strip(),list(map(int,c.split()))) for a,b,c in (l.split('|') for l in L)]
def score(C,w):
    def f(part):
        r=subprocess.run([H+'/../build/ocenka'],input='\n'.join(f'{i} {C[i][1]}' for i in part),capture_output=True,text=True).stdout
        return [(int(a),float(b),float(c)) for a,b,c in (l.split() for l in r.strip().split('\n') if l)]
    with ThreadPoolExecutor(w) as ex: return [x for r in ex.map(f,[range(i,len(C),w) for i in range(w)]) for x in r]
def queens(k,core,pairs):
    q=[(core[i],core[i+1]) for i in range(0,len(core),2)]; adj={}
    for i,(u,v) in enumerate(pairs):
        for m in ((u+v)//2,abs(u-v)//2): adj.setdefault(m,[]).append(i)
    assert all(len(e)==2 for e in adj.values()); used=[False]*len(pairs)
    for st in range(len(pairs)):
        i=st; col=(pairs[i][0]+pairs[i][1])//2
        while not used[i]:
            used[i]=True; u,v=pairs[i]; a,b=(u+v)//2,abs(u-v)//2; y=b if col==a else a
            x=next(x for x in (col,-col) if abs(y-x)==u and abs(y+x)==v); q+=[(x,y),(-x,-y)]
            e=adj[y]; i=e[1] if e[0]==i else e[0]; col=y
    return [(2*x+2*k,2*y+2*k) for x,y in q]
if __name__=='__main__':
    n,sample,sec,w,seed=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); k=(n-1)//4; t=time.time()
    O,total,C=cores(k,sample,seed,w); t1=time.time(); S=sorted((x for x in score(C,w) if x[2]<.002),key=lambda x:-x[1])
    print(f'{n}: options {len(O)} {O}; cores {total}, sampled {len(C)}, feasible {len(S)}; enumeration {t1-t:.0f}s estimate {time.time()-t1:.0f}s; best lnN',[x[1] for x in S[:3]],flush=True)
    def run(j,c):
        o,inst,core=C[c]; a=list(map(int,inst.split())); K=a[1]
        return c,seed+j,subprocess.run([H+'/../build/otzhig2',str(seed+j),str(sec),'0.6','0.02'],input=' '.join(map(str,[K]+a[2:2+K]+a[3+K:3+2*K]+a[3+2*K:])),capture_output=True,text=True).stdout
    found=0
    with ThreadPoolExecutor(w) as ex:
        for f in as_completed([ex.submit(run,j,x[0]) for j,x in enumerate(S[:w])]):
            c,sd,r=f.result(); L=r.split('\n'); o,inst,core=C[c]
            if not L[0].startswith('FOUND'): print(n,'none core',core,L[0]); continue
            q=queens(k,core,[tuple(map(int,l.split())) for l in L[1:] if l.strip()]); ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q); found+=ok
            print(n,'FOUND option',o[:4],'core',core,'seed',sd,L[0],'both checks',ok,flush=True)
            if ok and not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':'core7','option':o,'core':core,'instance':inst,'queens':sorted(q)},open(name(n),'w'))
    print(n,'found',found,'wall %.0f'%(time.time()-t))

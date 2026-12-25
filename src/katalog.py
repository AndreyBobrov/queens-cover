"""Knot catalogue: how many knots with 4, 6, 8 queens exist for each board, and for how many quadruples. usage: katalog.py n,n,.. [m m ..]"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from chetverki2 import good
def knots(n,m,w=10,limit=2000,quads=60):
    """-> list of (option, quadruple, estimate, queens)"""
    k=(n-1)//4; tot,F,V=good(n,w,400); F=[f for f,v in zip(F,V) if v=='ok'][:quads]
    def f(i):
        e,o,q=F[i]; r=subprocess.run([H+'/../build/uzly',str(m),str(limit)],input=' '.join(map(str,(i,k,*o[:4],*q))),capture_output=True,text=True).stdout
        return [(o,q,e,[(z[j],z[j+1]) for j in range(1,len(z),2)]) for z in (list(map(int,l.split())) for l in r.split('\n') if l)]
    with ThreadPoolExecutor(w) as ex: return len(F),[x for r in ex.map(f,range(len(F))) for x in r]
if __name__=='__main__':
    ms=[int(a) for a in sys.argv[2:]] or [2,3,4]
    for n in map(int,sys.argv[1].split(',')):
        out=[]
        for m in ms:
            t=time.time(); nq,K=knots(n,m); out.append(f'{2*m} queens: {len(K)} knots on {len({x[1] for x in K})} quadruples ({time.time()-t:.1f}s)')
        print(n,'usable quadruples',nq,'|',' | '.join(out),flush=True)

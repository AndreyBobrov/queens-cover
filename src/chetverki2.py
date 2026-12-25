"""Feasible quadruples that also pass the asymmetric lattice test. usage: chetverki2.py n,n,..."""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from chetverki import feasible
def good(n,w=10,limit=40):
    k=(n-1)//4; tot,F=feasible(n,w); F=F[:limit]
    def f(i): return subprocess.run([H+'/../build/zapret2'],input=' '.join(map(str,(i,k,*F[i][1][:4],*F[i][2]))),capture_output=True,text=True).stdout.split(None,1)[1].strip()
    with ThreadPoolExecutor(w) as ex: V=list(ex.map(f,range(len(F))))
    return tot,F,V
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        t=time.time(); tot,F,V=good(n); print(n,'quadruples',tot,'feasible',len(F),'pass',V.count('ok'),[(round(e,1),o[:4],q) for (e,o,q),v in zip(F,V) if v=='ok'][:6],'blocked by',sorted({v for v in V if v!='ok'}),'%.0fs'%(time.time()-t),flush=True)

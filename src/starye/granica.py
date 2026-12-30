"""How many quadruples of excess diagonals are possible on Q_{4k+1} (kind 00, no centre queen assumed)? usage: granica.py n,n,... workers
Sets that are possible or undecided after the quick pass are decided again with residual 1e-6 and up to 600 steps."""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from chetverki import quads
from yadra import options
def possible(n,w,quick=()):
    k=(n-1)//4; J=[(o,q) for o in options(k) for q in quads(k,o)]
    def f(part): return [tuple(map(float,l.split())) for l in subprocess.run([H+'/../../build/ocenka5',*quick],input='\n'.join(' '.join(map(str,(i,k,*J[i][0][:4],*J[i][1]))) for i in part),capture_output=True,text=True).stdout.strip().split('\n') if l]
    with ThreadPoolExecutor(w) as ex: R=[z for r in ex.map(f,[range(i,len(J),4*w) for i in range(4*w)]) for z in r]
    return J,R
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        t=time.time(); w=int(sys.argv[2]); J,R=possible(n,w,('quick',)); rest=[int(i) for i,e,r in R if r!=9]; certified=len(R)-len(rest)
        def again(i): return i,tuple(map(float,subprocess.run([H+'/../../build/ocenka5','quick','1e-6','600'],input=' '.join(map(str,(i,(n-1)//4,*J[i][0][:4],*J[i][1]))),capture_output=True,text=True).stdout.split()))
        with ThreadPoolExecutor(w) as ex: A=list(ex.map(again,rest))
        ok=[(i,z) for i,z in A if z[2]<1e-5]; un=[(i,z) for i,z in A if 1e-5<=z[2]<9]
        print(n,'quadruples',len(J),'possible',len(ok),'impossible',certified+sum(z[2]==9 for i,z in A),'undecided',len(un),'possible sets',[(J[i][0][:4],J[i][1]) for i,z in ok[:3]],'undecided residuals',[z[2] for i,z in un[:4]],'%.0fs'%(time.time()-t),flush=True)

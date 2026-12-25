"""How many quadruples of excess diagonals are possible on Q_{4k+1} (kind 00, no centre queen assumed)? usage: granica.py n,n,... workers"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from chetverki import quads
from yadra import options
def possible(n,w,quick=()):
    k=(n-1)//4; J=[(o,q) for o in options(k) for q in quads(k,o)]
    def f(part): return [tuple(map(float,l.split())) for l in subprocess.run([H+'/../build/ocenka5',*quick],input='\n'.join(' '.join(map(str,(i,k,*J[i][0][:4],*J[i][1]))) for i in part),capture_output=True,text=True).stdout.strip().split('\n') if l]
    with ThreadPoolExecutor(w) as ex: R=[z for r in ex.map(f,[range(i,len(J),4*w) for i in range(4*w)]) for z in r]
    return J,R
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        t=time.time(); J,R=possible(n,int(sys.argv[2]),('quick',)); ok=sorted(((e,J[int(i)]) for i,e,r in R if r<.004),key=lambda z:-z[0])
        print(n,'quadruples',len(J),'possible',len(ok),'certified impossible',sum(r==9 for i,e,r in R),'best',[(round(e,1),o[:4],q) for e,(o,q) in ok[:1]],'%.0fs'%(time.time()-t),flush=True)

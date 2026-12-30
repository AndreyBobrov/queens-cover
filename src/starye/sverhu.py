"""The end of the row n=4k+1 from above: which line sets of kind 00 (even rows and columns, no assumption about the centre) are still possible?
Every set gets one exact pass of ocenka5 (residual 1e-6, 600 steps). Results are kept in zhurnal/sverhu.json, so a run can be continued.
SHAPE=c: a quick look only. Near the end the surviving sets have two short excess diagonals and two of length about sqrt(R); per value of p only the c sets
closest to that shape are tested (kept in zhurnal/sverhu_forma.json). A board without a survivor in the quick look still needs the full list.
usage: sverhu.py n_lo n_hi step workers"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']; F=H+'/../../zhurnal/sverhu.json'
from chetverki import quads
from yadra import options
SHAPE=int(os.environ.get('SHAPE','0'))
if SHAPE: F=H+'/../../zhurnal/sverhu_forma.json'
def chosen(k):
    J=[]
    for o in options(k): q=sorted(quads(k,o),key=lambda q:sum(sorted(map(abs,q))[:2])); J+=[(o,x) for x in (q[:SHAPE] if SHAPE else q)]
    return J
if __name__=='__main__':
    lo,hi,st,w=map(int,sys.argv[1:5])
    for n in range(hi-(hi-lo)%st,lo-1,-st):
        D=json.load(open(F)) if os.path.exists(F) else {}
        if str(n) in D: continue
        k=(n-1)//4; J=chosen(k); t=time.time()
        f=lambda i:tuple(map(float,subprocess.run([H+'/../../build/ocenka5','quick','1e-6','600'],input=' '.join(map(str,(i,k,*J[i][0][:4],*J[i][1]))),capture_output=True,text=True).stdout.split()))
        with ThreadPoolExecutor(w) as ex: R=list(ex.map(f,range(len(J))))
        ok=[J[int(i)] for i,e,r in R if r<1e-5]; un=[(J[int(i)],r) for i,e,r in R if 1e-5<=r<9]
        D[n]=dict(sets=len(J),possible=ok,undecided=un); json.dump(D,open(F+'.tmp','w')); os.replace(F+'.tmp',F)
        print(n,'sets',len(J),'possible',len(ok),'undecided',len(un),[(o[:4],q,round(o[4]/k/k,2)) for o,q in ok[:2]],'%.0fs'%(time.time()-t),flush=True)

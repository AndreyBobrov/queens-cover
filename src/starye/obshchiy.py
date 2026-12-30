"""General method for any board n=4k+1: feasible quadruple -> asymmetric core -> symmetric pairs.
usage: obshchiy.py n core_seconds search_seconds workers seed [a]   (core has 2a+1 queens, default a=7)"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from chetverki2 import good
from yadra import score, queens
from poisk import covers
from obzor import second, name
def lattice(n,inst):
    return subprocess.run([H+'/../../build/zapret'],input=f'{n} {inst}',capture_output=True,text=True).stdout.split(' ',1)[1].strip()=='ok'
def main(n,cs,ss,w,seed,a):
    k=(n-1)//4; t=time.time(); tot,F,V=good(n,w); F=[f for f,v in zip(F,V) if v=='ok']
    if not F: print(n,'no usable quadruple'); return
    def f(i):
        e,o,q=F[i%len(F)] if len(F)<w else F[i]
        r=subprocess.run([H+'/../../build/yadro2',*map(str,(k,*o[:4],*q,a,seed+i,cs,300))],capture_output=True,text=True).stdout
        return [((o,q),*x.split('|')) for x in r.split('\n') if x]
    with ThreadPoolExecutor(w) as ex: C=[(oq,i.strip(),list(map(int,c.split()))) for r in ex.map(f,range(w)) for oq,i,c in r]
    S=sorted((x for x in score(C,w) if x[2]<.002),key=lambda x:-x[1]); S=[x for x in S[:4*w] if lattice(n,C[x[0]][1])]
    print(f'{n}: quadruples {tot}, usable {len(F)}; cores {len(C)}, usable among best {len(S)}; best lnN {[x[1] for x in S[:3]]}; prepared in {time.time()-t:.0f}s',flush=True)
    def run(j,c):
        x=list(map(int,C[c][1].split())); K=x[1]
        return c,seed+j,subprocess.run([H+'/../../build/otzhig2',str(seed+j),str(ss),'0.6','0.02'],input=' '.join(map(str,[K]+x[2:2+K]+x[3+K:3+2*K]+x[3+2*K:])),capture_output=True,text=True).stdout
    found=0; best=[]
    with ThreadPoolExecutor(w) as ex:
        for f in as_completed([ex.submit(run,j,x[0]) for j,x in enumerate(S[:w])]):
            c,sd,r=f.result(); L=r.split('\n'); (o,q4),inst,core=C[c]
            if not L[0].startswith('FOUND'): best.append(L[0].split()[1]); continue
            q=queens(k,core,[tuple(map(int,l.split())) for l in L[1:] if l.strip()]); ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q); found+=ok
            print(n,'FOUND excess',q4,'seed',sd,L[0],'both checks',ok,flush=True)
            if ok and not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':f'core{2*a+1}','option':o,'excess':q4,'core':core,'instance':inst,'queens':sorted(q)},open(name(n),'w'))
    print(n,'found',found,'of',min(w,len(S)),best,'wall %.0f'%(time.time()-t),flush=True)
if __name__=='__main__':
    A=sys.argv; main(int(A[1]),float(A[2]),float(A[3]),int(A[4]),int(A[5]),int(A[6]) if len(A)>6 else 7)

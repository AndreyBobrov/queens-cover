"""Boards whose small knots fail: sample 12-queen knots at random, rank them, complete with symmetric pairs.
usage: bolshie_uzly.py n sample_seconds search_seconds workers seed [quads]"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']; B=H+'/../../build'
from chetverki2 import good
from reshatel import build_instance, attempt
from poisk import covers
from obzor import second, name
if __name__=='__main__':
    n,ts,sec,w,seed=int(sys.argv[1]),sys.argv[2],float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); nq=int(sys.argv[6]) if len(sys.argv)>6 else w; k=(n-1)//4; t=time.time(); m=6
    tot,F,V=good(n,w,400); F=[f for f,v in zip(F,V) if v=='ok'][:nq]
    def sample(j):
        e,o,q=F[j%len(F)]; r=subprocess.run([B+'/uzly',str(m),'5000',str(seed+j),ts],input=' '.join(map(str,(0,k,*o[:4],*q))),capture_output=True,text=True).stdout
        return [(o,q,tuple((z[i],z[i+1]) for i in range(1,len(z),2))) for z in (list(map(int,l.split())) for l in r.split('\n') if l)]
    with ThreadPoolExecutor(w) as ex:
        K=list(dict.fromkeys(x for r in ex.map(sample,range(w)) for x in r)); C=[]
        for o,q,Q in K:
            U,W,A=build_instance(k,o,q,Q)
            if len(U)==len(W)==k-m: C.append((o,q,list(Q),U,W,A))
        line=lambda c:f"{k} {len(c[3])} {' '.join(map(str,c[3]))} {len(c[4])} {' '.join(map(str,c[4]))} {len(c[5])} {' '.join(map(str,c[5]))}"
        def rate(part): return [(float(b),int(a),float(z)) for a,b,z in (l.split() for l in subprocess.run([B+'/ocenka'],input='\n'.join(f'{i} {line(C[i])}' for i in part),capture_output=True,text=True).stdout.strip().split('\n') if l)]
        S=sorted((x for r in ex.map(rate,[range(i,len(C),w) for i in range(w)]) for x in r),key=lambda x:x[2]); ok=sorted((x for x in S if x[2]<.002),reverse=True)
        print(f'{n}: usable quadruples {len(F)}, knots of {2*m}: {len(K)}, usable {len(ok)}, smallest residuals {[x[2] for x in S[:4]]}, best lnN {[x[0] for x in ok[:3]]}, {time.time()-t:.0f}s',flush=True); found=0
        for f in as_completed([ex.submit(lambda i,j:(i,*attempt(n,C[i],seed+1000+j,sec)),x[1],j) for j,x in enumerate(ok[:w])]):
            i,q,r,sd=f.result()
            if q is None: print(' ',r); continue
            good2=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q); found+=good2; print(n,'FOUND knot of',2*m,'excess',C[i][1],'seed',sd,r,'both checks',good2,flush=True)
            if good2 and not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':f'knot{2*m}','option':C[i][0],'excess':C[i][1],'knot':C[i][2],'queens':sorted(q)},open(name(n),'w'))
        print(n,'found',found,'wall %.0f'%(time.time()-t))

"""Boards n=4k+1 with no queen in the centre: possible quadruples (ocenka5), centreless knots (uzly0), estimate, symmetric pairs.
usage: bez_centra.py n knot_seconds search_seconds workers seed [sizes, e.g. 4,5]
Each usable knot is tried with several seeds when there are few of them."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from granica import possible
from reshatel import build_instance, place
from poisk import covers
from obzor import second, name
def attempt(n,c,seed,sec):
    k=(n-1)//4; o,q4,Q,U,V,A=c; t=time.time(); j=0; left=sec; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A))
    while left>.2:
        r=subprocess.run([B+'/otzhig2',str(seed+j),str(left),'0.6','0.02'],input=inp,capture_output=True,text=True).stdout.split('\n')
        if not r[0].startswith('FOUND'): return None,r[0],seed+j
        q=place(k,Q,[tuple(map(int,l.split())) for l in r[1:] if l.strip()])
        if q: return q[1:],r[0],seed+j                                   # place() adds a centre queen first: drop it
        j+=100000; left=sec-(time.time()-t)
    return None,'NONE best=orientation',seed
if __name__=='__main__':
    n,ks,sec,w,seed=int(sys.argv[1]),sys.argv[2],float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); ms=list(map(int,sys.argv[6].split(','))) if len(sys.argv)>6 else [4,5]; k=(n-1)//4; t=time.time()
    J,R=possible(n,w); F=[J[int(i)] for i,e,r in sorted(R,key=lambda z:-z[1]) if r<.004]
    def knots(a):
        (o,q),m,s=a; r=subprocess.run([B+'/uzly0',str(m),'3000',str(s),ks],input=' '.join(map(str,(0,k,*o[:4],*q))),capture_output=True,text=True).stdout
        return [(o,q,tuple((z[i],z[i+1]) for i in range(1,len(z),2))) for z in (list(map(int,l.split())) for l in r.split('\n') if l)]
    with ThreadPoolExecutor(w) as ex:
        K=list(dict.fromkeys(x for r in ex.map(knots,[(f,m,seed+i) for m in ms for i,f in enumerate(F)]) for x in r)); C=[]
        for o,q,Q in K:
            U,V,A=build_instance(k,o,q,Q)
            if len(U)==len(V)==k-len(Q)//2: C.append((o,q,list(Q),U,V,A))
        print(f'{n}: possible quadruples {len(F)}, centreless knots {len(K)} on {len({x[1] for x in K})} quadruples, sizes {sorted({len(x[2]) for x in K})}, {time.time()-t:.0f}s',flush=True)
        line=lambda c:f"{k} {len(c[3])} {' '.join(map(str,c[3]))} {len(c[4])} {' '.join(map(str,c[4]))} {len(c[5])} {' '.join(map(str,c[5]))}"
        rate=lambda j:subprocess.run([B+'/ocenka'],input='\n'.join(f'{i} {line(C[i])}' for i in range(j,len(C),w)),capture_output=True,text=True).stdout
        S=[(float(b),int(a),float(z)) for r in ex.map(rate,range(w)) for a,b,z in (l.split() for l in r.strip().split('\n') if l)]; ok=sorted((x for x in S if x[2]<.002),reverse=True)
        if ok:                                                         # lattice test, then keep the usable knots for later runs
            v=subprocess.run([B+'/zapret'],input='\n'.join(f'{n} {line(C[x[1]])}' for x in ok),capture_output=True,text=True).stdout.strip().split('\n')
            print('  lattice test:',{r.split(' ',1)[1]:sum(q.split(' ',1)[1]==r.split(' ',1)[1] for q in v) for r in v},flush=True)
            ok=[x for x,r in zip(ok,v) if r.endswith('ok')]
            json.dump([(x[0],C[x[1]][:3]) for x in ok],open(f'{H}/../zhurnal/uzly_bez_centra_{n}.json','w'))
        print(f'  usable {len(ok)}, smallest residuals {sorted(x[2] for x in S)[:4]}, best lnN {[x[0] for x in ok[:3]]}, {time.time()-t:.0f}s',flush=True); done=False
        for f in as_completed([ex.submit(lambda i,j:(i,*((None,'skip',0) if done else attempt(n,C[i],seed+1000+j,sec))),x[1],j) for j,x in enumerate((ok*(2*w))[:2*w])]):
            i,q,r,sd=f.result()
            if q is None: 
                if r!='skip': print('  ',r)
                continue
            good=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q); done=done or good; print(n,'FOUND, no centre queen, knot of',len(C[i][2]),'excess',C[i][1],'seed',sd,r,'both checks',good,flush=True)
            if good and not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':f'no centre queen, knot{len(C[i][2])}','option':C[i][0],'excess':C[i][1],'knot':C[i][2],'queens':sorted(q)},open(name(n),'w'))
    print('wall %.0f'%(time.time()-t))

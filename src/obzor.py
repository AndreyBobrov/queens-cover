"""Search every label set of boards n=4k+1 in a range that has no arithmetic obstruction.
usage: obzor.py n_lo n_hi seconds workers seed   (boards already in rezultaty/ are skipped unless ALL=1)
Every find is rebuilt and checked on all squares by two programs before it is saved."""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from nabory import sets, req
from poisk import build, covers, job
from spisok import label_sets, verdict
def second(n,q):
    r=subprocess.run([H+'/../build/proverka2',str(n)],input='\n'.join('%d %d'%p for p in q),capture_output=True,text=True).stdout
    return r.strip().endswith(' OK')
def name(n): return f'{H}/../rezultaty/q{n}_{(n+1)//2}.json'
if __name__=='__main__':
    lo,hi,sec,w,seed0=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
    os.environ.setdefault('PROG','otzhig2'); os.environ.setdefault('TEMP','0.6 0.02')
    J=[j for j in label_sets(lo,hi) if os.environ.get('ALL') or not os.path.exists(name(j[0]))]
    t=time.time(); done={}; run=[]
    with ThreadPoolExecutor(w) as ex:
        for j,v in zip(J,ex.map(verdict,J)):
            if v=='ok': run.append(j)
            else: done.setdefault(j[0],[]).append('X')
        def one(i,j):
            if os.path.exists(name(j[0])) and not os.environ.get('ALL'): return None
            return job(j[1],j[2],seed0+i,sec)
        fs={ex.submit(one,i,j):j for i,j in enumerate(run)}
        for f in as_completed(fs):
            n,k,_=fs[f]; res=f.result()
            if res is None: done.setdefault(n,[]).append('skip'); continue
            s,seed,r=res; L=r.split('\n')
            if L[0].startswith('FOUND'):
                q=build(k,[tuple(map(int,l.split())) for l in L[1:] if l.strip()]); ok=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
                print(n,'FOUND',s,'seed',seed,L[0],'both checks',ok,flush=True); done.setdefault(n,[]).append('+' if ok else '?')
                if ok and not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':seed,'labels':s,'search':os.environ['PROG']+' '+os.environ['TEMP'],'queens':sorted(q)},open(name(n),'w'))
            else: done.setdefault(n,[]).append(L[0].split()[1].split('=')[1] if 'best' in L[0] else L[0])
    print(' | '.join(f"{n} {' '.join(done[n])}" for n in sorted(done))); print(f'range {lo}-{hi} sets {len(J)} searched {len(run)} seconds/set {sec} wall {time.time()-t:.0f}',flush=True)

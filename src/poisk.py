"""Run annealing for a board on several cores, rebuild queens, check every square, save.
usage: poisk.py n seconds workers seed"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from nabory import sets, req
def build(k, pairs):
    adj={}                                   # vertex = coordinate magnitude, edge = pair of queens
    for i,(u,v) in enumerate(pairs):
        for m in ((u+v)//2, abs(u-v)//2): adj.setdefault(m,[]).append(i)
    assert sorted(adj)==list(range(1,k+1)) and all(len(e)==2 for e in adj.values())
    used=[False]*len(pairs); q=[(0,0)]
    for st in range(len(pairs)):
        if used[st]: continue
        i=st; col=(pairs[i][0]+pairs[i][1])//2
        while not used[i]:                    # walk the cycle: col magnitude in, row magnitude out
            used[i]=True; u,v=pairs[i]; a,b=(u+v)//2,abs(u-v)//2
            row=b if col==a else a
            y=row; x=next(x for x in (col,-col) if {abs(y-x),abs(y+x)}=={u,v} and abs(y-x)==u)
            q+=[(x,y),(-x,-y)]
            e=adj[row]; i=e[1] if e[0]==i else e[0]; col=row
    return [(2*x+2*k,2*y+2*k) for x,y in q]   # zero-based board coordinates
def covers(n,q):
    R={y for _,y in q};C={x for x,_ in q};D={y-x for x,y in q};S={y+x for x,y in q}
    return all(y in R or x in C or y-x in D or x+y in S for x in range(n) for y in range(n))
def job(k,s,seed,sec):
    d0,d1,s0,s1,ea,eb=s; U=req(d0,d1)+ea; V=req(s0,s1)+eb
    inp=f"{k}\n{' '.join(map(str,U))}\n{' '.join(map(str,V))}\n"
    r=subprocess.run([H+'/../build/'+os.environ.get('PROG','otzhig'),str(seed),str(sec),*os.environ.get('TEMP','0.45 0.45 1e9').split()],input=inp,capture_output=True,text=True).stdout
    return s,seed,r
if __name__=='__main__':
    n,sec,w,seed0=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); k=(n-1)//4; assert n==4*k+1
    seen=set(); S=[]
    for s in sets(k,0):
        key=min((tuple(req(s[0],s[1])+s[4]),tuple(req(s[2],s[3])+s[5])),(tuple(req(s[2],s[3])+s[5]),tuple(req(s[0],s[1])+s[4])))
        if key not in seen: seen.add(key); S.append(s)
    if not S: print(n,'no symmetric label sets'); sys.exit()
    reps=max(1,w//len(S)); t=time.time(); found=0
    with ThreadPoolExecutor(w) as ex:
        fs=[ex.submit(job,k,s,seed0+1000*i+j,sec) for i,s in enumerate(S) for j in range(reps)]
        for f in as_completed(fs):
            s,seed,r=f.result(); L=r.split('\n')
            if L[0].startswith('FOUND'):
                q=build(k,[tuple(map(int,l.split())) for l in L[1:] if l.strip()]); ok=covers(n,q) and len(set(q))==(n+1)//2
                print(n,'FOUND',s,'seed',seed,L[0],'check',ok,flush=True)
                if ok:
                    found+=1; fn=f'{H}/../rezultaty/q{n}_{len(q)}.json'
                    if not os.path.exists(fn): json.dump({'n':n,'size':len(q),'seed':seed,'labels':[list(z) if isinstance(z,list) else z for z in s],'queens':sorted(q)},open(fn,'w'))
            else: print(n,'none',s,'seed',seed,L[0],flush=True)
    print(n,'sets',len(S),'found',found,'wall %.1f'%(time.time()-t))

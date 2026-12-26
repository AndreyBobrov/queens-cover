"""Benchmark on a fixed instance: thread-seconds per full solution. usage: zamer.py n total_seconds threads first_seed -- program args...
The program gets the instance zadachi/z<n>.txt on stdin; in its arguments SEED and SEC are replaced. It must print a line 'FOUND ...', then all pairs 'u v'
(difference label, sum label), then an empty line or the end. Every solution is checked exactly here."""
import sys,subprocess,time,json
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
i=sys.argv.index('--'); n,lim,w,s0=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); prog=sys.argv[i+1:]; z=open(f'zadachi/z{n}.txt').read(); t=z.split(); r=int(t[0]); U=sorted(map(int,t[1:1+r])); V=sorted(map(int,t[1+r:1+2*r])); na=int(t[1+2*r]); A=list(map(int,t[2+2*r:2+2*r+na])); k=(n-1)//4; T0=time.time(); hit=[]; used=[0.]; bad=[0]
def right(P):
    m=Counter(A)
    for u,v in P:
        if (u-v)%2: return False
        m[(u+v)//2]+=1; m[abs(u-v)//2]+=1
    return sorted(u for u,_ in P)==U and sorted(v for _,v in P)==V and m==Counter({x:2 for x in range(1,k+1)})
def one(j):
    s=s0+j
    while (left:=lim-(time.time()-T0))>.3:
        a=time.time(); o=subprocess.run([x.replace('SEED',str(s)).replace('SEC','%.1f'%left) for x in prog],input=z,capture_output=True,text=True).stdout.split('\n'); b=time.time()-a; used[0]+=b; s+=w
        f=next((q for q,l in enumerate(o) if l.startswith('FOUND')),None)
        if f is None: continue
        P=[]
        for l in o[f+1:]:
            if not l.strip() or not l[0].isdigit(): break
            P.append(tuple(map(int,l.split()[:2])))
        if right(P): hit.append(b)
        else: bad[0]+=1
with ThreadPoolExecutor(w) as ex: list(ex.map(one,range(w)))
h=len(hit); print(f'n={n} solutions {h} wrong {bad[0]} thread-seconds {used[0]:.0f} per solution {used[0]/max(1,h):.2f}'+(f' (one sigma about {100/h**.5:.0f}%)' if h else ' (none)'))

"""Boards n = 4k with n/2+1 queens, second construction (used by J. Davies for n = 192 and others): one queen in the corner (n-1,n-1), the rest symmetric about the centre h = 2k-1 of the board without the last row and column, on the odd
coordinates -(2k-1) .. 2k-1, in k reflected pairs. Labels d=|y-x|/2, s=|x+y|/2 of opposite parity, magnitudes d+s and |d-s|, every odd number twice. Needed: differences 2..2p, 1..2q-1 (0 comes from the corner queen),
sums 0, 2..2p', 1..2q'-1 with p+p'=k-2 and q+q'=k-1. Two labels a, b are left over, a^2+b^2 is fixed, so nearly every board has several sets (chetyre.py leaves one label over, and two boards of three have no set there).
The pair on sum 0 uses one magnitude twice and is placed first.      usage: ugol.py n,n,... or lo:hi seconds threads seed [folder]      LIST=1: only the sets"""
import json, os, subprocess, sys, time
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build/'
from nachala import lp
from chetyre import covered
lab=lambda p,q:[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]
def sets(n):
    k=n//4; T=sum((2*i-1)**2 for i in range(1,k+1)); top=2*k-1; out=[]
    for x in (0,1,2):                                                            # labels left over among the differences
        for p in range(0,k-1):
            q=k-x-p; p2=k-2-p; q2=k-1-q
            if q<0 or q2<0 or p2<0: continue
            D,S=lab(p,q),[0]+lab(p2,q2); R=T-sum(z*z for z in D)-sum(z*z for z in S)
            if R<2 or R>2*top*top: continue
            for a in range(1,top+1):
                z=R-a*a
                if z<1: break
                b=isqrt(z)
                if b*b!=z or b>top or (x!=1 and b<a): continue
                U=D+[a,b][:x]; V=S+[a,b][x:]
                if sum(u&1 for u in U)+sum(v&1 for v in V)==k and all(U.count(e)<3 for e in (a,b)) : out.append((x,p,a,b,U,V))
    return k,out
def start(k,c,y):
    U,V=list(c[4]),list(c[5]); U.remove(y); V.remove(0); return [2*u for u in U],[2*v for v in V],[m for m in range(2,2*k-1,2) for _ in (0,1)]+[y,y]
def best(n,w=1,keep=8):
    k,C=sets(n); K=2*k-1; mid=lambda c:sorted({u for u in c[4] if u&1}); L=[(c,y) for c in C for y in mid(c)[len(mid(c))//2:][:1]]; W=lp(K,[start(k,*t) for t in L],2,w) if L else {}; S=sorted((W[i][0],i) for i in W)[:keep]
    M=[(L[i][0],y) for _,i in S for y in mid(L[i][0])[::max(1,len(mid(L[i][0]))//6)]]; W=lp(K,[start(k,*t) for t in M],2,w) if M else {}; return k,len(C),sorted(((W[i][0],M[i]) for i in W),key=lambda z:z[0])
def queens(n,k,y,P):
    h=2*k-1; nx={m:1 for m in range(1,h+1,2)}; ny=dict(nx); q=[(-y,y),(y,-y)]; nx[y]=ny[y]=0; adj={}
    for i,(u,v) in enumerate(P):
        for m in ((u+v)//2,abs(u-v)//2): adj.setdefault(m,[]).append(i)
    used=[False]*len(P)
    for m in sorted(adj):
        while nx.get(m):
            i=next((i for i in adj[m] if not used[i]),None)
            if i is None: return None
            used[i]=True; u,v=P[i]; a,b=(u+v)//2,abs(u-v)//2; z=b if m==a else a
            if not ny[z]: return None
            nx[m]-=1; ny[z]-=1; X=next(X for X in (m,-m) if abs(z-X)==u and abs(z+X)==v); q+=[(X,z),(-X,-z)]; m=z
    return sorted([(X+h,Y+h) for X,Y in q]+[(n-1,n-1)]) if all(used) else None
def solve(n,sec,w,seed,folder):
    f=f'{folder}/q{n}_{n//2+1}.json'
    if os.path.exists(f): return True
    t0=time.time(); k,m,S=best(n,w)
    if not S: print(n,f'sets {m}, none possible',flush=True); return False
    for i,(sp,(c,y)) in enumerate(S[:2]):
        U,V,A=start(k,c,y); inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A)); o=subprocess.run([B+'karta4',str(seed+i),str(sec),os.environ.get('CHAINS','24'),'800',str(w)],input=inp,capture_output=True,text=True).stdout.split('\n'); P=[]
        for z,l in enumerate(o):
            if l.startswith('FOUND'): P=[tuple(map(int,x.split())) for x in o[z+1:z+1+len(U)]]; break
        q=queens(n,k,y,P) if len(P)==len(U) else None
        if q and len(set(q))==n//2+1 and covered(n,q):
            json.dump({'n':n,'size':len(q),'seed':seed+i,'method':'n=4k: reflected pairs on odd coordinates and a queen in the corner','extra':[c[2],c[3]],'queens':[list(x) for x in q]},open(f+'.tmp','w')); os.rename(f+'.tmp',f)
            print(n,f'FOUND {len(q)} queens, sets {m} possible starts {len(S)}, span {sp:.0f}, {time.time()-t0:.1f}s',flush=True); return True
        print(n,f'not found, sets {m} possible starts {len(S)}, span {sp:.0f}, pairs {len(P)} of {len(U)}, {time.time()-t0:.1f}s | {o[0][:40] if o else ""}',flush=True)
    return False
if __name__=='__main__':
    a=sys.argv; N=[int(x) for x in a[1].split(',')] if ':' not in a[1] else list(range(*map(int,a[1].split(':')),4))
    if os.environ.get('LIST'):
        for n in N: t=time.time(); k,m,S=best(n,int(a[3])); print(n,'sets',m,'possible starts',len(S),'spans',[round(s) for s,_ in S[:3]],f'{time.time()-t:.0f}s',flush=True)
        sys.exit()
    folder=a[5] if len(a)>5 else H+'/../chetnye'; os.makedirs(folder,exist_ok=True); print('found',sum(solve(n,int(a[2]),int(a[3]),int(a[4]),folder) for n in N),'of',len(N))

"""Boards n = 4j+3 with (n+1)/2 queens, fully symmetric about the centre: columns and rows are the odd coordinates -h..h, h=2j+1, in j+1 reflected pairs. Labels d=|y-x|/2, s=|x+y|/2 of opposite parity, magnitudes d+s and |d-s|,
every odd number up to h twice. Needed: differences 0,2..2p and 1..2q-1, sums 0,2..2p' and 1..2q'-1, p+p'=j-1, q+q'=j; one label a is left over, and the sum of squares fixes it: a^2 must be a square.
Doubled labels turn it into the task of the other boards (even magnitudes forbidden). usage: tri.py n,n,... or lo:hi seconds threads seed [folder]      LIST=1: only the sets"""
import json, os, subprocess, sys, time
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build/'
from nachala import lp
from reshatel import place1
from poisk import covers
from obzor import second, name
def sets(n):
    j=(n-3)//4; T=sum((2*i-1)**2 for i in range(1,j+2)); lab=lambda p,q:[2*i for i in range(0,p+1)]+[2*i-1 for i in range(1,q+1)]; out=[]
    for p in range(-1,j+1):
        q=j-p; p2=j-1-p; q2=j-q                                                  # the differences hold j+1 needed labels, the sums j and the extra one
        if q<0 or q2<0 or p2<-1: continue
        D,S=lab(p,q),lab(p2,q2); R=T-sum(x*x for x in D)-sum(x*x for x in S)
        if R<0: continue
        a=isqrt(R)
        if a*a!=R or a>2*j+1: continue
        V=S+[a]
        if sum(x&1 for x in D)+sum(x&1 for x in V)!=j+1: continue                # labels of a pair have opposite parity
        out.append((p,a,D,V))
    return j,out
def tasks(j,D,V,side=9):
    """the pairs on difference 0 (queens (x,x), (-x,-x), sum label x) and on sum 0 (difference label y) use one magnitude twice, so they are placed first: x and y are tried on a grid"""
    X=[v for v in set(V) if v&1 and v<=2*j+1]; Y=[u for u in set(D) if u&1 and u<=2*j+1]; g=lambda L:sorted(L)[::max(1,len(L)//side)]; E=[m for m in range(2,2*j+1,2) for _ in (0,1)]; out=[]
    for x in g(X):
        for y in g(Y):
            if x==y: continue
            U1=list(D); V1=list(V); U1.remove(0);U1.remove(y);V1.remove(0);V1.remove(x); out.append((x,y,[2*u for u in U1],[2*v for v in V1],E+[x,x,y,y]))
    return out
def best(n,w=1,side=9):
    j,C=sets(n); L=[(c,t) for c in C if 0 in c[2] and 0 in c[3] for t in tasks(j,c[2],c[3],side)]; W=lp(2*j+1,[t[2:5] for _,t in L],2,w) if L else {}
    return j,len(C),sorted(((W[i][0],L[i]) for i in W),key=lambda x:x[0])
def queens(n,j,t,P):
    """pairs of doubled labels -> queens; coordinates from the centre are odd, the board begins at -(2j+1)"""
    h=2*j+1; x,y=t[0],t[1]; nx={m:1 for m in range(1,h+1,2)}; ny=dict(nx); q=[(x,x),(-x,-x),(-y,y),(y,-y)]; nx[x]=ny[x]=nx[y]=ny[y]=0; adj={}
    for i,(u,v) in enumerate(P):
        for m in ((u+v)//2,abs(u-v)//2): adj.setdefault(m,[]).append(i)
    used=[False]*len(P)
    for m in sorted(adj):
        while nx[m]:
            i=next((i for i in adj[m] if not used[i]),None)
            if i is None: return None
            used[i]=True; u,v=P[i]; a,b=(u+v)//2,abs(u-v)//2; z=b if m==a else a
            if not ny[z]: return None
            nx[m]-=1; ny[z]-=1; X=next(X for X in (m,-m) if abs(z-X)==u and abs(z+X)==v); q+=[(X,z),(-X,-z)]; m=z
    return sorted((X+h,Y+h) for X,Y in q) if all(used) else None
def solve(n,sec,w,seed):
    if os.path.exists(name(n)): print(n,'solved before',flush=True); return True
    t0=time.time(); j,m,S=best(n,w)
    if not S: print(n,f'sets {m}, none possible',flush=True); return False
    left=S[:max(4,w)]                                                            # one thread for each start, with the search without parts (skachki2, mode odd)
    def run(i):
        sp,(c,t)=left[i%len(left)]; U,V,A=t[2:5]; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A)); o=subprocess.run([B+'skachki2',str(seed*1000+i),str(sec),'0.6','0.05','odd'],input=inp,capture_output=True,text=True).stdout.split('\n'); P=[]
        for z,l in enumerate(o):
            if l.startswith('FOUND'): P=[tuple(map(int,x.split())) for x in o[z+1:z+1+len(U)]]; break
        q=queens(n,j,t,P) if len(P)==len(U) else None; return (sp,c,q,i) if q and len(set(q))==(n+1)//2 and covers(n,q) and second(n,q) else None
    with ThreadPoolExecutor(w) as ex: R=[r for r in ex.map(run,range(w)) if r]
    if R:
        sp,c,q,i=R[0]; json.dump({'n':n,'size':len(q),'seed':seed*1000+i,'method':'n=4k+3, symmetric about the centre, odd coordinates','extra':c[1],'queens':[list(x) for x in q]},open(name(n)+'.tmp','w')); os.rename(name(n)+'.tmp',name(n))
        print(n,f'FOUND {len(q)} queens, {len(R)} of {w} threads, sets {m}, span {sp:.0f}, {time.time()-t0:.1f}s',flush=True); return True
    print(n,f'not found, sets {m}, starts {len(S)}, span {S[0][0]:.0f}, {w} threads, {time.time()-t0:.1f}s',flush=True)
    return False
if __name__=='__main__':
    a=sys.argv; N=[int(x) for x in a[1].split(',')] if ':' not in a[1] else [n for n in range(*map(int,a[1].split(':'))) if n%4==3]
    if os.environ.get('LIST'):
        with ThreadPoolExecutor(int(a[3])) as ex:
            for n,(j,m,S) in zip(N,ex.map(lambda n:best(n,1,6 if n>700 else 9),N)):
                if m: print(n,'sets',m,'starts possible',len(S),'spans',[round(s) for s,_ in S[:4]],flush=True)
        sys.exit()
    print('found',sum(solve(n,int(a[2]),int(a[3]),int(a[4])) for n in N),'of',len(N))

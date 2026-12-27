"""Boards n = 4k with n/2+1 queens, the least possible number above 238 (n/2 is enough only for 2, 4, 6, 10, 12, 18, 30, 130, 238: J. Davies, 2026).
Construction of Davies for some n <= 236: columns and rows 0, 2, .. n-2, centre h = n/2; k-1 pairs reflected through (h,h), a queen in the centre and two at (0,h+2t) and (h+2t,0). With the labels d=|y-x|/2 and s=|x+y-2h|/2
a pair with labels u, v has the magnitudes (u+v)/2 and |u-v|/2 (in steps of 2), every magnitude 1..k-1 is used twice, and the paths of pairs are closed, so every solution gives queens. The task is the one of the third kind of lines.
Needed labels: differences 2..2p and 1..2q-1, sums 2..2p' and 1..2q'-1 with p+q'=k-1 and q+p'=k-1. The two edge queens give the difference c=k+t, one label is left over:
  A: p+q=k,   the sums get the extra label a;      B: p+q=k-1, the differences get it.       a^2-c^2 is fixed by the sum of squares.
usage: chetyre.py n,n,... seconds threads seed [folder]        LIST=1: only the sets and their spans"""
import json, os, subprocess, sys, time
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build/'
from vse_yadra import parity
from nachala import lp
from reshatel import place1
def sets(n,lo=.8,hi=7):
    k=n//4; K=k-1; T=4*K*(K+1)*(2*K+1)//6; ev=lambda p:4*p*(p+1)*(2*p+1)//6; od=lambda q:q*(4*q*q-1)//3; lab=lambda p,q:[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]; out=[]
    for kind in 'AB':
        for p in range(1,k-1):
            q=k-p if kind=='A' else K-p; p2=K-q; q2=K-p
            if q<1 or p2<0 or q2<0: continue
            R=T-ev(p)-od(q)-ev(p2)-od(q2); D=lab(p,q); S=lab(p2,q2)              # a^2 = R + c^2
            if abs(R)>4*k*k: continue
            for c in D:
                z=R+c*c
                if z<1: continue
                a=isqrt(z)
                if a*a!=z or a>2*K or c>=2*k: continue
                U=[x for x in D if x!=c]+([a] if kind=='B' else []); V=S+([a] if kind=='A' else [])
                if len(U)!=K or len(V)!=K or sum(x&1 for x in U)!=sum(x&1 for x in V): continue
                if parity(K,(0,0,0,0,U,V,[])): out.append((kind,p,c,a,U,V))
    return k,out
def best(n,w=1,keep=6):
    k,C=sets(n); W=lp(k-1,[(c[4],c[5],[]) for c in C],2,w) if C else {}; return k,len(C),sorted(((W[i][0],C[i]) for i in W),key=lambda x:x[0])[:keep]
def queens(n,k,c,P):
    q=place1(k-1,[],P)
    if not q: return None
    h=n//2; t=c-k; return sorted([(x+2,y+2) for x,y in q]+[(0,h+2*t),(h+2*t,0)])
def covered(n,q):
    R={y for _,y in q};C={x for x,_ in q};D={y-x for x,y in q};S={x+y for x,y in q}; fr=[y for y in range(n) if y not in R]
    return all(0<=x<n and 0<=y<n for x,y in q) and all(y-x in D or x+y in S for x in range(n) if x not in C for y in fr)
def solve(n,sec,w,seed,folder):
    f=f'{folder}/q{n}_{n//2+1}.json'
    if os.path.exists(f): return True
    t=time.time(); k,m,S=best(n,w)
    if not S: print(n,f'sets {m}, none possible',flush=True); return False
    for i,(sp,c) in enumerate(S[:3]):
        inp=' '.join(map(str,[k-1]+c[4]+c[5]+[0])); prog=[B+'karta4',str(seed+i),str(sec),os.environ.get('CHAINS','24'),'800',str(w)] if k>=70 else [B+'chasti_peel',str(seed+i),str(sec)]
        o=subprocess.run(prog,input=inp,capture_output=True,text=True).stdout.split('\n'); P=[]
        for j,l in enumerate(o):
            if l.startswith('FOUND'): P=[tuple(map(int,x.split())) for x in o[j+1:j+k]]; break
        q=queens(n,k,c[2],P) if len(P)==k-1 else None
        if q and len(set(q))==n//2+1 and covered(n,q):
            json.dump({'n':n,'size':len(q),'seed':seed+i,'method':'n=4k: reflected pairs, a queen in the centre and two on the edges','kind':c[0],'c':c[2],'extra':c[3],'queens':[list(x) for x in q]},open(f+'.tmp','w')); os.rename(f+'.tmp',f)
            print(n,f'FOUND {len(q)} queens, sets {m} possible {len(S)}, kind {c[0]} span {sp:.0f}, {time.time()-t:.1f}s',flush=True); return True
        print(n,f'not found, sets {m} possible {len(S)}, kind {c[0]} span {sp:.0f}, solution lines {len(P)}, {time.time()-t:.1f}s',flush=True)
    return False
if __name__=='__main__':
    N=[int(x) for x in sys.argv[1].split(',')] if ':' not in sys.argv[1] else list(range(*map(int,sys.argv[1].split(':'))))
    if os.environ.get('LIST'):
        def one(n): k,m,S=best(n); return n,m,[(round(s),c[0]) for s,c in S[:3]]
        with ThreadPoolExecutor(int(sys.argv[3])) as ex:
            for r in ex.map(one,N): print(*r,flush=True)
        sys.exit()
    folder=sys.argv[5] if len(sys.argv)>5 else H+'/../chetnye'; os.makedirs(folder,exist_ok=True); ok=[n for n in N if solve(n,int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),folder)]; print('found',len(ok),'of',len(N))

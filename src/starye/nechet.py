"""Boards n = 4k+1 on the ODD rows and columns with a queen in the centre: k pairs symmetric about the centre use the odd coordinates 1..2k-1, every one twice, and the centre queen gives row 0, column 0 and both diagonals 0.
Needed labels d=|y-x|/2, s=|x+y|/2 (of opposite parity in a pair): differences 2..2p, 1..2q-1, sums 2..2p', 1..2q'-1 with p+p'=k-1, q+q'=k; one label a is left over and a^2 is fixed, so few boards have it.
usage: nechet.py lo:hi threads      the sets with a fractional solution and their spans"""
import os, sys
from math import isqrt
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from nachala import lp
lab=lambda p,q:[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]
def sets(n):
    k=(n-1)//4; T=sum((2*i-1)**2 for i in range(1,k+1)); out=[]
    for x in (0,1):                                                              # the label left over: among the sums or among the differences (mirror images)
        for p in range(0,k):
            q=k-x-p; p2=k-1-p; q2=k-q
            if q<0 or q2<0: continue
            D,S=lab(p,q),lab(p2,q2)
            if len(D)+x!=k or len(S)+1-x!=k: continue
            R=T-sum(z*z for z in D)-sum(z*z for z in S)
            if R<1: continue
            a=isqrt(R)
            if a*a!=R or a>2*k-1: continue
            U=D+[a]*x; V=S+[a]*(1-x)
            if sum(u&1 for u in U)+sum(v&1 for v in V)==k: out.append((x,p,a,U,V))
    return k,out
def best(n):
    k,C=sets(n); E=[m for m in range(2,2*k-1,2) for _ in (0,1)]; W=lp(2*k-1,[([2*u for u in c[3]],[2*v for v in c[4]],E) for c in C],2) if C else {}
    return n,len(C),sorted((round(W[i][0]),C[i][:3]) for i in W)
if __name__=='__main__':
    lo,hi=map(int,sys.argv[1].split(':')); N=[n for n in range(lo,hi) if n%4==1]
    with ThreadPoolExecutor(int(sys.argv[2])) as ex: R=list(ex.map(best,N))
    print('boards',len(N),'with sets',sum(m>0 for _,m,_ in R)); [print(n,'sets',m,'possible',S) for n,m,S in R if m]

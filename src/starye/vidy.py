"""All kinds of orthodox placements of 2k+1 queens on Q_{4k+1}, by the parity of the occupied columns and rows.
Board coordinates -2k..2k. Kind (px,py): every column of parity px and every row of parity py is occupied.
Squares not covered by rows or columns must be covered by diagonals; this gives the required labels, and the line counts
(sum and sum of squares) give the excess labels.  usage: vidy.py n,n,... [kinds: 11 or 10; kind 01 is the mirror image of 10]"""
import os, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); B=H+'/../../build'
def isq(v):
    if v<0: return None
    r=int(v**.5+.5); return r if r*r==v else None
def required(k,px,py):
    """yield (D,S): minimal required difference and sum labels"""
    if px==py:
        # labels are even; halve them. kind 00: uncovered odd-odd, d'+s' odd, |d'|+|s'|<=2k-1. kind 11: even-even, d'+s' even, <=2k
        N=2*k+1 if px==0 else 2*k+2
        rng=lambda e,o:[0]+[z for i in range(1,max(e,o)) if (i%2==0 and i<e) or (i%2 and i<o) for z in (i,-i)]
        for d0 in range(2,N,2):
            for d1 in range(1,N,2):
                s0,s1=(N-d1,N-d0) if px==0 else (N-d0,N-d1)
                if s0<2 or s1<1: continue
                yield [2*i for i in rng(d0,d1)],[2*i for i in rng(s0,s1)]
    else:
        # labels are odd; uncovered squares have d+s = 2 mod 4 (columns odd, rows even: uncovered column even, row odd)
        N=4*k+2; cls=lambda b,lim:[z for i in range(1,lim,2) for z in (i,-i) if z%4==b]
        for a in range(1,N,2):
            for b in range(1,N,2): yield cls(1,a)+cls(3,b),cls(1,N-a)+cls(3,N-b)
def kinds(k,px,py):
    X=[x for x in range(-2*k,2*k+1) if x%2==px]; Y=[y for y in range(-2*k,2*k+1) if y%2==py]; m=2*k+1; T=2*sum(x*x for x in X)+2*sum(y*y for y in Y); out=[]
    As=[None] if len(X)==m else range(-2*k,2*k+1); Bs=[None] if len(Y)==m else range(-2*k,2*k+1)
    for D,S in required(k,px,py):
        ed,es=m-len(D),m-len(S)
        if ed<0 or es<0: continue
        base=T-sum(d*d for d in D)-sum(s*s for s in S); sd,ss=sum(D),sum(S)
        if abs(base)>40*k*k: continue
        for a in As:
            for b in Bs:
                R=base+2*(a or 0)**2+2*(b or 0)**2; ld=(b or 0)-(a or 0)-sd; ls=(b or 0)+(a or 0)-ss    # sums and squares left for the excess labels
                if R<0: continue
                def two(tot,sq):
                    r=isq(2*sq-tot*tot); return [((tot-r)//2,(tot+r)//2)] if r is not None and (tot+r)%2==0 else []
                if (ed,es)==(0,2) and ld==0: E=[((),p) for p in two(ls,R)]
                elif (ed,es)==(2,0) and ls==0: E=[(p,()) for p in two(ld,R)]
                elif (ed,es)==(1,1): E=[((ld,),(ls,))] if ld*ld+ls*ls==R else []
                elif ed+es==4: E=None                      # kind 00, handled by chetverki.py
                else: E=[]
                if E is None: return None
                for x,y in E:
                    if all(abs(z)<=4*k for z in x+y): out.append((D,S,a,b,x,y))
    return X,Y,out
def lines(k,X,Y,c):
    D,S,a,b,x,y=c; f=lambda L:(lambda C:f"{len(C)} "+' '.join(f'{l} {n}' for l,n in C.items()))(Counter(L))
    return ' '.join((f(X+([a] if a is not None else [])),f(Y+([b] if b is not None else [])),f(D+list(x)),f(S+list(y))))
def feasible(n,px,py,w=10):
    k=(n-1)//4; X,Y,C=kinds(k,px,py)
    def g(part): return [(int(a),float(b),float(c)) for a,b,c in (l.split() for l in subprocess.run([B+'/ocenka4'],input='\n'.join(f'{i} {lines(k,X,Y,C[i])}' for i in part),capture_output=True,text=True).stdout.strip().split('\n') if l)]
    with ThreadPoolExecutor(w) as ex: R=[z for r in ex.map(g,[range(i,len(C),w) for i in range(w)]) for z in r]
    return len(C),sorted(((e,r,C[i]) for i,e,r in R),key=lambda z:z[1])
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        for q in (sys.argv[2].split(',') if len(sys.argv)>2 else ['11','10']):
            t=time.time(); tot,F=feasible(n,int(q[0]),int(q[1])); ok=[f for f in F if f[1]<.002]
            print(n,'kind',q,'line sets',tot,'possible',len(ok),'smallest residuals',[f[1] for f in F[:4]],'examples a,b,excess',[(round(e,1),c[2:]) for e,r,c in sorted(ok,key=lambda z:-z[0])[:3]],'%.0fs'%(time.time()-t),flush=True)

"""Orthodox placements of (n+1)/2 queens for any odd n, by parity of the occupied columns and rows.
Board coordinates -h..h, h=(n-1)/2. Kinds: 00, 11, 10 (columns odd, rows even; 01 is its mirror image).
Lists every set of lines allowed by the sum and sum-of-squares identities, then estimates each one.
usage: vidy2.py n,n,... [workers]"""
import os, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); B=H+'/../build'
def isq(v):
    if v<0: return None
    r=int(v**.5+.5); return r if r*r==v else None
def required(n,px,py,extra):
    """yield (D,S,allowed): required labels, and None or the list of (a,b) extra column/row that must then be used (None = any).
    Relaxed sets leave a few border squares to the extra lines. extra=(has extra column, has extra row)."""
    h=(n-1)//2
    def rows(sq):                                             # ways to cover the squares sq by one column a and/or one row b
        out=set()
        for bits in range(1<<len(sq)):
            A={x for i,(x,y) in enumerate(sq) if bits>>i&1}; Bb={y for i,(x,y) in enumerate(sq) if not bits>>i&1}
            if len(A)<=extra[0] and len(Bb)<=extra[1]: out.add((min(A) if A else None,min(Bb) if Bb else None))
        return list(out)
    def join(p,q):
        out=set()
        for a,b in p:
            for c,d in q:
                if (a is None or c is None or a==c) and (b is None or d is None or b==d): out.add((c if a is None else a,d if b is None else b))
        return list(out)
    if px==py:
        u=h if h%2!=px else h-1; N=u+2
        rng=lambda e,o:[0]+[z for i in range(1,max(e,o)) if (i%2==0 and i<e) or (i%2 and i<o) for z in (2*i,-2*i)]
        def short(de,sg):                                     # first missing magnitudes de+sg=u: add some labels, leave the rest
            for xd in ((),(de,),(-de,)):
                for xs in ((),(sg,),(-sg,)):
                    left=[(s-d,s+d) for d in (de,-de) for s in (sg,-sg) if d not in xd and s not in xs]
                    w=rows(left)
                    if w: yield [2*z for z in xd],[2*z for z in xs],w
        for d0 in range(2,N,2):
            for d1 in range(1,N,2):
                for t0 in ((0,1) if any(extra) else (0,)):
                    for t1 in ((0,1) if any(extra) else (0,)):
                        e0,e1=N-d0-2*t0,N-d1-2*t1; s0,s1=(e1,e0) if px==0 else (e0,e1)
                        if s0<2 or s1<1: continue
                        D,S=rng(d0,d1),rng(s0,s1); free=[([],[],[(None,None)])]
                        for xd,xs,w in (short(d0,e0) if t0 else free):
                            for yd,ys,v in (short(d1,e1) if t1 else free):
                                j=join(w,v)
                                if j: yield D+xd+yd,S+xs+ys,j
    else:
        N=2*h+2; cls=lambda b,lim:[z for i in range(1,lim,2) for z in (i,-i) if z%4==b]; sgn=lambda m,b:m if m%4==b else -m
        for a in range(1,N,2):
            for b in range(1,N,2):
                for t0 in ((0,1) if any(extra) else (0,)):
                    for t1 in ((0,1) if any(extra) else (0,)):
                        p,q=N-a-2*t0,N-b-2*t1
                        if p<1 or q<1: continue
                        w=[(None,None)]
                        for t,m,l,c in ((t0,a,p,1),(t1,b,q,3)):
                            if t: d,s=sgn(m,c),sgn(l,c); w=join(w,rows([((s-d)//2,(s+d)//2)]))
                        if w: yield cls(1,a)+cls(3,b),cls(1,p)+cls(3,q),w
def fill(c,tot,sq,top):
    """multisets of c labels with given sum and sum of squares"""
    if c==0: return [()] if tot==0 and sq==0 else []
    if c==1: return [(tot,)] if tot*tot==sq and abs(tot)<=top else []
    if c==2:
        r=isq(2*sq-tot*tot); return [((tot-r)//2,(tot+r)//2)] if r is not None and (tot+r)%2==0 and max(abs(tot-r),abs(tot+r))<=2*top else []
    out=set()
    for x in range(-top,top+1):
        if x*x<=sq:
            for p in fill(c-1,tot-x,sq-x*x,top): out.add(tuple(sorted((x,)+p)))
    return list(out)
def kinds(n,px,py):
    h=(n-1)//2; m=(n+1)//2; X=[x for x in range(-h,h+1) if x%2==px]; Y=[y for y in range(-h,h+1) if y%2==py]; T=2*sum(x*x for x in X)+2*sum(y*y for y in Y); out=[]
    if len(X)>m or len(Y)>m: return X,Y,out
    ex=(len(X)<m,len(Y)<m); allA=range(-h,h+1) if ex[0] else [None]; allB=range(-h,h+1) if ex[1] else [None]
    if m-len(X)>1 or m-len(Y)>1: return X,Y,out
    for D,S,allowed in required(n,px,py,ex):
        ed,es=m-len(D),m-len(S)
        if ed<0 or es<0: continue
        base=T-sum(d*d for d in D)-sum(s*s for s in S); sd,ss=sum(D),sum(S)
        for wa,wb in allowed:
          for a in (allA if wa is None else [wa]):
            for b in (allB if wb is None else [wb]):
                if abs(a or 0)>h or abs(b or 0)>h: continue
                R=base+2*(a or 0)**2+2*(b or 0)**2; ld=(b or 0)-(a or 0)-sd; ls=(b or 0)+(a or 0)-ss
                if R<0 or R>(ed+es)*(2*h)**2: continue
                small,big,first=(ed,es,True) if ed<=es else (es,ed,False); tl,tb=(ld,ls) if first else (ls,ld)
                if small==0: E=[((),p) for p in fill(big,tb,R,2*h)]
                elif small==1: E=[((tl,),p) for p in fill(big,tb,R-tl*tl,2*h)] if abs(tl)<=2*h else []
                else: E=[(q,p) for v in range(-2*h,2*h+1) for q in [tuple(sorted((v,tl-v)))] if v<=tl-v for p in fill(big,tb,R-v*v-(tl-v)**2,2*h)]
                for q,p in E: out.append((D,S,a,b,*((q,p) if first else (p,q))))
    return X,Y,out
def lines(X,Y,c):
    D,S,a,b,x,y=c; f=lambda L:(lambda C:f"{len(C)} "+' '.join(f'{l} {n}' for l,n in C.items()))(Counter(L))
    return ' '.join((f(X+([a] if a is not None else [])),f(Y+([b] if b is not None else [])),f(D+list(x)),f(S+list(y))))
def canon(c):
    """key that is the same for half-turn and mirror images"""
    D,S,a,b,x,y=c; A,E=tuple(sorted(D)),tuple(sorted(S)); neg=lambda t:tuple(sorted(-z for z in t)); n0=lambda z:None if z is None else -z
    ims=[(A,E,a,b,tuple(sorted(x)),tuple(sorted(y))),(neg(A),neg(E),n0(a),n0(b),neg(x),neg(y))]
    ims+=[(e,d,n0(p),q,v,u) for d,e,p,q,u,v in list(ims)]            # x -> -x swaps the two diagonal families
    return min(ims,key=repr)
def analyse(n,px,py,ex=None):
    X,Y,C=kinds(n,px,py); seen={}
    for c in C: seen.setdefault(canon(c),c)
    C=list(seen.values())
    if not C: return X,Y,0,[],None
    run=lambda prog,cs:subprocess.run([B+'/'+prog],input='\n'.join(f'{i} {lines(X,Y,c)}' for i,c in cs),capture_output=True,text=True).stdout.strip().split('\n')
    r=[l.split() for l in run('ocenka4',list(enumerate(C)))]; ok=sorted(((float(b),C[int(a)]) for a,b,z in r if float(z)<.002),key=lambda z:-z[0])
    best=min(float(z) for a,b,z in r)
    good=[(e,c) for (e,c),l in zip(ok,run('zapret4',list(enumerate(c for e,c in ok))) if ok else []) if l.endswith('ok')]
    return X,Y,len(C),good,best
if __name__=='__main__':
    w=int(sys.argv[2]) if len(sys.argv)>2 else 4
    def one(n):
        t=time.time(); return n,{q:analyse(n,int(q[0]),int(q[1])) for q in ('00','11','10')},time.time()-t
    with ThreadPoolExecutor(w) as ex:
        for n,R,t in ex.map(one,map(int,sys.argv[1].split(','))):
            print(n,' '.join(f"{q}: {len(g)}/{tot}"+('' if g or best is None else f' (residual {best:.3f})') for q,(X,Y,tot,g,best) in R.items()),'|',next((f"best {q} lnN {g[0][0]:.0f} extra {g[0][1][2:4]} excess {g[0][1][4:]}" for q,(X,Y,tot,g,best) in sorted(R.items(),key=lambda z:-(z[1][3][0][0] if z[1][3] else -1)) if g),'NOTHING POSSIBLE'),'%.0fs'%t,flush=True)

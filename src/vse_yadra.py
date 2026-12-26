"""Starts from the full list of cores. pravilo.py writes a core down by formula and knows few of them; here linii rates the sets of excess diagonals first,
and for the roomiest sets uzly lists every core of 4, 6 and 8 queens and a sample of those of 10.   usage: vse_yadra.py n,n,... threads [sets] [seconds for cores of 10] [cores of a kind]     EMPTY=1: centre empty"""
import os, random, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); B=H+'/../build/'; READY=os.path.exists(B+'linii') and os.path.exists(B+'uzly')
def start(k,p,e,Q):
    """-> a choice in the form of pravilo.choices, or None if the core does not fit the lines"""
    q=k-p; s=[x+y for x,y in Q]
    for z in e:
        if z not in s: return None
        s.remove(z)
    d={abs(y-x) for x,y in Q}; s=set(map(abs,s)); U=[z for z in [2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)] if z not in d]; V=[z for z in [2*i for i in range(1,p)]+[2*i-1 for i in range(1,q)] if z not in s]
    return (min(map(abs,e))/k,sum(z*z for z in e)/2/k/k,e,Q,U,V,[abs(x) for x,_ in Q if x>0]+[abs(y) for _,y in Q if y>0]) if len(U)==len(V) else None
def parity(k,c):
    """can the lines be paired at all? In a pair u, v of even labels the magnitudes (u+v)/2, |u-v|/2 are both even or both odd, and odd exactly when u+v = 2 mod 4; a pair
    of odd labels has one odd magnitude. So the odd magnitudes still free = (sum of the even labels) + (number of odd pairs) mod 4. Agrees with the full lattice test zapret."""
    _,_,_,_,U,V,A=c; return (2*((k+1)//2)-sum(a%2 for a in A)-sum(z for z in U+V if z%2==0)-sum(z%2 for z in U))%4==0
def middle(a,b):
    """seven queens in place of the one in the centre: rows, columns, differences and sums are 0 and three opposite pairs; a, b free"""
    return [(-a-b,a-b),(-b,a),(-a,-b),(0,b-a),(a,-a),(b,b),(a+b,0)]
def catalogue(n,w,sets=8,sec=5,most=1500,empty=False):
    """empty: few odd lines and an empty centre - a core for the excess sums and, disjoint from it, the seven queens of middle(a,b)"""
    k=(n-1)//4; L=[l.split() for l in subprocess.run([B+'linii',str(n),str(w)]+(['0.3','7','empty'] if empty else []),capture_output=True,text=True).stdout.split('\n') if l]; seen=set(); G=[]
    for r,p,e in sorted((float(l[0]),int(l[1]),tuple(map(int,l[2:]))) for l in L):
        key=tuple(sorted(map(abs,e)))                                       # turning the board changes signs only
        if key not in seen: seen.add(key); G.append((p,e))
    def cores(a):
        (p,e),m=a; q=k-p; o=subprocess.run([B+'uzly',str(m),'3000']+(['7',str(sec)] if m==5 else []),input=' '.join(map(str,(0,k,2*p+2,2*q+1,2*p,2*q-1,*e))),capture_output=True,text=True).stdout
        return [(p,e,[(z[i],z[i+1]) for i in range(1,len(z),2)]) for z in (list(map(int,l.split())) for l in o.split('\n') if l)]
    out=[]; rg=random.Random(n); ms=(2,3,4) if empty else (2,3,4,5)
    with ThreadPoolExecutor(w) as ex: K={m:[c for r in ex.map(cores,[(g,m) for g in G[:sets]]) for c in r] for m in ms}
    for m in ms:
        C=[c for c in (start(k,*z) for z in K[m]) if c] if not empty else []
        if empty and K[m]:
            for t in range(40*most):
                p,e,Q=rg.choice(K[m]); a,b=sorted((rg.randint(1,k-1),rg.randint(1,k-1)))
                if a==b or a+b>k or b==2*a: continue
                M=middle(a,b)
                if {abs(x) for x,_ in M}&{abs(x) for x,_ in Q} or {abs(y) for _,y in M}&{abs(y) for _,y in Q} or {abs(y-x) for x,y in M}&{abs(y-x) for x,y in Q} or {abs(x+y) for x,y in M}&{abs(x+y) for x,y in Q}: continue
                c=start(k,p,e,Q+M)
                if c and parity(k,c): C.append(c)
                if len(C)>=most: break
        C=[c for c in C if parity(k,c)]; out+=C if len(C)<=most else rg.sample(C,most)
    return out
if __name__=='__main__':
    sys.path.insert(0,H); from pravilo import rated, SPREAD
    for n in map(int,sys.argv[1].split(',')):
        w=int(sys.argv[2]); C=catalogue(n,w,*[int(x) for x in sys.argv[3:6]],empty=bool(os.environ.get('EMPTY'))); R=rated(n,C,w); print(n,'cores',{m:sum(len(c[3])==m for c in C) for m in sorted({len(c[3]) for c in C})},'possible',{m:sum(len(c[3])==m for c in R) for m in sorted({len(c[3]) for c in R})},'spans',[(round(SPREAD[(c[2],str(c[3]))]),len(c[3])) for c in R[:6]],flush=True)

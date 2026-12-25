"""Which quadruples of excess sum diagonals (sum 0, sum of squares 2R) are compatible with a fractional solution?
Averaging a placement with its half-turn image gives weight 1/2 to each |s_i|, so the test needs no core.
usage: chetverki.py n [show]"""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from nabory import req
from yadra import options
def quads(k,o):
    d0,d1,s0,s1,R=o; U,V=req(d0,d1),req(s0,s1); top=2*k; lim=int((2*R)**.5)+1; out=set()
    # number of even labels must agree: 2*#even(U)+1 = 2*#even(V)+1+#even excess
    need=2*sum(x%2==0 for x in U)-2*sum(x%2==0 for x in V)
    if not 0<=need<=4: return []
    for a in range(-top,top+1):
        for b in range(a,top+1):
            rest=2*R-a*a-b*b
            if rest<0: continue
            s=-(a+b); disc=2*rest-s*s                     # c+d=s, c^2+d^2=rest
            if disc<0: continue
            r=int(disc**.5+.5)
            if r*r!=disc or (s+r)%2: continue
            q=tuple(sorted((a,b,(s-r)//2,(s+r)//2)))
            if max(map(abs,q))>top or sum(x%2==0 for x in q)!=need: continue
            m=tuple(sorted(-x for x in q)); out.add(min(q,m))
    return sorted(out)
def feasible(n,w=10):
    k=(n-1)//4; J=[(o,q) for o in options(k) for q in quads(k,o)]
    def f(part):
        inp=[]
        for i in part:
            o,q=J[i]; U=req(o[0],o[1])*2; V=req(o[2],o[3])*2+[abs(x) for x in q]; inp.append(' '.join(map(str,[i,k,len(U),*U,len(V),*V,0])))
        r=subprocess.run([H+'/../build/ocenka','0.5'],input='\n'.join(inp),capture_output=True,text=True).stdout
        return [(int(a),float(b),float(c)) for a,b,c in (l.split() for l in r.strip().split('\n') if l)]
    with ThreadPoolExecutor(w) as ex: R=[x for r in ex.map(f,[range(i,len(J),w) for i in range(w)]) for x in r]
    return len(J),sorted(((e,)+J[i] for i,e,r in R if r<.002),key=lambda x:-x[0])
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        t,F=feasible(n); print(n,'quadruples',t,'feasible',len(F),[(round(e,1),o[:4],q) for e,o,q in F[:int(sys.argv[2]) if len(sys.argv)>2 else 4]],flush=True)

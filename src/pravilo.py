"""The rule for boards n=4k+1: line sets and cores written down by formula, without search or estimate; then skachki2 places the symmetric pairs.
Halved coordinates, centre queen, all rows and columns -k..k used once.
1. Required differences: even labels up to 2p, odd labels up to 2q-1, p+q=k. Required sums: even up to 2p-2, odd up to 2q-3. p is close to k(1-1/sqrt 3)/2.
   The even labels must be the few ones: the centre queen itself uses the even lines 0 and 0. (With few odd labels the centre must stay empty.)
2. The identity of the squares gives R=(-4k^3+24kpq+6k^2+2k+12q^2-4p-10q+3)/3; R = 2q+1 mod 4. The excess sums are P+t, P-t, -P+u, -P-u with 2P^2+t^2+u^2=R.
   P has the parity of q; P=0 is allowed and gives a half-turn symmetric set. An odd R always has such representations (x^2+y^2+2z^2 misses only the numbers 4^a(16b+14)).
3. Core. P=0: none. P odd: four queens with differences t, u. P even: six queens with differences P/2, P/2+-(t-u); then the pair P+-t must be odd if 4 | P and even if not.
   If none of these fits the board: eight queens, a family with one free parameter (core8).
   One step of p changes R/k^2 by about 8/sqrt 3 = 4.62, so every board has one or two suitable p.
   A second symmetric kind has p+q=k-1 on both sides, one excess pair +-t among the differences and +-u among the sums, t^2+u^2=R'.
4. Preference: no short excess diagonal (large min |e|).
usage: pravilo.py n,n,... seconds workers seed [searches] [T] [eta]     LIST=1 only lists the choices     ALL=1 repeats solved boards"""
import json, os, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
from math import isqrt
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
WIN=(float(os.environ.get('RMIN','0.3')),float(os.environ.get('RMAX','7')))
def options(k):
    """-> [(p,q,R)] with R/k^2 in the window"""
    out=[]
    for p in range(1,k//2):                                                                                # few even labels: see 1
        q=k-p; N=-4*k**3+24*k*p*q+6*k*k+2*k+12*q*q-4*p-10*q+3
        if WIN[0]*k*k*3<=N<=WIN[1]*k*k*3: assert N%3==0; out.append((p,q,N//3))
    return out
def spread(C,most):
    """at most that many choices, taken in turn from every line set, so that long families of similar cores do not crowd out the rest"""
    if len(C)<=most: return C
    D={}
    for c in C: D.setdefault(tuple(sorted(map(abs,c[2]))),[]).append(c)
    L=[v[::max(1,len(v)*len(D)//most)] for v in D.values()]; return [v[i] for i in range(max(map(len,L))) for v in L if i<len(v)][:most]
FAST=os.path.exists(H+'/../build/ocenka2')
SPREAD={}                                                                  # start -> spread of its multipliers
def rated(n,C,w):
    """choices with a fractional solution, the easiest first: a small spread of the multipliers of the magnitudes means room everywhere
    (boards were solved with 27-55, starts above 75 failed); NOCHECK=1 keeps the order of the formula"""
    if os.environ.get('NOCHECK') or not C: return C
    import subprocess, polovina
    k=(n-1)//4
    def rate(c):
        U,V,A=c[4],c[5],c[6]; o=subprocess.run([H+'/../build/ocenka2','0.001'] if FAST else [H+'/../build/ocenka','1','0.001','m'],input=f"0 {k} {len(U)} {' '.join(map(str,U))} {len(V)} {' '.join(map(str,V))} {len(A)} {' '.join(map(str,A))}",capture_output=True,text=True).stdout.split()
        if float(o[2])>=.0005: return None
        al=o[3:]; i=al.index('-1'); g=[x for x in map(float,al[i+1:]) if x]
        if max(g)-min(g)>1000: return None                                 # degenerate: the solution lies on the edge of the possible
        SPREAD[(c[2],str(c[3]))]=max(g)-min(g)
        polovina.HINT[(k,tuple(U),tuple(V),tuple(A))]=[__import__('threading').Lock(),f"{i//3} "+' '.join(f'{al[j]} {al[j+1]}' for j in range(0,i,3))+' '+' '.join(al[i+1:])]
        return SPREAD[(c[2],str(c[3]))]
    with ThreadPoolExecutor(w) as ex: R=list(ex.map(rate,C))
    return [c for c,r in sorted(((c,r) for c,r in zip(C,R) if r is not None),key=lambda z:z[1])]
def tight(C): return SPREAD.get((C[0][2],str(C[0][3])),0) if C else 1e9
def core(P,t,u):
    """queens (x,y) of the core for the excess sums P+t, P-t, -P+u, -P-u"""
    if P%2: D=[(P+t,u),(P-t,-u),(-P+u,t),(-P-u,-t)]                                                     # (sum, difference)
    else: h=P//2; w=t-u; D=[(P+t,h-w),(P-t,-h-w),(-P+u,h),(-P-u,-h),(-t,h+w),(t,-h+w)]
    return [((s-d)//2,(s+d)//2) for s,d in D] if all((s-d)%2==0 for s,d in D) else None
def core8(P,t,u,al):
    """eight queens for the same excess sums; al is a free parameter with the parity of P+t -> two cores"""
    w=t-u; be=w-al; base=[(P+t,-al),(P-t,al),(-P+u,be),(-P-u,-be)]
    if P%2:
        if (u+al)%2: return []
        c=(u+al)//2; E=[[(c-w,-P-c),(-c+w,-P+c),(c+w,P-c),(-c-w,P+c)],[(P-c,c-w),(-P+c,-c-w),(P+c,-c+w),(-P-c,c+w)]]
    else: h=P//2; f=lambda v,w:[(h-w,-h-v),(-h+w,h-v),(h+w,-h+v),(-h-w,h+v)]; E=[f(u+al,w),f(w,u+al)]
    return [[((s-d)//2,(s+d)//2) for s,d in base+x] for x in E if all((s-d)%2==0 for s,d in base+x)]
def good(k,p,q,Q,e):
    """do rows, columns and differences of the core come in opposite pairs, and are all its lines available?"""
    X=[x for x,_ in Q]; Y=[y for _,y in Q]; D=[y-x for x,y in Q]; S=[x+y for x,y in Q if x+y not in e]
    pm=lambda L:len(set(L))==len(L) and 0 not in L and all(-z in L for z in L); inn=lambda z,a,b:abs(z)<=(2*b-1 if z%2 else 2*a)
    return pm(X) and pm(Y) and pm(D) and (not S or pm(S)) and max(map(abs,X+Y))<=k and all(inn(d,p,q) for d in D) and all(inn(s,p-1,q-1) for s in S)
def choices(n,big=False):
    """big: also cores of 8 queens -> [(min|e|/k, R/k^2, excess, core, U, V, A)], best first"""
    k=(n-1)//4; out={}
    for p,q,R in options(k):
        U0=[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]; V0=[2*i for i in range(1,p)]+[2*i-1 for i in range(1,q)]
        for t in range(1,isqrt(R//2)+1):                                    # P=0: a symmetric set, no core
            u=isqrt(R-t*t)
            if u*u==R-t*t and 0<max(t,u)<=2*k and t!=u: e=(t,-t,u,-u); out[e]=(min(t,u)/k,R/k/k,e,[],U0,V0+[t,u],[])
        for P in range(1,isqrt(R//2)+1):
            for t in range(1,isqrt(R-2*P*P)+1):
                r=R-2*P*P-t*t; u=isqrt(r)
                if u*u!=r or u==0: continue
                e=(P+t,P-t,-P+u,-P-u)
                if len({abs(z) for z in e})<4 or 0 in e or max(map(abs,e))>2*k: continue
                for Q in [core(P,t,x) for x in (u,-u)]+([Q for x in (u,-u) for al in range(-2*k,2*k+1) if (al-P-t)%2==0 and al for Q in core8(P,t,x,al)] if big else []):
                    if not Q or not good(k,p,q,Q,e): continue
                    d={abs(y-x) for x,y in Q}; s={abs(x+y) for x,y in Q if x+y not in e}; U=[z for z in U0 if z not in d]; V=[z for z in V0 if z not in s]
                    if len(U)!=len(V): continue
                    out.setdefault(min(tuple(sorted(z)) for z in (Q,[(-x,-y) for x,y in Q],[(y,x) for x,y in Q],[(-y,-x) for x,y in Q])),(min(map(abs,e))/k,R/k/k,e,Q,U,V,[abs(x) for x,_ in Q if x>0]+[abs(y) for _,y in Q if y>0]))
    for p in range(1,k-1):                                                  # the other symmetric kind: one excess pair among the differences, one among the sums
        q=k-1-p; N=4*k**3+6*k*k+2*k-4*p*(p+1)*(2*p+1)-2*q*(4*q*q-1)
        if not 0<N<=3*8*k*k or N%3: continue
        R=N//3; L=[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]
        for t in range(0,isqrt(R//2)+1):
            u=isqrt(R-t*t)
            if u*u==R-t*t and t<u<=2*k and (t-u)%2==0: out[('b',t,u,p)]=(min(t,u)/k,R/k/k,(t,-t,u,-u),[],L+[t],L+[u],[])
    return sorted(out.values(),key=lambda z:-z[0])
if __name__=='__main__':
    from polovina import attempt, finish, card, CARD, THREE, FOUR, PARTS
    import threading
    from poisk import covers
    from obzor import second, name
    a=sys.argv; sec,w,seed=float(a[2]),int(a[3]),int(a[4]); per=int(a[5]) if len(a)>5 else w; T=a[6] if len(a)>6 else 'auto'; eta=a[7] if len(a)>7 else '0.03'; done=0; Ns=[n for n in map(int,a[1].split(',')) if os.environ.get('ALL') or not os.path.exists(name(n))]
    for n in Ns:
        t=time.time(); new=[]; how='pravilo: line set and core by formula'
        if FAST and not os.environ.get('LIST') and os.environ.get('RULE')!='old':       # the general recipe (nachala.py); RULE=old: only the formulas above
            from nachala import starts, READY as GO
            if GO: new=starts(n,w)[:12]; SPREAD.update({(c[2],str(c[3])):r for r,c in new})
        if new: C0=C=[c for r,c in new]; how='nachala: roomiest lines of both families, cores in natural places'
        else: C0=choices(n); C=C0 if os.environ.get('LIST') else rated(n,C0,w)
        if not new and (len(C)<3 or tight(C)>45) and FAST and not os.environ.get('LIST'): # nothing easy yet: the full list of cores for the best sets of diagonals
            from vse_yadra import catalogue, READY
            if READY: C1=catalogue(n,w); C0=C0+C1; C=sorted(C+rated(n,C1,w),key=lambda c:SPREAD[(c[2],str(c[3]))])
        if not new and (len(C)<3 or tight(C)>70):                                        # nothing easy yet: look at the cores of 8 queens as well
            C2=choices(n,True); C0=C0+C2; C=C0 if os.environ.get('LIST') else sorted(C+rated(n,spread(C2,4000 if FAST else 600),w),key=lambda c:SPREAD[(c[2],str(c[3]))])
        head=f'{n} choices {len(C0)}, possible {len(C)}, spread {tight(C) if C else 0:.0f} (no core {sum(not c[3] for c in C)}, 4 queens {sum(len(c[3])==4 for c in C)}, 6 queens {sum(len(c[3])==6 for c in C)}, 8 queens {sum(len(c[3])==8 for c in C)}, 10 queens {sum(len(c[3])==10 for c in C)}, empty centre {sum(any(x==0 for x,_ in c[3]) for c in C)})'
        if os.environ.get('LIST') or not C: print(head,[(round(c[0],2),round(c[1],1),c[2]) for c in C[:3]],flush=True); continue
        ok=False; best=[]
        lock=threading.Lock()
        def tell(c,q,r,sd):
            """check a placement, report and save it; True when the board is solved"""
            global ok
            with lock:
                if ok: return True
                g=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q); print(head,'FOUND choice',C.index(c)+1,'excess',c[2],'min %.2f R/k2 %.1f'%c[:2],r,'both checks',g,'%.0fs'%(time.time()-t),flush=True)
                if g:
                    ok=True; finish(n)
                    if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':how,'excess':c[2],'core':c[3],'queens':sorted(q)},open(name(n),'w'))
                return ok
        def one(i):
            c=C[i%len(C)]
            if ok: return
            q,r=attempt(n,('',c[3],c[4],c[5],c[6]),seed+1000*i+n,sec,T,eta)
            if q: tell(c,q,r,seed+1000*i+n)
            elif r!='skip': best.append(r)
        byid={}; S=[('',c[3],c[4],c[5],c[6]) for c in C]; byid={id(z):c for z,c in zip(S,C)}; gpu=threading.Thread(target=card,args=(n,S,seed+7*n,sec*-(-per//w),T,eta,lambda z,q,r:tell(byid[id(z)],q,r,int(r.split()[-1])))) if CARD and (n<1022 or THREE) else None; w2=0 if gpu and FOUR and n>=PARTS else max(1,w//4) if gpu and THREE and n>=PARTS else w # the other threads serve the card
        t1=time.time()
        if gpu: gpu.start()
        if gpu and not w2:                                                      # karta4 uses the card and all threads; if the card gives up at once, search on the processor
            gpu.join(); w2=w if not ok and time.time()-t1<5 else 0
        if w2:
            with ThreadPoolExecutor(w2) as ex: list(ex.map(one,range(w2*-(-per//w))))
        if gpu: gpu.join()
        done+=ok
        if not ok: print(head,'not found',*[b[:14]+b[-22:] for b in best[:4]],'%.0fs'%(time.time()-t),flush=True)
    print('found',done,'of',len(Ns))

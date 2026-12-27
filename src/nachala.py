"""Where to start on a board n = 4k+1: the general recipe.
1. Lines. Two families: few even lines with a queen in the centre, or few odd lines with an empty centre. The number R/k^2 that decides how much room there is moves by 4.62 from one
   split of the lines to the next, and the second family lies half a step from the first, so one of the two is nearly always good. linii rates every set of excess diagonals.
2. Places. The fractional solution for the lines gives the log-odds of a queen on every square. Every core for the excess diagonals (uzly) and every stand-in for the centre queen
   (zamena.txt, mesta) gets the sum over its queens, and the most natural ones are joined.
   Besides, some boards have a third kind of lines (third), which needs only four queens on its two far lines and leaves most room.
3. The parity test (vse_yadra.parity), then the span of the multipliers for the finished start (ocenka2).
usage: nachala.py n,n,... threads"""
import json, os, subprocess, sys, time
from math import isqrt, log
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build/'
from vse_yadra import start, parity
def turns(Q):
    """How often can the pairs be turned into queens? A magnitude used by the core only as a column (or only as a row) is the end of a path of pairs, and every path has to join
    a column end to a row end. With m ends of each sort a random linking does it with probability m!/(1*3*...*(2m-1)): 0.40 for m=3, 0.13 for 5, 0.04 for 7.
    Many endings of one solution help only partly: on board 1101 (m=7) 7 of 10 solutions had no usable ending at all. So few ends are worth a slightly larger span."""
    X={abs(x) for x,_ in Q if x}; Y={abs(y) for _,y in Q if y}; r=1.
    for i in range(1,len(X-Y)+1): r*=i/(2*i-1)
    return r
def lp(k,items,show,w=1):
    """the fractional solution (ocenka2) of every start (U, V, A) -> {number: (span of the multipliers, [(u, v, weight)])}; w processes"""
    f=lambda z:f"{len(z)} {' '.join(map(str,z))}"; R={}; L=[f'{i} {k} {f(U)} {f(V)} {f(A)}\n' for i,(U,V,A) in enumerate(items)]
    def run(part): return subprocess.run([B+'ocenka2',str(show)],input=''.join(part),capture_output=True,text=True).stdout
    with ThreadPoolExecutor(w) as ex: O=list(ex.map(run,[L[i::w] for i in range(w)]))
    for z in (l.split() for o in O for l in o.split('\n') if l):
        j=z.index('-1',3); g=[x for x in map(float,z[j+1:]) if x]
        if g and max(g)-min(g)<1000: R[int(z[0])]=(max(g)-min(g),[(int(z[q]),int(z[q+1]),float(z[q+2])) for q in range(3,j,3)])
    return R
def third(n,lo=2.2,hi=6.5,ways=40,keep=6,w=1):
    """The third kind of lines: p+q=k-1 for the differences and for the sums, one extra pair +-t among the differences and one +-u among the sums, t^2+u^2=R'. Possible only if t and u are
    new lines. With few even lines (t, u even) everything is symmetric about the centre and there is much room. About one board in ten has it.
    The queens on the lines t and u are placed here, as a core of four. They need two free rows each that fit together (a+b=t), and the search, which first fills the far rows with odd pairs, leaves
    free rows that are right only on average: on board 885 the even pairs then failed 10 times of 10. With the four queens in place first nearly every good leftover is completed.
    -> choices; for the sets with few odd lines (t, u odd, empty centre) see third_empty"""
    k=(n-1)//4; out=[]
    for p in range(1,(k-1)//2+1):
        q=k-1-p; N=4*k**3+6*k*k+2*k-4*p*(p+1)*(2*p+1)-2*q*(4*q*q-1)
        if N%3 or not lo*k*k*3<N<hi*k*k*3: continue
        R=N//3; L=[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]
        for t in range(2*p+2,isqrt(R//2)+1,2):
            u=isqrt(R-t*t)
            if u*u!=R-t*t or u%2 or u>2*k: continue
            U,V=L+[t],L+[u]
            if not parity(k,(0,0,0,0,U,V,[])): continue
            W=lp(k,[(U,V,[])],.0005)
            if not W: continue
            C=[]
            for x,y,wt in W[0][1]:
                if x!=t: continue
                for X,Y,z in W[0][1]:
                    if Y!=u or X==x or Y==y: continue
                    Q=[((y-x)//2,(x+y)//2),((Y-X)//2,(X+Y)//2)]; A=[abs(a) for r in Q for a in r]
                    if len(set(A))==4: C.append((wt*z,(t/k,R/k/k,(t,-t,u,-u),Q+[(-a,-b) for a,b in Q],[a for a in U if a not in (x,X)],[a for a in V if a not in (y,Y)],A)))
            C=[c for _,c in sorted(C,key=lambda c:-c[0])[:ways]]; W=lp(k,[c[4:7] for c in C],2,w)
            out+=[C[i] for i in sorted(W,key=lambda i:W[i][0])[:keep]]
    return [c for c in out if parity(k,c)]
THIRD=float(os.environ.get('THIRD','75'))                                     # below this span the third kind is used alone
MC=float(os.environ.get('MC','8')) if os.path.exists(B+'yadro_mc') else 0          # seconds of local search for larger cores
ENDS=float(os.environ.get('ENDS','4'))                                         # what a loose end costs, in units of the span: board 1201 lost 20 complete solutions with 5 ends, then the 5th one with 4 ends gave queens
READY=all(os.path.exists(B+x) for x in ('linii','mesta','uzly','ocenka2'))
def third_empty(n,w=1,shapes=60,ways=12,keep=6):
    """The third kind of lines with few odd lines: t and u odd, the queen in the centre replaced by the eleven queens of zamena.txt in natural places, and four queens on the lines t and u.
    Board 1265: span 49 instead of 138 without this kind, board 1301: 60 instead of 82. -> choices"""
    k=(n-1)//4; o=subprocess.run([B+'linii',str(n),str(w),'0.3','7','third','1'],capture_output=True,text=True).stdout; l=o.split('\n')
    if len(l)<2 or not l[0]: return []
    h=l[0].split(); p,t,u=int(h[1]),int(h[2]),int(h[4]); q=k-1-p; L=[2*i for i in range(1,p+1)]+[2*i-1 for i in range(1,q+1)]; U0,V0=L+[t],L+[u]; T=[]; C=[]
    for z in (z.split() for z in subprocess.run([B+'mesta',str(n),H+'/zamena.txt','20','300'],input=o,capture_output=True,text=True).stdout.split('\n') if z):
        v=list(map(int,z[4:])); P=[(v[i],v[i+1]) for i in range(0,len(v),2)]; d={abs(y-x) for x,y in P}; s={abs(x+y) for x,y in P}
        if t in d or u in s or not d-{0}<=set(U0) or not s-{0}<=set(V0): continue
        U=[a for a in U0 if a not in d]; V=[a for a in V0 if a not in s]; A=[abs(x) for x,_ in P if x>0]+[abs(y) for _,y in P if y>0]
        if len(U)==len(V) and parity(k,(0,0,0,0,U,V,A)): T.append((float(z[1])+2*log(turns(P)),P,U,V,A))
    T=sorted(T,key=lambda x:-x[0])[:shapes]; W=lp(k,[x[2:5] for x in T],.0005,w); single=lambda Q:all(len(set(z))==len(Q) for z in ([x for x,_ in Q],[y for _,y in Q],[y-x for x,y in Q],[x+y for x,y in Q]))
    for i in sorted(W,key=lambda i:W[i][0]-ENDS*log(turns(T[i][1])))[:8]:
        _,P,U,V,A=T[i]; c=[]
        for x,y,a in W[i][1]:
            if x!=t: continue
            for X,Y,b in W[i][1]:
                if Y!=u or X==x or Y==y: continue
                Q=[((y-x)//2,(x+y)//2),((Y-X)//2,(X+Y)//2)]; M=[abs(e) for r in Q for e in r]
                if len(set(M))==4: c.append((a*b,(t/k,(t*t+u*u)/k/k,(t,-t,u,-u),Q+[(-e,-f) for e,f in Q]+P,[e for e in U if e not in (x,X)],[e for e in V if e not in (y,Y)],A+M)))
        C+=[e for e in (e for _,e in sorted(c,key=lambda e:-e[0])[:4*ways]) if single(e[3]) and parity(k,e)][:ways]
    W=lp(k,[c[4:7] for c in C],2,w); return [C[i] for i in sorted(W,key=lambda i:W[i][0]-ENDS*log(turns(C[i][3])))[:keep]]
def lines(n,w,kind,m,window=('0.3','7')):
    k=(n-1)//4; raw=subprocess.run([B+'linii',str(n),str(w),*window,kind,str(m)],capture_output=True,text=True).stdout; o=raw.strip().split('\n'); out=[]
    for h,v in zip(o[::2],o[1::2]): h=h.split(); v=list(map(float,v.split())); out.append((float(h[0]),kind,int(h[1]),tuple(map(int,h[2:])),v[:2*k+1],v[2*k+1:4*k+2],v[4*k+2:],h,v))
    return out
def starts(n,w,sets=4,sec=3,rate=60):
    """-> [(span, choice)], the roomiest first; a choice has the form of pravilo.choices"""
    k=(n-1)//4; new=third(n,w=w)+third_empty(n,w)
    if new:                                                                      # the third kind of lines alone, when it leaves room enough
        W=lp(k,[c[4:7] for c in new],2,w); R=sorted(((W[i][0],new[i]) for i in W),key=lambda r:r[0]-ENDS*log(turns(r[1][3])))
        if R and R[0][0]<THIRD: return R
    L=sorted(lines(n,w,'centre',sets)+lines(n,w,'empty',sets),key=lambda l:l[0])[:sets]; usual=4.1; box=lambda Q:({abs(x) for x,_ in Q},{abs(y) for _,y in Q},{abs(y-x) for x,y in Q},{abs(x+y) for x,y in Q}); f=lambda z:f"{len(z)} {' '.join(map(str,z))}"
    def cores(a):
        (r,kind,p,e,lu,lv,lm,_,_),m=a; q=k-p; o=subprocess.run([B+'uzly',str(m),'3000']+(['7',str(sec)] if m==5 else []),input=' '.join(map(str,(0,k,2*p+2,2*q+1,2*p,2*q-1,*e))),capture_output=True,text=True).stdout; R=[]
        for z in (list(map(int,l.split())) for l in o.split('\n') if l): Q=[(z[j],z[j+1]) for j in range(1,len(z),2)]; R.append((usual*len(Q)+sum(lu[abs(y-x)]+lv[abs(x+y)]+lm[abs(x)]+lm[abs(y)] for x,y in Q),Q))
        return R
    def climbed(a):                                                             # yadro_mc: larger cores by local search, MC seconds each; board 1277: span 213 instead of 298
        (r,kind,p,e,lu,lv,lm,_,_),m=a; q=k-p; o=subprocess.run([B+'yadro_mc',str(m),str(MC),'1','7','400'],input=' '.join(map(str,(k,2*p+2,2*q+1,2*p,2*q-1,*e,*lu,*lv,*lm))),capture_output=True,text=True).stdout; R=[]
        for z in (l.split() for l in o.split('\n') if l): v=list(map(int,z[1:])); Q=[(v[j],v[j+1]) for j in range(0,len(v),2)]; R.append((float(z[0])-2*log(turns(Q)),Q))
        return R
    def middles(l):
        if l[1]!='empty': return [(0,[])]
        o=subprocess.run([B+'mesta',str(n),H+'/zamena.txt','20','300'],input=' '.join(l[7])+'\n'+' '.join(map(str,l[8]))+'\n',capture_output=True,text=True).stdout; R=[]
        for z in (x.split() for x in o.split('\n') if x): v=list(map(int,z[4:])); R.append((float(z[1])+usual*len(v)/2,[(v[i],v[i+1]) for i in range(0,len(v),2)]))
        return R
    out=[]
    with ThreadPoolExecutor(w) as ex:
        K=list(ex.map(cores,[(l,m) for l in L for m in (2,3,4,5)])); M=list(ex.map(middles,L)); X=list(ex.map(climbed,[(l,m) for l in L for m in (5,6,7)])) if MC else []
        for i,l in enumerate(L):
            C=sorted((c for r in K[4*i:4*i+4]+X[3*i:3*i+3] for c in r),key=lambda c:-c[0]-2*log(turns(c[1])))[:240 if X else 80]; had=set(); G=[(s,Q,box(Q)) for s,Q in M[i]]; mine=[]
            for s,Q in C:
                b=box(Q)
                for t,P,d in G:
                    if any(x&y for x,y in zip(b,d)): continue
                    c=start(k,l[2],l[3],Q+P)
                    if not c: continue
                    key=(tuple(sorted(c[4])),tuple(sorted(c[5])),tuple(sorted(c[6])))                # the same numbers are the same start
                    if key in had: continue
                    had.add(key)
                    if parity(k,c): mine.append((s+t+2*log(turns(Q+P)),len(mine),c))
            out+=sorted(mine,reverse=True)[:rate]
        def span(z):
            c=z[2]; o=subprocess.run([B+'ocenka2','2'],input=f'0 {k} {f(c[4])} {f(c[5])} {f(c[6])}\n',capture_output=True,text=True).stdout.split(); g=[x for x in map(float,o[4:]) if x]
            return (max(g)-min(g),c) if g and max(g)-min(g)<1000 else None
        out+=[(0,0,c) for c in new]
        return sorted((r for r in ex.map(span,out) if r),key=lambda r:r[0]-ENDS*log(turns(r[1][3])))
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        t=time.time(); R=starts(n,int(sys.argv[2])); print(n,'starts',len(R),'spans',[round(r[0]) for r in R[:5]],*(['centre','empty' if any(x==0 for x,_ in R[0][1][3]) else 'queen','core of',len(R[0][1][3]),'turns %.2f'%turns(R[0][1][3]),'R/k2 %.2f'%R[0][1][1]] if R else []),'%.0fs'%(time.time()-t),flush=True)

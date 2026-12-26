"""Boards n=4k+1, quarter-turn symmetry outside a small knot. Start: a half-turn symmetric line set, or a knot of 4 or 6 queens that carries
four unpaired excess sums (CORE=4 or CORE=4,6). Then chains and a cycle (uzly90) or long chains (vstrecha, LONG=1) or knots assembled from parts (sborka, default for CORE), estimate, search (skachki90).
usage: povorot.py n,n,... knot_seconds search_seconds workers seed [T] [searches per board] [round: other seeds for the search, same knots]        ALL=1 repeats boards already solved"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from nabory import sets, req
from reshatel import place, candidates
from yadra90 import load
CORES=load()
from poisk import covers
from obzor import second, name
run=lambda a,i:subprocess.run(a,input=i,capture_output=True,text=True).stdout
def estimate(k,items):
    """items: (U,V,A) -> [(lnN,residual)]"""
    r=run([B+'/ocenka'],'\n'.join(f"{i} {k} {len(U)} {' '.join(map(str,U))} {len(V)} {' '.join(map(str,V))} {len(A)} {' '.join(map(str,A))}" for i,(U,V,A) in enumerate(items)))
    return [tuple(map(float,l.split()[1:])) for l in r.strip().split('\n') if l]
def turnsets(n):
    """half-turn symmetric line sets with a fractional solution: (difference labels, sum labels, excess); mirror images are listed once"""
    k=(n-1)//4; S=[(req(s[0],s[1])+s[4],req(s[2],s[3])+s[5],(s[4],s[5])) for s in sets(k,0) if len(s[4])!=1 or s[4][0]<=s[5][0]]
    if not S: return []
    F=[s+([],[]) for s,(e,r) in zip(S,estimate(k,[(U,V,[]) for U,V,_ in S])) if r<.0005]; o=os.environ.get("ONLY"); return [F[int(o)]] if o else F
def coresets(n,ms,most=int(os.environ.get("MOST","12"))):
    """the same for a first knot of 4 or 6 queens: (U,V,excess,queens,magnitudes it uses)"""
    if ms==(2,) and str(n) in CORES: return [(U,V,q4,[tuple(x) for x in Q],A) for e,o,q4,Q,U,V,A in CORES[str(n)]][:most]
    return [(U,V,q4,Q,A) for e,(o,q4,Q,U,V,A) in candidates(n,ms)[:most]]
def fits(Q,P):
    """can the knot pairs be oriented so that no magnitude is a column twice or a row twice?"""
    adj={}; [adj.setdefault(m,[]).append(i) for i,(u,v) in enumerate(P) for m in ((u+v)//2,abs(u-v)//2)]
    X={abs(x) for x,_ in Q}; Y={abs(y) for _,y in Q}
    for m in X-Y:                                                      # m still needs a row: follow the chain, it must end at one that needs a column
        i=None
        while True:
            j=next((j for j in adj.get(m,[]) if j!=i),None)
            if j is None: break
            i=j; u,v=P[i]; a,b=(u+v)//2,abs(u-v)//2; m=b if m==a else a
        if m in X or m not in Y: return False
    return True
def parse(k,s,l):
    """-> knot pairs (u,v), remaining labels, magnitudes used by the knot"""
    segs=[]; 
    for x in l[1:]:
        if x in (-1,-2) or not segs: segs.append([])
        if x>=0: segs[-1].append(x)
    P=[(g[i+1],g[i]) for g in segs for i in range(len(g)-1)]; used={x for g in segs for x in g}
    com=set(s[0])&set(s[1]); return P,sorted(com-used),sorted({m for u,v in P for m in ((u+v)//2,abs(u-v)//2)}|set(s[4]))
def knots(n,s,sec,seed,limit=400,cs=range(1,11),want=60):
    k=(n-1)//4; U,V,_,Q,A=s; out={}
    for c in cs:
        if (len(U)-c)%2: continue
        for l in run([B+'/uzly90',str(c),str(c),str(sec),str(limit),str(seed),'1'],' '.join(map(str,[k,len(U)]+U+[len(V)]+V+[len(A)]+A))).split('\n'):
            if l.strip() and l[0].isdigit():
                P,L,M=parse(k,s,list(map(int,l.split())))
                if fits(Q,P): out.setdefault((tuple(L),tuple(M)),P)
        if len(out)>=want: break
    K=[(P,L,M) for (L,M),P in out.items()]
    if not K: return 0,[]
    E=estimate(k,[(list(L),list(L),[m for m in M for _ in (0,1)]) for _,L,M in K])
    return len(K),sorted(((e/2,s)+x for (e,r),x in zip(E,K) if r<.0005),key=lambda z:-z[0])
def longknots(n,s,sec,seed,w,combos=((3,8),(2,8),(1,10),(2,10),(3,10),(4,8),(4,10),(3,12),(2,12)),want=8,thr='0.001'):
    """long chains made only of pairs that carry weight in the fractional solution; uses all w threads"""
    k=(n-1)//4; U,V,_,Q,A=s; J=' '.join(map(str,[k,len(U)]+U+[len(V)]+V+[len(A)]+A)); al=run([B+'/ocenka','1',thr],'0 '+J).split()[3:]; K={}; good=[]; tried=0
    for i,j in combos:
        if (len(U)-i-j)%2: continue
        K={}
        for l in run([B+'/vstrecha',str(i),str(j),str(sec),'400',str(seed),str(w)],J+' '+' '.join(al)).split('\n'):
            if l.strip():
                P,L,M=parse(k,s,list(map(int,l.split()))); tried+=1
                if fits(Q,P): K.setdefault((tuple(L),tuple(M)),P)
        T=[(P,L,M) for (L,M),P in K.items()]
        if T: good+=[(e/2,s)+x for (e,r),x in zip(estimate(k,[(list(L),list(L),[m for m in M for _ in (0,1)]) for _,L,M in T]),T) if r<.0005]
        if len(good)>=want: break
    return tried,sorted(good,key=lambda z:-z[0])
def partknots(n,s,sec,seed,w=1,most=int(os.environ.get('PARTS','240')),thr='0.0003'):
    """knots assembled from a core, short paths and closing cycles (sborka.cpp)"""
    k=(n-1)//4; U,V,_,Q,A=s; J=' '.join(map(str,[k,len(U)]+U+[len(V)]+V+[len(A)]+A)); al=run([B+'/ocenka','1',thr,'w'],'0 '+J).split()[3:]; K={}
    for l in run([B+'/sborka',str(most),str(sec),str(seed),os.environ.get('PAIRS','8'),str(w)],J+' '+' '.join(al)).split('\n'):
        if l.strip():
            P,L,M=parse(k,s,list(map(int,l.split())))
            if fits(Q,P): K.setdefault((tuple(L),tuple(M)),P)
    T=[(P,L,M) for (L,M),P in list(K.items())[:most]]
    if not T: return 0,[]
    part=lambda j:list(zip(estimate(k,[(list(L),list(L),[m for m in M for _ in (0,1)]) for _,L,M in T[j::w]]),T[j::w])) if T[j::w] else []
    with ThreadPoolExecutor(w) as ex: E=[x for y in ex.map(part,range(w)) for x in y]
    return len(K),sorted(((e/2,s)+x for (e,r),x in E if r<.0005),key=lambda z:-z[0])
KN=H+'/../zhurnal/uzly90.json'
def cached(n,s,sec,seed,w):
    """partknots with the 12 roomiest usable knots of every set kept in zhurnal/uzly90.json (RENEW=1 repeats the work)"""
    key=f"{n} {s[2]} {s[3]} {os.environ.get('PAIRS','8')} {seed}"; D=json.load(open(KN)) if os.path.exists(KN) else {}
    if key not in D or os.environ.get('RENEW'):
        m,K=partknots(n,s,sec,seed,w); D[key]=[m,len(K),[[e,P,L,M] for e,_,P,L,M in sorted(K,key=lambda x:-x[0]/len(x[3]))[:12]]]; json.dump(D,open(KN+'.tmp','w')); os.replace(KN+'.tmp',KN)
    m,u,K=D[key]; return m,[(e,s,[tuple(p) for p in P],L,M) for e,P,L,M in K]
def attempt(n,c,seed,sec,T):
    k=(n-1)//4; _,s,P,L,M=c; r=run([B+'/skachki90',str(seed),str(sec),T,os.environ.get('ETA','0.02')],' '.join(map(str,[len(L),*L,*(m for m in range(1,k+1) if m not in M)]))).split('\n')
    if not r[0].startswith('FOUND'): return None,r[0]
    O=[tuple(map(int,l.split())) for l in r[1:] if l.strip()]; return place(k,s[3],P+O+[(v,u) for u,v in O]),r[0]
if __name__=='__main__':
    Ns=[n for n in map(int,sys.argv[1].split(',')) if os.environ.get('ALL') or not os.path.exists(name(n))]; ks,sec,w,seed=float(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]); T=sys.argv[6] if len(sys.argv)>6 else '0.7'; per=int(sys.argv[7]) if len(sys.argv)>7 else 4; rnd=int(sys.argv[8]) if len(sys.argv)>8 else 0; t=time.time()
    with ThreadPoolExecutor(w) as ex:
        core=tuple(int(x)//2 for x in os.environ.get('CORE','').split(',') if x); S={n:s for n,s in zip(Ns,ex.map((lambda n:coresets(n,core)) if core else turnsets,Ns))}; J=[(n,s) for n in Ns for s in S[n]]; tasks=[]; pool={}; dens=lambda x:-x[0]/len(x[3])
        for (n,s),(m,K) in zip(J,(longknots(*a,ks,seed,w) for a in J) if os.environ.get('LONG') else (cached(*a,ks,seed,w) for a in J) if core or os.environ.get('PARTS') else ex.map(lambda a:knots(*a,ks,seed),J)):
            print(n,s[2],s[3],'knots',m,'usable',len(K),'lnN/size',[(round(x[0]/len(x[3]),2),len(x[3])) for x in sorted(K,key=dens)[:3]],'%.0fs'%(time.time()-t),flush=True); pool.setdefault(n,[]).extend(K)
        for n,K in pool.items(): tasks+=[(i,n,c) for i,c in enumerate((sorted(K,key=dens)*per)[:per])]        # the roomiest knots of the board, over all cores
        print('no line set:',[n for n in Ns if not S[n]]); done=set(); best={}
        def one(z): i,n,c=z; return z,((None,'skip') if n in done else attempt(n,c,seed+1000*i+n+1000000*rnd,sec,T))
        for f in as_completed([ex.submit(one,z) for z in sorted(tasks,key=lambda z:z[:2])]):
            (i,n,c),(q,r)=f.result()
            if q is None:
                if r!='skip': best.setdefault(n,[]).append(r)
                continue
            ok=bool(q) and len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
            if n not in done: print(n,'FOUND',r,'knot',c[2],'excess',c[1][2],'both checks',ok,'%.0fs'%(time.time()-t),flush=True)
            if ok:
                done.add(n)
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':seed+1000*i+n+1000000*rnd,'method':'quarter turn outside a knot','excess':c[1][2],'core':c[1][3],'knot':c[2],'queens':sorted(q)},open(name(n),'w'))
    for n in Ns:
        if n not in done and n in best: print(n,'not found:',*best[n],sep='\n   ')
    print('found',len(done),'wall %.0fs'%(time.time()-t))

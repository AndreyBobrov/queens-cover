"""Boards n=4k+1 with half-turn symmetry outside a small core, search without rejected moves (skachki2).
Starts: symmetric line sets (no core) and cores of 4, 6, 8 queens with the centre queen (reshatel.candidates).
usage: polovina.py n,n,... seconds workers seed [T] [eta] [searches per board] [core sizes, default 0,4,6,8; 0 = symmetric set]     ALL=1 repeats solved boards"""
import json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from reshatel import place, candidates
from povorot import turnsets, CORES
from poisk import covers
from obzor import second, name
def starts(n,m,w,cap):
    """symmetric sets (m=0) or usable cores of 2m queens: [(label, core queens, U, V, A)]"""
    if m==0: return [(f'symmetric {s[2]}',[],s[0],s[1],[]) for s in turnsets(n)]
    if m==2 and str(n) in CORES: return [(f'core 4 excess {q}',[tuple(x) for x in Q],U,V,A) for e,o,q,Q,U,V,A in CORES[str(n)]]
    return [(f'core {2*m} excess {q}',Q,U,V,A) for e,(o,q,Q,U,V,A) in candidates(n,(m,),w,cap)]
LIVE=set(); STOP=set()
def finish(n):
    """a placement for board n is known: end its other searches"""
    STOP.add(n)
    for m,p in list(LIVE):
        if m==n: p.terminate()
def search(n,args,inp):
    p=subprocess.Popen(args,stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); LIVE.add((n,p))
    if n in STOP: p.terminate()
    try: return p.communicate(inp)[0].split('\n')
    except BrokenPipeError: return ['']
    finally: LIVE.discard((n,p))
HINT={}; LOCK=__import__('threading').Lock()
def hint(k,U,V,A):
    """allowed pairs and starting multipliers for skachki2, from the fractional solution; kept for every start"""
    key=(k,tuple(U),tuple(V),tuple(A))
    with LOCK: lock=HINT.setdefault(key,[__import__('threading').Lock(),None])
    with lock[0]:
        if lock[1] is None:
            al=subprocess.run([B+'/ocenka','1','0.001','m'],input=f"0 {k} {len(U)} {' '.join(map(str,U))} {len(V)} {' '.join(map(str,V))} {len(A)} {' '.join(map(str,A))}",capture_output=True,text=True).stdout.split()[3:]; i=al.index('-1')
            lock[1]=f"{i//3} "+' '.join(f'{al[j]} {al[j+1]}' for j in range(0,i,3))+' '+' '.join(al[i+1:])
    return lock[1]
def small(k,U,V,A):
    """mean use of every magnitude by the pairs of the smaller parity class, for chasti; kept together with the hints"""
    key=('s',k,tuple(U),tuple(V),tuple(A))
    with LOCK: lock=HINT.setdefault(key,[__import__('threading').Lock(),None])
    with lock[0]:
        if lock[1] is None:
            al=subprocess.run([B+'/ocenka','1','0.001','w'],input=f"0 {k} {len(U)} {' '.join(map(str,U))} {len(V)} {' '.join(map(str,V))} {len(A)} {' '.join(map(str,A))}",capture_output=True,text=True).stdout.split()[3:]; s=[0.]*(k+1); par=0 if 2*sum(x%2 for x in U)>len(U) else 1
            for j in range(0,len(al),3):
                u,v,w=int(al[j]),int(al[j+1]),float(al[j+2])
                if u%2==par: s[(u+v)//2]+=w; s[abs(u-v)//2]+=w
            lock[1]=' '.join('%.3f'%x for x in s[1:])
    return lock[1]
PEEL=os.environ.get('PEEL','1')!='0' and os.path.exists(B+'/chasti_peel')          # three stages (Gemini's chasti_peel) instead of two
PARTS=int(os.environ.get('TWO','450'))                                      # from this size on the pairs are placed in two parts (chasti)
def heat2(n): return str(round(min(.5,max(.39,.55-(n-400)*.0006)),3))
def heat(n): return str(round(min(.65,max(.42,.65-(n-400)*.0008)),3))
CARD=os.environ.get('CARD','1')!='0' and os.path.exists(B+'/karta')
THREE=CARD and PEEL and os.path.exists(B+'/karta3')                             # the three-stage search on the card, with processor threads of its own
FOUR=THREE and os.path.exists(B+'/karta4') and os.environ.get('CARD4','1')!='0'   # Gemini's karta4: the same search, much faster on tight boards; it takes all threads
HELP=int(os.environ.get('HELP','12' if FOUR else '9'))                                        # their number
def card(n,S,seed,sec,T,eta,tell):
    """the graphics card as one more searcher (karta; for large boards karta3, three stages, or karta2, two parts): 24 chains on each start in turn; tell(start, queens, text) returns True when the board is done"""
    k=(n-1)//4; end=time.time()+sec; i=0
    while (left:=end-time.time())>2 and n not in STOP:
        s=S[i%len(S)]; _,Q,U,V,A=s; i+=1; three=THREE and n>=PARTS; two=not three and n>=PARTS and os.path.exists(B+'/karta2'); run=str(min(left,max(25,sec/len(S))))
        p=subprocess.Popen([B+('/karta4' if FOUR else '/karta3'),str(seed+i),run,'24','800',str(HELP)] if three else [B+'/karta2',str(seed+i),run,heat2(n) if T=='auto' else T,'0.03','24','800','0.9','600000','0.2'] if two else [B+'/karta',str(seed+i),run,heat(n) if T=='auto' else T,eta,'24','1000'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,text=True,env=dict(os.environ,MORE='1',VAR='200') if three else None); LIVE.add((n,p))
        if n in STOP: p.terminate()
        try:
            p.stdin.write(' '.join(map(str,[len(U)]+U+V+[len(A)]+A))+('\n' if three else ' '+hint(k,U,V,A)+(' '+small(k,U,V,A) if two else ''))); p.stdin.close(); head=None; pairs=[]
            for l in p.stdout:
                l=l.strip()
                if l.startswith('FOUND'): head=l; pairs=[]
                elif l and head: pairs.append(tuple(map(int,l.split())))
                elif head:
                    q=place(k,Q,pairs)
                    if q and tell(s,q,f'graphics card, {head}, seed {seed+i}'): return
                    head=None
                elif l=='NONE': break                                   # nothing from this start: take the next one
                else: return                                            # the card or the driver is not usable
        except BrokenPipeError: pass
        finally: p.terminate(); p.wait(); LIVE.discard((n,p))
def attempt(n,s,seed,sec,T,eta):
    k=(n-1)//4; _,Q,U,V,A=s; t=time.time(); j=0; last=None; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A))+' '+hint(k,U,V,A); parts=n>=PARTS and os.path.exists(B+'/chasti'); auto=T=='auto'; T=heat(n) if auto else T
    if parts: inp+=' '+small(k,U,V,A); T=heat2(n) if auto else T
    while (left:=sec-(time.time()-t))>.05:
        r=search(n,([B+'/chasti_peel',str(seed+j),str(left)] if PEEL else [B+'/chasti',str(seed+j),str(left),T,'0.03','0.9','600000','0.2']) if parts else [B+'/skachki2',str(seed+j),str(left),T,eta],inp); last=r[0]
        if n in STOP: return None,'skip'
        if not last.startswith('FOUND'): return None,last
        q=place(k,Q,[tuple(map(int,l.split())) for l in r[1:] if l.strip()])
        if q: return q,f'{last} total {time.time()-t:.1f}s attempts {j//100000+1} seed {seed+j}'
        j+=100000                                                       # rows and columns could not be told apart: another solution
    return None,'orientation: '+str(last)
if __name__=='__main__':
    a=sys.argv; Ns=[n for n in map(int,a[1].split(',')) if os.environ.get('ALL') or not os.path.exists(name(n))]; sec,w,seed=float(a[2]),int(a[3]),int(a[4]); T=a[5] if len(a)>5 else 'auto'; eta=a[6] if len(a)>6 else '0.03'; per=int(a[7]) if len(a)>7 else 12; ms=[int(x)//2 for x in (a[8] if len(a)>8 else '0,4,6,8').split(',')]; done=0
    for n in Ns:
        t=time.time(); ok=False; best=[]; log=[]
        for m in ms:                                                        # simple starts first; the next kind only if they fail
            S=starts(n,m,w,int(os.environ.get('CAP','150'))); log.append(f'{2*m}:{len(S)}')
            if not S: continue
            with ThreadPoolExecutor(w) as ex:
                def one(i): return i,((None,'skip') if ok else attempt(n,S[i%len(S)],seed+1000*i+n,sec,T,eta))
                for f in as_completed([ex.submit(one,i) for i in range(per)]):
                    i,(q,r)=f.result()
                    if q is None:
                        if r!='skip': best.append(S[i%len(S)][0]+': '+r)
                        continue
                    good=len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
                    if not ok: print(n,'FOUND',S[i%len(S)][0],r,'both checks',good,'starts',*log,'%.0fs'%(time.time()-t),flush=True)
                    if good:
                        ok=True; finish(n)
                        if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':seed+1000*i+n,'method':'half turn, search without rejected moves','start':S[i%len(S)][0],'core':S[i%len(S)][1],'queens':sorted(q)},open(name(n),'w'))
            if ok: break
        done+=ok
        if not ok: print(n,'not found, starts',*log,'%.0fs'%(time.time()-t),*best[:4],sep='\n   ',flush=True)
    print('found',done,'of',len(Ns))

"""Better starts for tight boards, as a process of its own beside the search.
The span of the lines alone (linii) is what a board allows; the core, the few queens that take the four extra diagonals, usually adds something, and on some boards very much (1277: lines 120, start 298).
For every board: the lines, then cores by local search (yadro_mc) for the sets of lines that can still beat the best start known, first the cheap sizes, longer where the gap is large.
Results: zhurnal/nachala/n.pkl (starts, the roomiest first, read by noch.py with PREP), zhurnal/tesnota.txt ("n span"), zhurnal/linii.txt ("n span-of-the-lines").
usage: luchshe.py n,n,... threads [seconds per size=10] [skip boards whose lines are tighter than=175] [stop when the start is within so much of the lines=8]
SEND=command: run after every improvement with the number of the board as argument"""
import os, pickle, subprocess, sys, time
from math import log
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); Z=H+'/../zhurnal/'
import nachala as N
from nachala import B, ThreadPoolExecutor, lp, parity, start, turns
cost=lambda z:z[0]-N.ENDS*log(turns(z[1][3]))
def note(f,n,x): open(Z+f,'a').write(f'{n} {x:.1f}\n')
def lines(n,W,sets=8):
    os.makedirs(Z+'linii',exist_ok=True); f=Z+f'linii/{n}.pkl'
    if os.path.exists(f): return pickle.load(open(f,'rb'))
    L=sorted(N.lines(n,W,'centre',sets)+N.lines(n,W,'empty',sets),key=lambda l:l[0])[:sets]; pickle.dump(L,open(f,'wb')); note('linii.txt',n,L[0][0] if L else 9999); return L
def done(runs,m):
    """is a size exhausted: independent searches ended at the best core known, twice for up to 12 queens (nearly all of them can be listed), four times for more (two searches often stop at the same middling core)"""
    v=[r for r in runs if r is not None]
    return sum(abs(r-max(v))<.02 for r in v)>=(2 if m<=6 else 4) if v else len(runs)>=2
def middles(n,l):
    if l[1]!='empty': return [(0,[])]
    o=subprocess.run([B+'mesta',str(n),H+'/zamena.txt','20','300'],input=' '.join(l[7])+'\n'+' '.join(map(str,l[8]))+'\n',capture_output=True,text=True).stdout; R=[]
    for z in (x.split() for x in o.split('\n') if x): v=list(map(int,z[4:])); R.append((float(z[1])+4.1*len(v)/2,[(v[i],v[i+1]) for i in range(0,len(v),2)]))
    return sorted(R,key=lambda r:-r[0])[:60]
def climb(n,l,m,sec,W,seed,spans,top=48):
    """the starts from the best cores of 2m queens for the lines l; spans: what has been rated before (it is not rated again) -> new starts, weight of the best core, best span of a known start met again"""
    k=(n-1)//4; r,kind,p,e,lu,lv,lm,_,_=l; q=k-p; o=subprocess.run([B+'yadro_mc',str(m),str(sec),str(W),str(seed),'2000'],input=' '.join(map(str,(k,2*p+2,2*q+1,2*p,2*q-1,*e,*lu,*lv,*lm))),capture_output=True,text=True); early=float(o.stderr.split()[0])<.9*sec if o.stderr.split() else False; o=o.stdout; C=[]
    for z in (x.split() for x in o.split('\n') if x): v=list(map(int,z[1:])); C.append((float(z[0]),[(v[j],v[j+1]) for j in range(0,len(v),2)]))
    box=lambda Q:({abs(x) for x,_ in Q},{abs(y) for _,y in Q},{abs(y-x) for x,y in Q},{abs(x+y) for x,y in Q}); G=[(s,P,box(P)) for s,P in middles(n,l)]; A=[]
    for w,Q in C[:2000 if kind=='centre' else 150]:
        b=box(Q); A+=[(w+s,Q,P) for s,P,d in G if not any(x&y for x,y in zip(b,d))][:20]
    had=set(); D=[]; again=9999
    for w,Q,P in sorted(A,key=lambda a:-a[0]):
        c=start(k,p,e,Q+P)
        if not c: continue
        key=(tuple(sorted(c[4])),tuple(sorted(c[5])),tuple(sorted(c[6])))
        if key in had: continue
        had.add(key)
        if key in spans: again=min(again,spans[key]); continue
        spans[key]=9999
        if parity(k,c): D.append((key,c))
        if len(D)>=top: break
    R=lp(k,[c[4:7] for _,c in D],2,W); ease=(C[0][0]+max(s for s,_,_ in G)) if C and G else None                # the stand-in for the centre queen counts too (board 1417: core -5, stand-in -19)
    for j in R: spans[D[j][0]]=R[j][0]
    return sorted(((R[j][0],D[j][1]) for j in R),key=cost),ease,again,early
def improve(n,W,sec,most,near):
    t=time.time(); L=lines(n,W); f=Z+f'nachala/{n}.pkl'; os.makedirs(Z+'nachala',exist_ok=True); S=pickle.load(open(f,'rb')) if os.path.exists(f) else []
    if not S and L and L[0][0]<=most:                                            # the usual starts first: they have the small cores (4-8 queens), which are not looked for here; board 1369: 208 with one of them, 298 without
        N.MC=0; S=N.starts(n,W)[:12]
        if S: pickle.dump(S,open(f+'.tmp','wb')); os.rename(f+'.tmp',f); note('tesnota.txt',n,min(z[0] for z in S)); os.environ.get('SEND') and subprocess.run(os.environ['SEND'].split()+[str(n)],capture_output=True)
    if not L or L[0][0]>most: print(time.strftime('%H:%M'),n,'lines',round(L[0][0]) if L else 'all above 400','too tight',flush=True); return
    old=best=min((z[0] for z in S),default=9999); log_=[]; say=lambda *a: print(time.strftime('%H:%M:%S'),*a,flush=True)
    say(f'=== {n}: lines {L[0][0]:.0f}, start {best:.0f}; sets of lines:',*[round(l[0]) for l in L])
    g=Z+f'linii/{n}_bylo.pkl'; was=pickle.load(open(g,'rb')) if os.path.exists(g) else {'spans':{},'runs':{}}      # the memory: spans of all starts rated, and the best weight of every run
    for turn in range(3):                                                        # the second round only where much is still to be gained: twice the time
        for i,l in enumerate(L):
            for m in (5,6,7,8) if turn==0 else (6,7,8,9):
                if best-l[0]<near or l[0]>most+10: continue
                runs=was['runs'].setdefault((i,m),[])
                if done(runs,m): continue
                R,w,again,early=climb(n,l,m,sec*(1+turn)*(2 if m>6 else 1),W,11+17*len(runs)+m,was['spans']); runs+=[w]*(4 if early else 1);      # early: the best core was reached from eight different first cores, the size is exhausted
                pickle.dump(was,open(g,'wb')); x=R[0][0] if R else 9999
                say(f'    {n} set {i+1} (lines {l[0]:.0f}), core of {2*m} queens:',f'span {x:.0f}' if R else 'nothing new',f'(known before: {again:.0f})' if again<9999 else '',f'   <<< better than {best:.0f}' if x<best-.5 else '',f'weight {w:.0f}, best {max(z for z in runs if z is not None):.0f}' if w is not None else '','| this size is exhausted' if done(runs,m) else '')
                if R:
                    S=sorted(S+R[:6],key=cost)[:12]; x=min(z[0] for z in S); log_.append(f'{i}/{2*m}:{R[0][0]:.0f}')
                    if x<best-.5: best=x; pickle.dump(S,open(f+'.tmp','wb')); os.rename(f+'.tmp',f); note('tesnota.txt',n,best); os.environ.get('SEND') and subprocess.run(os.environ['SEND'].split()+[str(n)],capture_output=True)
        if best<130 or best-L[0][0]<20: break
    print(time.strftime('%H:%M'),n,f'lines {L[0][0]:.0f} start {old:.0f} -> {best:.0f}',' '.join(log_),f'{time.time()-t:.0f}s',flush=True)
if __name__=='__main__':
    a=sys.argv
    for n in map(int,a[1].split(',')):
        try: improve(n,int(a[2]),float(a[3]) if len(a)>3 else 10,float(a[4]) if len(a)>4 else 175,float(a[5]) if len(a)>5 else 8)
        except Exception as e: print(n,'ERROR',repr(e)[:300],flush=True)

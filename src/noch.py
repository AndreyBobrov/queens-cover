"""A long unattended run over many boards n = 4k+1. The graphics card (karta4) collects good leftovers all the time, dostroyka completes the best of those seen so far on the other threads.
First every board gets one short visit, in the order given; then the boards that came nearest to a solution are visited again, with other starts and seeds, until the time is up.
usage: noch.py n,n,... hours [first visit, seconds=70] [later visits=150] [seed=1] [threads for karta4: 4, from n = 1500 on 5] [threads for dostroyka: 8 or 7]
SPANMAX=130: boards whose best start has a larger span are passed over (with DFS=2 on an RTX 2080 Ti boards up to a span of about 120 take a minute or two, none above 125 has been solved). PREP=8: the starts are made in advance by 8 threads while the card searches; AIMFRESH=1: every visit finds the aim of stage 1 anew (kept from visit to visit it went too far: the 12th leftover came out 6-7 tighter from the second visit on); FRESH=1: later visits do not take up the leftovers of earlier ones (after a million starts each they are nearly hopeless; new ones have a better chance); WATCH=1: better starts that luchshe.py puts into zhurnal/nachala are taken up at once; SPANMORE=155: boards between SPANMAX and this span are tried when nothing roomier is ready. SPANS=file: the spans found are written there, one line "n span" per board, and a board that is known to be too tight is passed over at once.
FRAC=0.28 with PM=2.3: fewer labels put aside, from a wider pool (0.32 and 2.0-2.08 without).
CHAINS=n: chains on the card (24 suit a small one, a big one takes hundreds); CARD=n: dostroyka uses the card too, with n chains.
One line per visit: good leftovers, main class completed (on how many leftovers), full solutions, and whether one of them gave queens. Every placement is checked twice before it is saved."""
import hashlib, json, os, re, subprocess, sys, tempfile, threading, time, traceback
from math import exp
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build/'
from nachala import starts, turns
from reshatel import place, flips
from poisk import covers
from obzor import second, name
def links(Q):
    """the loose ends of every version of the core, for dostroyka: magnitudes that miss a column, magnitudes that miss a row"""
    out=[]
    for R in flips(Q):
        X={abs(x) for x,_ in R if x}; Y={abs(y) for _,y in R if y}; out+=[len(Y-X),*sorted(Y-X),len(X-Y),*sorted(X-Y)]
    return ' '.join(map(str,[len(flips(Q))]+out))
def visit(n,c,sec,seed,w4,wd,tag='',again=False):
    """-> (solved, good leftovers, main class completed, full solutions)"""
    k=(n-1)//4; _,_,ex,Q,U,V,A=c; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A)); lock=threading.Lock(); st={'ok':False,'sol':0}; t=time.time()
    def save(P,how):
        with lock:
            if st['ok']: return
            st['sol']+=1; q=place(k,Q,P)
            if not q or len(set(q))!=(n+1)//2 or not covers(n,q) or not second(n,q): return
            if not os.path.exists(name(n)):
                f=name(n)+'.tmp'; json.dump({'n':n,'size':len(q),'seed':seed,'method':how,'excess':list(ex),'core':Q,'queens':sorted(q)},open(f,'w')); os.rename(f,name(n))
            st['ok']=True
    def follow(p,how):
        P=None
        for l in p.stdout:
            l=l.strip()
            if l.startswith('FOUND'): P=[]
            elif l and P is not None:
                try: P.append(tuple(map(int,l.split())))
                except ValueError: P=None
            elif P: save(P,how); P=None
            if st['ok']: break
    with tempfile.TemporaryDirectory() as d:
        f=d+'/leftovers'; a=dict(stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        with open(d+'/in','w') as z: z.write(inp)
        share=(os.environ.get('SHARE') or '1,1').split(','); sc=max(15,round(sec*float(share[-1] if again else share[0])))   # SHARE=0.7,0.5: collect for this part of the first visit and of later ones, then the card completes leftovers alone
        ed=dict(os.environ,DUMP=f,MORE='1',VAR='12')
        ed.pop('SHARE',None)                                                      # karta4 has a setting of the same name with another meaning (chains per split)
        kept=f'{H}/../zhurnal/aim/{tag}.ost'                                      # the best leftovers of all visits: how roomy a leftover comes out is pure chance, so the more to choose from the better
        if tag: os.makedirs(H+'/../zhurnal/aim',exist_ok=True)
        aims=[x for x in os.environ.get('AIMS','').split(',') if x]; aim=None      # AIMS=b: the aim computed by karta4 itself for the wide limit of the multipliers, the best so far (65.3 instead of 72.2 on the same seven boards); AIMS=a: the same for the narrow limit, by Gemini (12th leftover 72.2 instead of 76.5 with the strength 0.4, mean of two seeds on seven boards it was not tuned on); AIMS=0,0.4,0.7,1: strengths of the common aim (obshchaya_popravka.txt, the mean of 16 boards); 0: found anew in the visit. Every one is tried, then the one with the roomiest 12th leftover so far, every tenth visit the least tried
        if tag and aims:
            pa=f'{H}/../zhurnal/aim/{n}.vybor'; V_=json.load(open(pa)) if os.path.exists(pa) else {}; seen=lambda x:V_.get(x,[]); tried=sum(len(seen(x)) for x in aims)
            aim=min(aims,key=lambda x:len(seen(x))) if any(not seen(x) for x in aims) or tried%10==9 else min(aims,key=lambda x:sum(seen(x))/len(seen(x)))
            if aim in 'ab': ed.update(AIMAUTO='1' if aim=='a' else '2')                                    # a: shape and strength computed for every split by the formula of Gemini in karta4.cpp
            elif float(aim)>0:
                z=open(H+'/obshchaya_popravka.txt').read().split(); open(d+'/aim','w').write(' '.join(z[:3]+[f'{float(aim)*float(x):.5f}' for x in z[3:]])+'\n'); ed.update(AIMFROM=d+'/aim',AIMMAX='0')
        if tag and not aims and not os.environ.get('AIMFRESH'): ed['AIMFILE']=f'{H}/../zhurnal/aim/{tag}.txt'      # the aim of stage 1 found in one visit serves the next one
        g=subprocess.Popen([B+'karta4',str(seed),str(sc),os.environ.get('CHAINS','24'),'800',str(w4)]+(['96','1600','0','0.72',os.environ['FRAC']] if os.environ.get('FRAC') else []),stdin=open(d+'/in'),env=ed,**a)
        p=subprocess.Popen([B+'dostroyka',f,str(sec),str(wd),os.environ.get('TOP','10' if os.environ.get('DFS') else '24'),'400000','0.45','0.80','0.025',str(seed)],env=dict(os.environ,MORE='1',FOLLOW='1',LINKS=links(Q),VAR=os.environ.get('VAR','80'),**({'ALSO':kept} if tag and not os.environ.get('FRESH') else {})),**a)
        T=[threading.Thread(target=follow,args=(g,'karta4: three stages on the graphics card')),threading.Thread(target=follow,args=(p,'karta4 for the leftovers, dostroyka: long work on the best of them'))]
        for x in T: x.start()
        while any(x.is_alive() for x in T) and time.time()-t<sec+20:
            time.sleep(.3)
            if st['ok'] or (g.poll() is not None and time.time()-t<sec-5 and not (os.path.exists(f) and os.path.getsize(f))): break       # solved, or no leftovers will ever come
        for x in (g,p):
            if x.poll() is None: x.terminate()
        for x in T: x.join(10)
        good=sum(1 for _ in open(f)) if os.path.exists(f) else 0
        if tag and not st['ok'] and os.path.exists(f):
            key=lambda l:float(l.split(' ',3)[2])/2-float(l.rsplit(' L ',1)[1]) if ' L ' in l else 1e9;      # the score of dostroyka.cpp
            L=[l for z in (kept,f) if os.path.exists(z) for l in open(z) if l.startswith('R ') and l.endswith('\n')]; open(kept+'.tmp','w').writelines(sorted(L,key=key)[:100]); os.rename(kept+'.tmp',kept)
        if aim is not None and not st['ok'] and time.time()-t>sec*.8:
            sp=sorted(float(l.split()[2]) for l in open(f) if l.startswith('R ') and len(l.split())>2) if os.path.exists(f) else []; V_.setdefault(aim,[]).append(round(sp[11],1) if len(sp)>11 else 300.); json.dump(V_,open(pa+'.tmp','w')); os.rename(pa+'.tmp',pa)
        early=time.time()-t<sec/2 and not st['ok']                                # a program that refused the task must not look like a hard board
        try: e=p.communicate(timeout=10)[1] or ''
        except Exception: p.kill(); e=''
        try: eg=g.communicate(timeout=10)[1] or ''
        except Exception: g.kill(); eg=''
        if os.environ.get('STAT'):                                                # STAT=file: the statistics that both programs print at the end of a visit, one JSON object per visit
            last=lambda z:(z.strip().split('\n') or [''])[-1]; sp=[]
            if os.path.exists(f): sp=sorted(float(l.split()[2]) for l in open(f) if l.startswith('R ') and len(l.split())>2)
            json.dump({'n':n,'pairs':len(U),'core':len(Q),'turns':round(turns(Q),3),'seconds':round(time.time()-t),'solved':st['ok'],'aim':aim,'solutions':st['sol'],'good':good,'leftover_spans':[round(x) for x in sp[:24]],'collect':last(eg),'complete':[l for l in e.strip().split('\n')[-5:]]},open(os.environ['STAT'],'a')); open(os.environ['STAT'],'a').write('\n')
        if early: raise RuntimeError(f'the search stopped after {time.time()-t:.0f} s, karta4 code {g.returncode}, dostroyka code {p.returncode}')
    m=re.search(r'main class completed (\d+)',e); return st['ok'],good,int(m[1]) if m else 0,st['sol']
def task(c): _,_,ex,Q,U,V,A=c; return ' '.join(map(str,[len(U)]+U+V+[len(A)]+A))
def mark(c): return hashlib.md5(task(c).encode()).hexdigest()[:8]                # the name of a start, whatever its place in the list
def trial(n,S,sec,w4,seed):
    """PROBE=seconds: starts of nearly the same span give quite different leftovers (board 1369: the 12th leftover has 135 with the first start and 102 with the third, which solved it). So every start collects for some
    seconds, the best four once more with another seed, and the starts are sorted by the 12th leftover. Kept in zhurnal/aim/n.proba, so only new starts are tried again -> starts"""
    p=f'{H}/../zhurnal/aim/{n}.proba'; V=json.load(open(p)) if os.path.exists(p) else {}; os.makedirs(H+'/../zhurnal/aim',exist_ok=True)
    def one(c,sd):
        with tempfile.TemporaryDirectory() as d:
            ed=dict(os.environ,DUMP=d+'/l',MORE='1',VAR='12'); ed.pop('SHARE',None)
            q=os.environ.get('AIMS','').split(',')[0]
            if q in ('a','b'): ed['AIMAUTO']='1' if q=='a' else '2'
            subprocess.run([B+'karta4',str(sd),str(sec),os.environ.get('CHAINS','24'),'800',str(w4)]+(['96','1600','0','0.72',os.environ['FRAC']] if os.environ.get('FRAC') else []),input=task(c),text=True,env=ed,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=sec+60)
            sp=sorted(float(l.split()[2]) for l in open(d+'/l') if l.startswith('R ') and len(l.split())>2) if os.path.exists(d+'/l') else []
        V.setdefault(mark(c),[]).append(round(sp[11],1) if len(sp)>11 else 400.); json.dump(V,open(p+'.tmp','w')); os.rename(p+'.tmp',p)
    val=lambda x:sum(V[mark(x[1])])/len(V[mark(x[1])])
    for i,x in enumerate(S):
        if mark(x[1]) not in V: one(x[1],seed+i)
    for x in sorted(S,key=val)[:4]:
        if len(V[mark(x[1])])<2: one(x[1],seed+77)
    T=sorted(S,key=val); print(time.strftime('%H:%M'),n,'starts by trial (place by span: 12th leftover)',' '.join(f'{[id(y) for y in S].index(id(x))+1}:{val(x):.0f}' for x in T),flush=True); return T
if __name__=='__main__':
    a=sys.argv; PROBE=int(os.environ.get('PROBE','0')); MANY=12 if PROBE else 6; end=time.time()+3600*float(a[2]); T1=float(a[3]) if len(a)>3 else 70; T2=float(a[4]) if len(a)>4 else 150; seed=int(a[5]) if len(a)>5 else 1; w4=int(a[6]) if len(a)>6 else 0; wd=int(a[7]) if len(a)>7 else 0; again=os.environ.get('ALL')
    again_=again
    B_={n:{'S':None,'visits':0,'time':0.,'good':0,'done':0,'sol':0,'span':100.} for n in map(int,a[1].split(',')) if again or not os.path.exists(name(n))}; found=[]
    def go(n,sec):
        s=B_[n]; t=time.time()
        if not again_ and os.path.exists(name(n)): print(time.strftime('%H:%M'),n,'solved by another run',flush=True); B_.pop(n,None); return
        try:
            top=float(os.environ.get('SPANMAX','1e9')); note=os.environ.get('SPANS'); known={}
            if note and os.path.exists(note): known={int(z[0]):float(z[1]) for z in map(str.split,open(note)) if len(z)>1 and z[0].isdigit()}
            if s['S'] is None and known.get(n,0)>top: print(time.strftime('%H:%M'),n,f'tight, passed over: span {known[n]:.0f}, known',flush=True); del B_[n]; return
            if s['S'] is None: s['S']=starts(n,max(12,os.cpu_count()-2 if os.environ.get('CHAINS') else 12))[:MANY]
            if not s['S']: print(n,'no starts',flush=True); del B_[n]; return
            if note and n not in known: open(note,'a').write(f"{n} {min(x[0] for x in s['S']):.1f}\n")
            if min(x[0] for x in s['S'])>top: print(time.strftime('%H:%M'),n,f"tight, passed over: span {min(x[0] for x in s['S']):.0f} | starts {time.time()-t:.0f}s",flush=True); del B_[n]; return
            t1=time.time()-t; i=s['visits']%min(len(s['S']),int(os.environ.get('STARTS','2'))); r,c=s['S'][i]; s['span']=min(x[0] for x in s['S']); sd=seed+1000*s['visits']+n; lk=open(os.environ['LOCK'],'w') if os.environ.get('LOCK') else None      # LOCK=file: one user of the card at a time (flock)
            if lk: import fcntl; fcntl.flock(lk,fcntl.LOCK_EX)
            if PROBE and len(s['S'])>1 and not s.get('tried'): s['S']=trial(n,s['S'],PROBE,w4 or 4,sd); s['tried']=True; i=s['visits']%min(len(s['S']),int(os.environ.get('STARTS','2'))); r,c=s['S'][i]
            tag=f'{n}_{mark(c)}' if PROBE else f'{n}_{i+1}'
            ok,good,done,sol=visit(n,c,sec,sd,w4 or (4 if n<1500 else 5),wd or (8 if n<1500 else 7),tag,os.path.exists(f'{H}/../zhurnal/aim/{tag}.txt'))
            if lk: lk.close()
            s['visits']+=1; s['time']+=sec; s['good']+=good; s['done']+=done; s['sol']+=sol
            print(time.strftime('%H:%M'),n,'FOUND' if ok else 'no',f"visit {s['visits']} start {i+1} span {r:.0f} turns {turns(c[3]):.2f} good {good} completed {done} solutions {sol} | starts {t1:.0f}s, all {time.time()-t:.0f}s",flush=True)
            if ok: found.append(n); del B_[n]
        except Exception: print(n,'ERROR',traceback.format_exc().replace('\n',' | ')[-600:],flush=True); s['visits']+=1; s['time']+=1e4
    if os.environ.get('PREP'):                                                  # PREP=threads: the starts of the next boards are made in advance by a thread of their own, so the card never waits for them; they are kept in zhurnal/nachala
        import pickle
        top=float(os.environ.get('SPANMAX','1e9')); more=max(top,float(os.environ.get('SPANMORE','0'))); D=H+'/../zhurnal/nachala/'; os.makedirs(D,exist_ok=True); note=os.environ.get('SPANS'); ready={}; state={'busy':True}
        os.environ['SPANMAX']=str(more)                                         # go() must not throw out the boards kept for idle time
        seen={}
        def prepare():
            first=True
            while time.time()<end:                                              # round and round: luchshe.py may have put a better start there meanwhile
                for n in list(B_):
                    if time.time()>end: break
                    try:
                        f=D+f'{n}.pkl'; at=os.path.getmtime(f) if os.path.exists(f) else 0
                        if n in seen and seen[n]==at: continue
                        known={int(z[0]):float(z[1]) for z in map(str.split,open(note)) if len(z)>1 and z[0].isdigit()} if note and os.path.exists(note) else {}
                        if not at and known.get(n,0)>more: seen[n]=0; print(time.strftime('%H:%M'),n,f'tight, passed over: span {known[n]:.0f}, known',flush=True); continue
                        if at: S=pickle.load(open(f,'rb'))[:MANY]
                        else: S=starts(n,int(os.environ['PREP']))[:MANY]; pickle.dump(S,open(D+f'{n}.tmp','wb')); os.rename(D+f'{n}.tmp',f); at=os.path.getmtime(f)
                        r=min((x[0] for x in S),default=1e9); again=n in seen; seen[n]=at
                        if note and S and known.get(n)!=round(r,1): open(note,'a').write(f'{n} {r:.1f}\n')
                        if r>more: print(time.strftime('%H:%M'),n,f'tight, passed over: span {r:.0f}' if S else 'no starts',flush=True); continue
                        if again: print(time.strftime('%H:%M'),n,f'better start: span {r:.0f}',flush=True); B_[n]['visits']=0; B_[n]['time']=0.
                        B_[n]['S']=S; B_[n]['span']=r; B_[n]['tried']=False; ready[n]=r
                    except KeyError: pass                                        # solved meanwhile
                    except Exception: print(n,'ERROR',traceback.format_exc().replace('\n',' | ')[-400:],flush=True)
                state['busy']=False
                if not os.environ.get('WATCH'): break
                time.sleep(5)
        threading.Thread(target=prepare,daemon=True).start()
        while time.time()<end-20:
            L=[n for n in list(ready) if n in B_]; new=[n for n in L if not B_[n]['visits'] and ready[n]<=top]
            if new: go(min(new,key=ready.get),T1)                                  # the roomiest of the new boards
            elif L: go(min(L,key=lambda n:(B_[n]['time']+T2)*2**(ready[n]/float(os.environ.get('SPANDIV','12')))/(1+3*B_[n]['sol']+B_[n]['done'])),T2)      # SPANDIV=60 shares the time more evenly. Nothing new: the time goes to the hard ones, mostly to the roomier of them and to those that came near
            elif state['busy'] or os.environ.get('WATCH'): time.sleep(1)
            else: break
        print('found',len(found),found,'open',sorted(n for n in ready if n in B_),flush=True); sys.exit()
    for n in list(B_):
        if time.time()>end-T1: break
        go(n,T1)
    while B_ and time.time()<end-T2:                                            # what came nearest: full solutions that did not give queens, completed main classes, good leftovers
        # leftovers alone prove little: board 1517 (span 98) took 14 visits with 60-90 good ones each and not one was completed; a small span promises more
        n=max(B_,key=lambda n:(5*B_[n]['sol']+3*B_[n]['done']+40*exp(-(B_[n]['span']-70)/7))/(B_[n]['time']+60)); go(n,T2)
    print('found',len(found),sorted(found),'open',sorted(B_),flush=True)

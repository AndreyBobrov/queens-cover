"""Stubborn boards n = 4k+1: karta4 on the graphics card collects good leftovers, then dostroyka works long on the few best of them with all threads.
usage: upornye.py n,n,... [seconds on the card=25] [seconds of finishing=40] [starts=4] [seed=1] [threads=12]     ALL=1 repeats solved boards without writing them"""
import json, os, re, subprocess, sys, tempfile, time
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']; B=H+'/../../build/'
from nachala import starts
from reshatel import place
from poisk import covers
from obzor import second, name
def solutions(out):
    for b in out.split('\n\n'):
        l=b.strip().split('\n')
        if l and l[0].startswith('FOUND'): yield [tuple(map(int,x.split())) for x in l[1:]]
if __name__=='__main__':
    a=sys.argv; card,cpu=float(a[2]) if len(a)>2 else 25,float(a[3]) if len(a)>3 else 40; cnt=int(a[4]) if len(a)>4 else 4; seed=int(a[5]) if len(a)>5 else 1; w=a[6] if len(a)>6 else '12'; done=0; Ns=[n for n in map(int,a[1].split(',')) if os.environ.get('ALL') or not os.path.exists(name(n))]
    for n in Ns:
        t=time.time(); k=(n-1)//4; S=starts(n,int(w))[:cnt]; t1=time.time()-t; log=[]; ok=False
        for i,(r,c) in enumerate(S):
            _,_,ex,Q,U,V,A=c; inp=' '.join(map(str,[len(U)]+U+V+[len(A)]+A)); sd=seed+100*i
            def save(P,how):
                q=place(k,Q,P)
                if not q or len(set(q))!=(n+1)//2 or not covers(n,q) or not second(n,q): return False
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':sd,'method':how,'excess':list(ex),'core':Q,'queens':sorted(q)},open(name(n),'w'))
                return True
            with tempfile.TemporaryDirectory() as d:
                f=d+'/leftovers'; o=subprocess.run([B+'karta4',str(sd),str(card),'24','800',w],input=inp,capture_output=True,text=True,env=dict(os.environ,DUMP=f,VAR='50'))
                got=any(save(P,'karta4: three stages on the graphics card') for P in solutions(o.stdout)); g=re.search(r'good (\d+)',o.stderr); log.append(f"span {r:.0f} good {g[1] if g else '?'}"+(' card' if got else ''))
                if not got and os.path.exists(f):
                    # one solution in 1/turns gives queens (nachala.turns), so take them one after another until one does
                    p=subprocess.Popen([B+'dostroyka',f,str(cpu),w,str(2*int(w)),'400000','0.45','0.80','0.025',str(sd)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,env=dict(os.environ,MORE='1')); m=0; P=None
                    for l in p.stdout:
                        l=l.strip()
                        if l.startswith('FOUND'): P=[]
                        elif l and P is not None: P.append(tuple(map(int,l.split())))
                        elif P:
                            m+=1
                            if save(P,'karta4 for the leftovers, dostroyka: long work on the best of them'): got=True; p.terminate(); break
                            P=None
                    e2=p.communicate()[1]; g=re.search(r'main class completed (\d+) \(on (\d+)',e2 or ''); log[-1]+=f' finished {g[1]} on {g[2]} leftovers,' if g else ''; log[-1]+=f' solutions {m}'
            if got: ok=True; break
        done+=ok; print(n,'FOUND' if ok else 'not found','start %.0fs all %.0fs'%(t1,time.time()-t),'|',' ; '.join(log),flush=True)
    print('found',done,'of',len(Ns))

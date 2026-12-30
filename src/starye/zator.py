"""Where does the search get stuck? Runs karta3 for a fixed time on the best start of each board and prints what every stage achieved. New placements are checked and saved.
usage: zator.py n,n,... seconds threads [seed]"""
import json, os, re, subprocess, sys, time
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from nachala import starts
from reshatel import place
from poisk import covers
from obzor import second, name
sec,w=float(sys.argv[2]),int(sys.argv[3]); seed=int(sys.argv[4]) if len(sys.argv)>4 else 1; f=lambda z:f"{len(z)} {' '.join(map(str,z))}"
for n in map(int,sys.argv[1].split(',')):
    k=(n-1)//4; r,c=starts(n,w)[0]; U,V,A=c[4:7]
    p=subprocess.run([H+'/../../build/'+('karta4' if os.path.exists(H+'/../../build/karta4') and os.environ.get('CARD4','1')!='0' else 'karta3'),str(seed),str(sec),'24','800',str(w)],input=f"{len(U)} {' '.join(map(str,U+V))} {f(A)}\n",capture_output=True,text=True,env=dict(os.environ,MORE='1',VAR='200')); pairs=None; done=False; full=0
    for l in p.stdout.split('\n'):
        if l.startswith('FOUND'): pairs=[]
        elif l.strip() and pairs is not None: pairs.append(tuple(map(int,l.split())))
        elif pairs:
            full+=1; q=place(k,c[3],pairs) if not done else None; pairs=None
            if q and len(set(q))==(n+1)//2 and covers(n,q) and second(n,q):
                done=True
                if not os.path.exists(name(n)): json.dump({'n':n,'size':len(q),'seed':seed,'method':'nachala: roomiest lines of both families, cores in natural places','excess':c[2],'core':c[3],'queens':sorted(q)},open(name(n),'w'))
    g=lambda x:(re.search(x,p.stderr) or [0,'?'])[1]
    print(f"{n} span {r:.0f} R/k2 {c[1]:.1f} | solutions {g(r'solutions (\d+)')} in {sec:.0f}s, board {'DONE' if done else 'open'} | leftovers {g(r'hits (\d+)')}, tested {g(r'tested (\d+)')}, feasible {g(r'feasible (\d+)')}, good {g(r'good (\d+)')} | stage 2: card {g(r'on the card (\d+)')} solved {g(r'on the card \d+ .solved (\d+)')}, by hand {g(r'by hand (\d+)')} solved {g(r'by hand \d+ .solved (\d+)')} | card time {g(r'moves/s, (\d+)%')}% + {g(r'stage 2: \S+ moves/s, (\d+)%')}%",flush=True)

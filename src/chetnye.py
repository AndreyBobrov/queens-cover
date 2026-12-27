"""Even boards n = 2k with n/2 queens (see chetnye.cpp). The queen on difference u and sum v becomes the pair (u/2+k, v/2+2k): half the sum of the two numbers is then the row and half their difference the column,
rows and columns fill 1..2k once each, so the search for boards 4k+1 (karta4, dostroyka) takes the task as it is, with every magnitude allowed once.
usage: chetnye.py n seconds threads seed        CHAINS, SBOR, CARD as in noch.py. A placement is checked twice before it is saved."""
import json, os, subprocess, sys, tempfile, threading, time
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build/'
from poisk import covers
from obzor import second, name
def task(n):
    k=n//2; o=subprocess.run([B+'chetnye','test',str(k),'show'],capture_output=True,text=True).stdout.split('\n')[0].split(); z=list(map(int,o)); D,S=z[1:1+k],z[1+k:]
    return k,[u//2+k for u in D],[v//2+2*k for v in S]
def text(n): k,U,V=task(n); return ' '.join(map(str,[k]+U+V+[2*k]+list(range(1,2*k+1))))
def queens(k,P):
    """pairs -> queens on the board 0..2k-1"""
    q=[]
    for a,b in P: u,v=2*(a-k),2*(b-2*k); q.append(((v-u)//2+k-1,(v+u)//2+k-1))
    return sorted(q)
def search(n,sec,threads,seed):
    k,_,_=task(n); found=[]; t=time.time(); w4=max(2,threads//3); env=dict(os.environ,MORE='1',VAR='1')
    def follow(p,how):
        P=None
        for l in p.stdout:
            l=l.strip()
            if l.startswith('FOUND'): P=[]
            elif l and P is not None: P.append(tuple(map(int,l.split())))
            elif P:
                q=queens(k,P); P=None
                if len(set(q))==k and covers(n,q) and second(n,q):
                    if not found and not os.path.exists(name(n)): json.dump({'n':n,'size':k,'seed':seed,'method':'even board, '+how,'queens':[list(x) for x in q]},open(name(n)+'.tmp','w')); os.rename(name(n)+'.tmp',name(n))
                    found.append(q); print(f'{n} FOUND {k} queens after {time.time()-t:.1f}s, {how}',flush=True)
                else: print(n,'a solution of the pairs does not cover the board',flush=True)
                if found: break
    with tempfile.TemporaryDirectory() as d:
        open(d+'/in','w').write(text(n)); f=d+'/leftovers'; a=dict(stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        g=subprocess.Popen([B+'karta4',str(seed),str(sec),os.environ.get('CHAINS','24'),'800',str(w4)],stdin=open(d+'/in'),env=dict(env,DUMP=f),**a)
        p=subprocess.Popen([B+'dostroyka',f,str(sec),str(threads-w4),'24','400000','0.45','0.80','0.025',str(seed)],env=dict(env,FOLLOW='1'),**a)
        T=[threading.Thread(target=follow,args=(g,'karta4')),threading.Thread(target=follow,args=(p,'karta4 and dostroyka'))]
        for x in T: x.start()
        while any(x.is_alive() for x in T) and not found and time.time()-t<sec+15: time.sleep(.2)
        for x in (g,p):
            if x.poll() is None: x.terminate()
        good=sum(1 for _ in open(f)) if os.path.exists(f) else 0; e=[x.communicate()[1] for x in (g,p)]
    print(n,'found' if found else 'not found',f'good leftovers {good}, {time.time()-t:.0f}s |',e[1].strip()[-230:],flush=True); return found
if __name__=='__main__':
    n,sec,w,seed=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); search(n,sec,w,seed)

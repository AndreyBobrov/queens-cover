"""Search with no symmetry. usage: bez_simmetrii.py n kind(00|11) seconds workers seed [T]"""
import json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']; B=H+'/../../build'
from collections import Counter
from nabory import req
from chetverki import feasible as quads
from vidy import feasible, lines, kinds
from poisk import covers
from obzor import second, name
def instances(n,kind):
    k=(n-1)//4; f=lambda L:(lambda C:f"{len(C)} "+' '.join(f'{l} {c}' for l,c in C.items()))(Counter(L))
    if kind=='00':
        R=[2*x for x in range(-k,k+1)]; sg=lambda L:[0]+[z for i in L for z in (2*i,-2*i)]
        return [(q,'x '+' '.join((f(R),f(R),f(sg(req(o[0],o[1]))),f(sg(req(o[2],o[3]))+[2*z for z in q])))) for e,o,q in quads(n)[1]]
    X,Y,_=kinds(k,1,1); return [((c[2],c[5]),'x '+lines(k,X,Y,c)) for e,r,c in feasible(n,1,1)[1] if r<.002 and c[5] and c[2]>=0]
if __name__=='__main__':
    n,kind,sec,w,seed=int(sys.argv[1]),sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5]); T=sys.argv[6].split(',') if len(sys.argv)>6 else ['0.6']
    I=instances(n,kind); par='0' if kind=='00' else '1'
    def go(j):
        q,inp=I[j%len(I)]; return q,T[j%len(T)],seed+j,subprocess.run([B+'/otzhig4',str(seed+j),sec,T[j%len(T)],'0.02',par],input=inp,capture_output=True,text=True).stdout.split('\n')
    with ThreadPoolExecutor(w) as ex:
        for q,t,sd,r in ex.map(go,range(w)):
            print(n,kind,q,'T',t,'seed',sd,r[0],end=' ')
            if r[0].startswith('FOUND'):
                h=(n-1)//2; P=[(int(x)+h,int(y)+h) for x,y in (l.split() for l in r[1:] if l.strip())]; ok=len(set(P))==(n+1)//2 and covers(n,P) and second(n,P); print('both checks',ok,end='')
                if ok and not os.path.exists(name(n)): json.dump({'n':n,'size':len(P),'seed':sd,'method':'no symmetry, kind '+kind,'excess':q,'queens':sorted(P)},open(name(n),'w'))
            print(flush=True)

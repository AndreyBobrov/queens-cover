"""Placements for small odd boards of any kind: line sets from vidy2, search without symmetry (otzhig4).
usage: malye.py n,n,... seconds workers seed"""
import json, os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']; B=H+'/../../build'
from vidy2 import analyse, lines
from poisk import covers
from obzor import second, name
def solve(a):
    n,sec,seed=a; h=(n-1)//2; I=[]
    for q in ('11','00'):                                            # labels are even in these kinds, as otzhig4 needs
        X,Y,tot,good,best=analyse(n,int(q[0]),int(q[1]))
        I+=[(e,q,c,lines(X,Y,c)) for e,c in good if q=='11' or all(z is None or z%2==0 for z in c[2:4]) or c[2] in (c[3],-(c[3] or 0))]
    for e,q,c,l in sorted(I,key=lambda z:-z[0])[:6]:
        for par in (('1',) if q=='11' else ('0',)):
            r=subprocess.run([B+'/otzhig4',str(seed),str(sec),'0.55','0.02',par],input='x '+l,capture_output=True,text=True).stdout.split('\n')
            if r[0].startswith('FOUND'):
                P=[(int(x)+h,int(y)+h) for x,y in (z.split() for z in r[1:] if z.strip())]; ok=len(set(P))==(n+1)//2 and covers(n,P) and second(n,P)
                if ok and not os.path.exists(name(n)): json.dump({'n':n,'size':len(P),'seed':seed,'method':'no symmetry, kind '+q,'extra':c[2:4],'excess':c[4:],'queens':sorted(P)},open(name(n),'w'))
                if ok: return n,'found, kind',q,r[0],'both checks',ok
    return n,'not found among',len(I),'sets'
if __name__=='__main__':
    with ThreadPoolExecutor(int(sys.argv[3])) as ex:
        for r in ex.map(solve,[(n,float(sys.argv[2]),int(sys.argv[4])) for n in map(int,sys.argv[1].split(','))]): print(*r,flush=True)

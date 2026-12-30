"""Boards with the third kind of lines (nachala.third) on one processor thread, without the graphics card.
usage: tretiy.py n,n,... seconds [seed]     seconds per board; its roomiest starts get equal shares, REPEAT=1 repeats solved boards without writing them"""
import json, os, sys, time
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from nachala import third, lp
from polovina import attempt
from poisk import covers
from obzor import second, name
if __name__=='__main__':
    sec=float(sys.argv[2]); seed=int(sys.argv[3]) if len(sys.argv)>3 else 1; again=bool(os.environ.get('REPEAT'))
    for n in map(int,sys.argv[1].split(',')):
        if os.path.exists(name(n)) and not again: continue
        t0=time.time(); k=(n-1)//4; C=third(n); W=lp(k,[c[4:7] for c in C],2); C=[C[i] for i in sorted(W,key=lambda i:W[i][0])][:4]; t1=time.time()-t0
        if not C: print(n,'no start of the third kind',flush=True); continue
        for i,c in enumerate(C):
            left=(sec-(time.time()-t0-t1))/(len(C)-i); q,why=attempt(n,('',c[3],*c[4:7]),seed+i,left,'auto','0.03'); good=bool(q) and len(set(q))==(n+1)//2 and covers(n,q) and second(n,q)
            print(n,'lines',c[2][0],c[2][2],'core',c[3][:2],'span %.0f'%min(r[0] for r in W.values()),'FOUND' if good else 'not found',str(why)[:95],'start %.0fs, all %.0fs'%(t1,time.time()-t0),flush=True)
            if good: break
        if good and not os.path.exists(name(n)):
            json.dump({'n':n,'size':len(q),'seed':seed+i,'method':'third kind of lines: one excess pair among the differences, one among the sums, their queens placed first; half turn','excess':list(c[2]),'core':c[3],'queens':sorted(q)},open(name(n),'w'))

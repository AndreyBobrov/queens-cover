"""Cores of 4 queens for povorot.py: all usable quadruples of excess sums and their cores, kept in zhurnal/yadra90.json. usage: yadra90.py n,n,... workers"""
import json, os, sys, time
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); F=H+'/../zhurnal/yadra90.json'
def load(): return json.load(open(F)) if os.path.exists(F) else {}
if __name__=='__main__':
    from reshatel import candidates
    for n in map(int,sys.argv[1].split(',')):
        D=load()
        if str(n) in D: continue
        t=time.time(); C=candidates(n,(2,),int(sys.argv[2])); D=load(); D[n]=[[e,*c] for e,c in C]; json.dump(D,open(F,'w')); print(n,'cores',len(C),'density',[round(e/len(c[3]),2) for e,c in C[:4]],'%.0fs'%(time.time()-t),flush=True)

"""Median time to solution for constant temperatures. usage: nastroika.py n cap workers T..."""
import sys, os, subprocess, re, statistics
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from nabory import sets, req
n,cap,w,E=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),sys.argv[4]; k=(n-1)//4; Ts=sys.argv[5:]
s=sets(k,0)[0]; U=req(s[0],s[1])+s[4]; V=req(s[2],s[3])+s[5]
inp=f"{k}\n{' '.join(map(str,U))}\n{' '.join(map(str,V))}\n"
def go(a):
    T,seed=a; r=subprocess.run([H+'/../../build/otzhig2',str(seed),str(cap),T,E],input=inp,capture_output=True,text=True).stdout
    m=re.search(r'FOUND it=\d+ sec=([\d.]+)',r); return T,float(m.group(1)) if m else None
jobs=[(T,sd) for sd in range(1,6) for T in Ts]
with ThreadPoolExecutor(w) as ex: res=list(ex.map(go,jobs))
for T in Ts:
    x=[t for q,t in res if q==T]; ok=[t for t in x if t is not None]
    print(n,s,'T',T,'solved',len(ok),'/',len(x),'times',ok)

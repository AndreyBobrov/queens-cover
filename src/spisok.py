"""List label sets of boards n_lo..n_hi (one per mirror class) with the lattice verdict. usage: spisok.py lo hi [workers]"""
import os, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from nabory import sets, req
def label_sets(lo,hi):
    J=[]
    for n in range(lo,hi+1):
        if n%4!=1: continue
        k=(n-1)//4; seen=set()
        for s in sets(k,0):
            a=tuple(sorted(req(s[0],s[1])+s[4])); b=tuple(sorted(req(s[2],s[3])+s[5])); key=min((a,b),(b,a))
            if key not in seen: seen.add(key); J.append((n,k,s))
    return J
def verdict(j):
    n,k,s=j; U=req(s[0],s[1])+s[4]; V=req(s[2],s[3])+s[5]
    r=subprocess.run([H+'/../build/zapret'],input=' '.join(map(str,[n,k,len(U),*U,len(V),*V,0])),capture_output=True,text=True).stdout
    return r.split(' ',1)[1].strip()
if __name__=='__main__':
    J=label_sets(int(sys.argv[1]),int(sys.argv[2]))
    with ThreadPoolExecutor(int(sys.argv[3]) if len(sys.argv)>3 else 10) as ex:
        for j,v in zip(J,ex.map(verdict,J)): print(j[0],j[2][4],j[2][5],v)

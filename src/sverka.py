"""Compare the estimate with what is known about symmetric label sets. usage: sverka.py lo hi"""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from nabory import req
from spisok import label_sets, verdict
def est(j):
    n,k,s=j; U=req(s[0],s[1])+s[4]; V=req(s[2],s[3])+s[5]
    r=subprocess.run([H+'/../build/ocenka'],input=' '.join(map(str,[n,k,len(U),*U,len(V),*V,0])),capture_output=True,text=True).stdout.split()
    return float(r[1]),float(r[2])
if __name__=='__main__':
    J=[j for j in label_sets(int(sys.argv[1]),int(sys.argv[2])) if verdict(j)=='ok']
    with ThreadPoolExecutor(10) as ex:
        for (n,k,s),(e,r) in zip(J,ex.map(est,J)): print(n,s[:4],s[4],s[5],'lnN %.1f'%e,'' if r<.01 else 'residual %.3f'%r)

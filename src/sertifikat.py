"""Exact proof that no orthodox placement of (n+1)/2 queens exists on a board, one certificate per set of lines.
For a set of lines (columns, rows, differences, sums with their multiplicities) the certificate is one integer weight per line.
Every cell whose four lines are all present has weight sum <= 0, but the weights of all required lines add up to more than 0.
Each queen lies on four lines, so the two totals would have to agree: contradiction. The check below uses integers only and
recomputes the cells itself.   usage: sertifikat.py n,n,...  [file to save]"""
import gzip, json, os, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); B=H+'/../build'
from vidy2 import kinds, lines, canon
def check(X,Y,c,W):
    D,S,a,b,x,y=c; L=[Counter(X+([a] if a is not None else [])),Counter(Y+([b] if b is not None else [])),Counter(D+list(x)),Counter(S+list(y))]
    if len({sum(l.values()) for l in L})!=1 or any(set(l)!=set(w) for l,w in zip(L,W)): return False
    cells=all(W[0][i]+W[1][j]+W[2][j-i]+W[3][j+i]<=0 for i in L[0] for j in L[1] if j-i in L[2] and j+i in L[3])
    return cells and sum(w[z]*m for l,w in zip(L,W) for z,m in l.items())>0
def board(n):
    out=dict(n=n,sets=0,proved=0,open=[]); store=[]
    for q in ('00','11','10'):
        X,Y,C=kinds(n,int(q[0]),int(q[1])); seen={}
        for c in C: seen.setdefault(canon(c),c)
        C=list(seen.values()); out['sets']+=len(C)
        if not C: continue
        r=subprocess.run([B+'/ocenka4','cert'],input='\n'.join(f'{i} {lines(X,Y,c)}' for i,c in enumerate(C)),capture_output=True,text=True).stdout.strip().split('\n')
        for l in r:
            z=l.split(); c=C[int(z[1])]
            if z[0]=='CERT':
                v=list(map(int,z[2:])); W=[]; p=0
                for _ in range(4): m=v[p]; W.append({v[p+1+2*i]:v[p+2+2*i] for i in range(m)}); p+=1+2*m
                if check(X,Y,c,W): out['proved']+=1; store.append(dict(kind=q,extra=c[2:4],excess=c[4:],weights=[sorted(w.items()) for w in W])); continue
            out['open'].append((q,c[2:4],c[4:],z[-1] if z[0]=='NOCERT' else 'bad certificate'))
    return out,store
if __name__=='__main__':
    t=time.time()
    with ThreadPoolExecutor(4) as ex: R=list(ex.map(board,map(int,sys.argv[1].split(','))))
    for o,_ in R: print(o['n'],'sets of lines',o['sets'],'proved impossible',o['proved'],'not proved',len(o['open']),o['open'][:2],flush=True)
    if len(sys.argv)>2: json.dump({o['n']:s for o,s in R},gzip.open(sys.argv[2],'wt'))
    print('%.0fs'%(time.time()-t))

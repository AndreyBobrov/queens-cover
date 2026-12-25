"""No orthodox placement of (n+1)/2 queens on given odd boards: complete list of line sets (perebor) and an exact certificate for each.
A certificate is one integer weight per line: every cell on four listed lines has weight sum <= 0, while the required lines add up
to more than 0. Checked here with integers only; the cells are recomputed.  usage: dokazatelstvo.py n,n,... workers [file.json.gz]"""
import gzip, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); B=H+'/../build'
def parse(l):
    z=l.split(); v=list(map(int,z[1:])); L=[]; p=0
    for _ in range(4): c=v[p]; L.append({v[p+1+2*i]:v[p+2+2*i] for i in range(c)}); p+=1+2*c
    return z[0],L
def check(n,L,W):
    m=(n+1)//2
    if any(sum(l.values())!=m for l in L) or any(set(l)!=set(w) for l,w in zip(L,W)): return False
    if any(W[0][x]+W[1][y]+W[2][y-x]+W[3][y+x]>0 for x in L[0] for y in L[1] if y-x in L[2] and y+x in L[3]): return False
    return sum(w[z]*c for l,w in zip(L,W) for z,c in l.items())>0
def board(n):
    t=time.time(); p=subprocess.run([B+'/perebor',str(n),'8'],capture_output=True,text=True); S=[l for l in p.stdout.split('\n') if l]; full='SKIPPED' not in p.stderr
    r=subprocess.run([B+'/ocenka4','cert'],input='\n'.join(S),capture_output=True,text=True).stdout.split('\n') if S else []
    sets=dict(map(parse,S)); ok=[]; left=[]; seen=set()
    for l in r:
        if not l: continue
        if l.startswith('CERT'):
            i,W=parse(l[5:])
            if check(n,sets[i],W): ok.append((i,[sorted(d.items()) for d in sets[i]],[sorted(w.items()) for w in W])); seen.add(i); continue
        left.append(l.split()[1:]); seen.add(l.split()[1])
    assert seen==set(sets); return n,full,len(S),ok,left,p.stderr.strip().split(';')[1],time.time()-t
if __name__=='__main__':
    data={}
    with ThreadPoolExecutor(int(sys.argv[2])) as ex:
        for n,full,tot,ok,left,st,t in ex.map(board,map(int,sys.argv[1].split(','))):
            print(n,'list complete' if full else 'LIST INCOMPLETE',f'| sets {tot}, refuted {len(ok)}, left {len(left)}',left[:3],'| %.0fs'%t,flush=True); data[n]=dict(complete=full,sets=tot,left=left,certificates=ok)
    if len(sys.argv)>3: json.dump(data,gzip.open(sys.argv[3],'wt'))

"""Build BOARDS.md: status of every board n=4k+1, 205..500. usage: tablica.py [workers]"""
import glob, os, re, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from chetverki import feasible
from nabory import sets
from spisok import verdict
from sverka import est
import subprocess
def status(n):
    k=(n-1)//4; F=feasible(n,1)[1]; ok=False
    for i,(e,o,q) in enumerate(F):                        # one label set that passes is enough
        r=subprocess.run([H+'/../build/zapret2'],input=' '.join(map(str,(i,k,*o[:4],*q))),capture_output=True,text=True).stdout
        if r.strip().endswith('ok'): ok=True; break
    S=[s for s in sets(k,0) if s[4] and s[5] and verdict((n,k,s))=='ok' and est((n,k,s))[1]<.002]   # one excess pair in each family
    return (len(F)+len(S)) if ok or S else 0
def beyond():
    L=[n for n in sorted(ours) if n>500]
    return '' if not L else '\n## Beyond 500\n\nPlacements of (n+1)/2 queens found here. Boards not listed were not solved or not tried.\n\n| n | queens | placement |\n|---:|---:|---|\n'+'\n'.join(f'| {n} | {(n+1)//2} | [file](rezultaty/q{n}_{(n+1)//2}.json) |' for n in L)+'\n'
known={213:'Neuhaus',221:'Neuhaus',225:'Davies',229:'Davies',233:'Davies',237:'Davies'}
ours={int(re.search(r'q(\d+)_',f).group(1)) for f in glob.glob(H+'/../rezultaty/q*.json')}
Ns=list(range(205,501,4)); c=dict(known=0,ours=0,open=0,ruled=0); rows=[]
with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv)>1 else 10) as ex: Q=dict(zip(Ns,ex.map(status,Ns)))
for n in Ns:
    q=(n+1)//2
    if n in known: st=f'solved ({known[n]})'; c['known']+=1
    elif n in ours: st=f'**found here**: [placement](rezultaty/q{n}_{q}.json)'; c['ours']+=1
    elif Q[n]: st='open, free to take'; c['open']+=1
    else: st='open, needs a different kind of placement'; c['ruled']+=1
    rows.append(f'| {n} | {q} | {Q[n]} | {st} |')
open(H+'/../BOARDS.md','w').write('# Boards n = 4k+1 from 205 to 500\n\nDo (n+1)/2 queens suffice?\n\n"Label sets" counts the choices of four excess diagonals that a numerical estimate rates as possible for the kind of placement described in the README. The estimate is not a proof.\n\n| n | queens | label sets | status |\n|---:|---:|---:|---|\n'+'\n'.join(rows)+'\n'+beyond())
print(c,sum(c.values()),'ruled out by tests:',[n for n in Ns if not Q[n]])

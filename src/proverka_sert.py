"""Recheck the stored certificates with code that shares nothing with dokazatelstvo.py: integers only. Run from the project folder."""
import gzip,json
from multiprocessing import Pool
D={}
for f in ('n4k3_do119','n4k3_123_139','n4k3_147_303'): D.update(json.load(gzip.open(f'sertifikaty/{f}.json.gz','rt')))
def one(n):
    d=D[n]; N=int(n); m=(N+1)//2; good=0
    for _,sets,ws in d['certificates']:
        S=[dict(map(tuple,s)) for s in sets]; W=[dict(map(tuple,w)) for w in ws]
        cap=all(sum(s.values())==m for s in S); val=sum(W[i][z]*c for i in range(4) for z,c in S[i].items())
        integer=all(isinstance(v,int) for w in W for v in w.values()); cells=all(W[0][x]+W[1][y]+W[2][y-x]+W[3][x+y]<=0 for x in S[0] for y in S[1] if y-x in S[2] and x+y in S[3])
        good+=cap and integer and val>0 and cells
    return N,d['complete'],d['sets'],good,len(d['left'])
with Pool(4) as p: R=sorted(p.map(one,D))
print('boards',len(R),'complete lists',sum(r[1] for r in R),'certificates',sum(r[3] for r in R))
imp=[r[0] for r in R if r[1] and r[3]==r[2] and not r[4]]; print('all sets refuted:',len(imp),imp); print('something left or incomplete:',[(r[0],r[2]-r[3],r[1]) for r in R if r[0] not in imp])
allb=set(range(15,304,4)); print('not in the files:',sorted(allb-{r[0] for r in R}))

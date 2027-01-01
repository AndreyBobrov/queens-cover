# К krajnyaya-stroka.md, теорема Г третьей программой: модули 2, 4, 6, c от C1 до C2. python3 gmod.py C1 C2
import itertools,subprocess,sys
from spisok5 import run
NZAP=[(1,2,3),(2,3,5),(1,5,6),(2,4,6),(2,5,7),(3,4,7),(1,7,8),(2,6,8),(3,5,8),(1,8,9),(2,7,9),(3,6,9),(4,5,9),(1,5,10),(1,6,10),(1,9,10),(2,5,10),(2,7,10),(2,8,10),(3,5,10),(3,7,10),(3,8,10),(4,5,10),(4,6,10),(4,9,10),(5,6,10),(5,7,10),(5,8,10),(5,9,10)]
S=set(NZAP); print('v spiske',len(NZAP),len(S))
for r in (4,5): print(r,[q for q in itertools.combinations(range(1,11),r) if all(t in S for t in itertools.combinations(q,3))])
c0,c1=int(sys.argv[1]),int(sys.argv[2]); mx={2:[0,0],4:[0,0],6:[0,0]}; zap=[]
for t in itertools.combinations(range(1,11),3):
    if not c0<=t[2]<=c1: continue
    got=None
    for m in (2,4,6):
        B,NZ,ce,o=run(2,m,t)
        if ce.startswith('>'): got=(m,B,NZ); mx[m][0]=max(mx[m][0],B); mx[m][1]=max(mx[m][1],NZ); zap.append(t); break
    if (got is None)!=(t in S): print('RASHOZHDENIE',t,got,flush=True)
    if got and got[0]>2: print(t,got,flush=True)
print('zapreshcheno',len(zap),'max B,NZ po modulyam',mx)

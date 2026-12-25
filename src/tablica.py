"""Build BOARDS.md: status of every board n=4k+1, 205..500."""
import glob, os, re, sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from spisok import label_sets, verdict
known={213:'Neuhaus',221:'Neuhaus',225:'Davies',229:'Davies',233:'Davies',237:'Davies'}
ours={int(re.search(r'q(\d+)_',f).group(1)) for f in glob.glob(H+'/../rezultaty/q*.json')}
cnt={}
for j in label_sets(205,500): cnt.setdefault(j[0],[0,0]); cnt[j[0]][verdict(j)!='ok']+=1
rows=[]; c=dict(known=0,ours=0,open=0,other=0)
for n in range(205,501,4):
    a,x=cnt.get(n,(0,0)); q=(n+1)//2
    if n in known: st=f'solved ({known[n]})'; c['known']+=1
    elif n in ours: st=f'**found here**: [placement](rezultaty/q{n}_{q}.json)'; c['ours']+=1
    elif a: st='open, free to take'; c['open']+=1
    else: st='open, needs a different method'; c['other']+=1
    rows.append(f'| {n} | {q} | {a} | {st} |')
open(H+'/../BOARDS.md','w').write('# Boards n = 4k+1 from 205 to 500\n\nDo (n+1)/2 queens suffice? "Label sets" counts the diagonal label sets the symmetric method can still use on that board; sets with an arithmetic obstruction are left out.\n\n| n | queens | label sets | status |\n|---:|---:|---:|---|\n'+'\n'.join(rows)+'\n')
print(c,sum(c.values()))

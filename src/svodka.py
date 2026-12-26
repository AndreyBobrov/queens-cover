"""Refresh the counts, lists and tables in README.md, README.ru.md and BOARDS.md from the files in rezultaty/. Run from the project folder: python3 src/svodka.py"""
import re,glob
o=sorted(int(re.search(r'q(\d+)_',f).group(1)) for f in glob.glob('rezultaty/q*.json')); known={213,221,225,229,233,237}
A=[n for n in o if n>=205 and n%4==1 and n not in known]; C=[n for n in o if n%4==3 and n>=200 and n!=239]; N=len(A)+len(C)
def rng(L):
    out=[];i=0
    while i<len(L):
        j=i
        while j+1<len(L) and L[j+1]-L[j]==4: j+=1
        out.append(f'{L[i]}' if i==j else (f'{L[i]}, {L[j]}' if j==i+1 else f'{L[i]}-{L[j]}')); i=j+1
    return ', '.join(out)
S=set(A)|known; op=next(n for n in range(205,5000,4) if n not in S); low=[n for n in A if n<305]; high=[n for n in A if n>=305]
def words(L,a): return ', '.join(f'**{x}**' for x in L[:-1])+f' {a} **{L[-1]}**'
print(N,len(A),len(C),'first open',op,'largest',max(A),C)
s=open('README.md').read(); a=s.index("Placements of (n+1)/2 queens, which is optimal, for"); b=s.index("We did not find these")
s=s[:a]+f"""Placements of (n+1)/2 queens, which is optimal, for {N} boards. {len(A)} have n = 4k+1:

**{', '.join(map(str,low))}** and **{rng(high)}** (ranges in steps of 4; files in [rezultaty](rezultaty))

The other {len(C)} have n = 4k+3: {words(C,'and')}, see the section on these boards. Together with earlier work by others, **every board n = 4k+1 up to {op-4} is now covered**; the first open one is {op}. The largest solved board is {max(A)}. See [BOARDS.md](BOARDS.md).

"""+s[b:]
s=re.sub(r"We did not find these \d+ orders",f"We did not find these {N} orders",s); s=re.sub(r"python3 src/polovina.py \d+ 60",f"python3 src/polovina.py {op} 60",s); s=re.sub(r"check.py rezultaty/q\d+_\d+.json",f"check.py rezultaty/q{op}_{(op+1)//2}.json",s); s=re.sub(r"- Board \d+ and beyond:",f"- Board {op} and beyond:",s); s=re.sub(r"from 301 to \d+ was solved",f"from 301 to {op-4} was solved",s); open('README.md','w').write(s)
s=open('README.ru.md').read(); a=s.index("Расстановки из (n+1)/2 ферзей, лучше которых не бывает, для"); b=s.index("В источниках из списка")
s=s[:a]+f"""Расстановки из (n+1)/2 ферзей, лучше которых не бывает, для {N} досок. Из них {len(A)} вида n = 4k+1:

**{', '.join(map(str,low))}** и **{rng(high)}** (промежутки с шагом 4, файлы в [rezultaty](rezultaty))

Ещё {len(C)} вида n = 4k+3: {words(C,'и')}, о них отдельный раздел. Вместе с работами других авторов **закрыты все доски n = 4k+1 до {op-4}**, первая открытая {op}. Самая большая решённая доска {max(A)}. Состояние смотрите в [BOARDS.md](BOARDS.md).

"""+s[b:]
s=re.sub(r"python3 src/polovina.py \d+ 60",f"python3 src/polovina.py {op} 60",s); s=re.sub(r"check.py rezultaty/q\d+_\d+.json",f"check.py rezultaty/q{op}_{(op+1)//2}.json",s); s=re.sub(r"от 301 до \d+, которые",f"от 301 до {op-4}, которые",s); open('README.ru.md','w').write(s)
t=open('BOARDS.md').read().split('\n## Beyond 500')[0].split('\n## Boards n = 4k+3')[0]
for n in A:
    if 300<n<=500: q=(n+1)//2; t=re.sub(rf'(\| {n} \| {q} \| \d+ \| )open[^|]*\|',rf'\1**found here**: [placement](rezultaty/q{n}_{q}.json) |',t)
tab=lambda L:'| n | queens | placement |\n|---:|---:|---|\n'+'\n'.join(f'| {n} | {(n+1)//2} | [file](rezultaty/q{n}_{(n+1)//2}.json) |' for n in L)+'\n'
open('BOARDS.md','w').write(t.rstrip('\n')+'\n\n## Beyond 500\n\nPlacements of (n+1)/2 queens found here for n = 4k+1. Boards not listed were not solved or not tried.\n\n'+tab([n for n in A if n>500])+'\n## Boards n = 4k+3\n\nPlacements of (n+1)/2 queens found here. For the status of the other boards up to 303 see the README.\n\n'+tab(C))

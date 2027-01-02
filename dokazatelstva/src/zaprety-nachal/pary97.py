# Рецензент 8. 1) числа c из obshij24.txt: оба неравенства леммы 37 для всех пар; 2) полнота таблицы "Из чего складывается".
import re,sys
from math import gcd
t={}
for s in open(sys.argv[1]):
    m=re.match(r'0,(\d+),(\d+) g=(\d+) k=587: \(2,4\): (\S+) c00=(-?\d+) c10=(-?\d+) c11=(-?\d+) \(3,3\): (\S+) c00=(-?\d+) c10=(-?\d+) c11=(-?\d+)',s)
    a,b,g=map(int,m.group(1,2,3)); assert g==gcd(a,b) and (a,b) not in t
    t[a,b]=[(m[4],*map(int,m.group(5,6,7))),(m[8],*map(int,m.group(9,10,11)))]
vse={(a,b) for b in range(2,25) for a in range(1,b) if gcd(a,b)>1}
print('пар с общим делителем, b<=24:',len(vse),'в файле:',len(t),'не хватает:',sorted(vse-set(t)),'лишние:',sorted(set(t)-vse))
delit={0:set(),1:set()}; zap=9
for (a,b),r in t.items():
    g=gcd(a,b)
    for i,(v,c2,c1,c0) in enumerate(r):
        sg=(4,3)[i]; A=(c2+1)+(g-1)*(c0+1); B=2*(c1+1)+(g-2)*(c0+1); ok=A>sg and B>sg
        assert ok==(v=='ZAPRESHCHEN'),(a,b,i)
        if ok: delit[i].add((a,b)); zap=min(zap,A-sg,B-sg)
        else: print('не закрыто',a,b,('(2,4)','(3,3)')[i])
        assert c1<=c0 and c2<=c1, (a,b,'не монотонно')
print('наименьший запас неравенств:',zap)
D={(1,2),(1,3),(2,3),(1,4),(2,4),(3,4),(1,5),(4,5),(3,6)}      # теорема Д, k>=587, потерь до трёх
E_=[{(1,b) for b in range(2,241)}|{(2,5),(2,7),(3,5),(5,6),(6,7),(7,8),(8,9),(9,10)},{(1,b) for b in range(2,190)}|{(2,5),(2,7),(3,5),(5,6),(6,7),(7,8),(8,9),(9,10)}]
tab4=[tuple(map(int,x.split(','))) for x in '2,7 3,7 4,7 5,7 6,7 3,8 5,8 7,8 2,9 4,9 5,9 7,9 8,9 3,10 7,10 9,10 2,11 3,11 4,11 5,11 6,11 7,11 8,11 9,11 10,11 5,12 7,12 11,12'.split()]
print('пар в таблице раздела 4:',len(tab4),len(set(tab4)))
for i in (0,1):
    for b in range(2,13):
        for a in range(1,b):
            ist=[n for n,S in (('Д',D),('Е',E_[i]),('р4',set(tab4)),('р5',delit[i])) if (a,b) in S]
            if not ist: print('НЕ ПОКРЫТО',a,b,i)
            # источник по тексту
            p=(a,b)
            if a==1: s='Е'
            elif p in ((2,3),(3,4),(4,5)) or (p==(2,4) and i==0): s='Д'
            elif p in ((2,5),(3,5),(5,6)): s='Е'
            elif gcd(a,b)==1: s='р4'
            else: s='р5'
            if s not in ist: print('источник по тексту не годится',a,b,i,s,ist)
    print(('(2,4)','(3,3)')[i],'пар b<=12:',sum(1 for b in range(2,13) for a in range(1,b)),'проверены')

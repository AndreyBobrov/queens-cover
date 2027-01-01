"""Лемма 5, пункт 6: при любом распределении потерь по четырём сторонам есть край с l <= 2, sigma <= 4 или край с l = sigma = 3. python3 sluchai14.py
Потеря в углу входит в l двух краёв и считается дважды. Потеря на стороне входит в l своего края и, если она не дальше k-1 от конца стороны, в sigma соседнего; близко к обоим концам сразу она быть не может. Всего не больше 8."""
from itertools import combinations
UG=[(0,2),(0,3),(1,2),(1,3)]; PAR={0:(2,3),1:(2,3),2:(0,1),3:(0,1)} # края: 0 низ, 1 верх, 2 лево, 3 право; у стороны s концы лежат у краёв PAR[s]
def razb(n,m): # m неотрицательных чисел с суммой не больше n
    if m==0: yield (); return
    for a in range(n+1):
        for o in razb(n-a,m-1): yield (a,)+o
vse=set(); n=0
for c in range(5):
    for ug in combinations(UG,c):
        for r in razb(8-2*c,12):
            n+=1; l=[0]*4; b=[0]*4
            for u in ug:
                for e in u: l[e]+=1
            for s in range(4):
                l[s]+=sum(r[3*s:3*s+3]); b[PAR[s][0]]+=r[3*s]; b[PAR[s][1]]+=r[3*s+1]
            vse.add(tuple((l[s],l[s]+b[s]) for s in range(4)))
bez=lambda f:sum(not any(f(l,g) for l,g in x) for x in vse)
print('распределений',n,', разных наборов (l, sigma)',len(vse)); p=bez(lambda l,g:l<=2 and g<=4 or l==g==3)
print('не подходит ни один край:',p); print('X только (2,4):',bez(lambda l,g:l<=2 and g<=4),'; X только (3,3):',bez(lambda l,g:l<=3 and g<=3),'; X (1,4) и (3,3):',bez(lambda l,g:l<=1 and g<=4 or l<=3 and g<=3)); print('ВЕРНО' if not p else 'ОШИБКА')

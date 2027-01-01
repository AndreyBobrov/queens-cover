# К posle-promezhutka.md: таблица теоремы 12, числа усилений 6а и главной теоремы. Запуск: python3 chisla.py
from fractions import Fraction as Q
def net(k,d,r,i,i2): return r*(i+i2+8)+2*d<k              # теорема 12: не нарушитель
def shag(r,i,i2): return 35+4*i+4*i2 if r==1 else r*(16+2*i+2*i2)+2   # до какого шага решётки нужны линии
def net1(k,d,i,i2): return i+2*i2+12+d<k                  # короткий вид для сплошной решётки
def naib(k,d,r,doska,m0=0):
    luch=-1
    for i in range(1,4*k):
        i2=i+1+m0; mesto=4*k-(i+18*d)                      # ниже тройки i свободных и промежуток 18d
        a=net(k,d,r,i,i2) and (not doska or d*shag(r,i,i2)<=mesto)
        b=r==1 and net1(k,d,i,i2) and (not doska or d*(18+2*i+2*i2)<=mesto)
        if a or b: luch=i
    return luch
k=587; R=(1,2,3,4,6,8,11); print('k =',k,'; густота 1/r, r =',R)
print('только неравенство, между f и f+d свободных нет:')
for d in (1,2,3,5,10,20): print('  d',d,[naib(k,d,r,False) for r in R])
print('вместе с условием, что решётка помещается на доске:')
for d in (1,2,3,5,10,20): print('  d',d,[naib(k,d,r,True) for r in R])
# усиление 6а: среди линий 0..20+11s занято не больше s (s<=8). h0 дыр до базы, h1 после, i<=2h0, y=h0+i
hud={1:9999,2:9999}
for s in range(9):
    for h0 in range(s+1):
        for h1 in range(s-h0+1):
            for i in range(2*h0+1):
                l=18+4*i; y=h0+i; r=1 if h1==0 else 2; assert y+l+h1+2<=20+11*s
                hud[r]=min(hud[r],k-38-6*i-2*r*l-y)
print('6а: заняты разности до отступа -M, M не меньше',hud[1],'при ro=1 и',hud[2],'при ro=2; нужно 125'); assert min(hud.values())>=125
print('главная теорема: наименьшее p при N =',{N:min(p for p in range(99) if not (N>=24+9*p and N>=73+2*p)) for N in (73,80,90,105,120,166)})

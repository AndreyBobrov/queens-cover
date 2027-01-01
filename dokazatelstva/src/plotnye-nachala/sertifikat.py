"""Лемма 22 текста plotnye-nachala.md: граница E(m) со свидетельством. Множители находит симплекс (trojki_lp.py), а проверка от него не зависит: складываем условия с этими множителями в точных дробях
и смотрим, что вышло не меньше, чем нужно. Условия и обе величины e1, e2 записаны заново по тексту.    python3 sertifikat.py 2 3 4 6 12      PECH=1: показать множители"""
import sys,os
from fractions import Fraction as F
from trojki_lp import simplex
TABL={2:F(16),3:F(193,6),4:F(43,2),5:F(169,10),6:F(85,3),7:F(321,14),8:F(103,4),9:F(521,18),10:F(144,5),12:F(205,6)}
def usloviya(m): # (имя, {переменная: множитель}, правая часть): сумма <= правая часть; переменные x_i, y_j, s_t, d_r
    U=[]
    for i in range(m):
        for j in range(m): U.append((f'g({i},{j})>=0',{('x',i):1,('y',j):1,('s',(i+j)%m):-1,('d',(j-i)%m):-1},F(2)))
        for b in 'xy': U.append((f'{b}{i}<=2+2/m',{(b,i):1},2+F(2,m)))
        for b in 'sd': U.append((f'{b}{i}>=-2-4/m',{(b,i):-1},2+F(4,m)))
    for b in 'xy': U.append((f'сумма {b}>=0',{(b,i):-1 for i in range(m)},F(0)))
    for b in 'sd': U.append((f'сумма {b}<=1',{(b,i):1 for i in range(m)},F(1)))
    if m%2==0:
        for w in (0,1):
            for b in 'xy': U.append((f'чётность {w}: сумма {b}>=-3',{(b,i):-1 for i in range(w,m,2)},F(3)))
            for b in 'sd': U.append((f'чётность {w}: сумма {b}<=2',{(b,i):1 for i in range(w,m,2)},F(2)))
    return U
h=F(1,2); CELI={'e1':({('x',0):-3*h,('y',0):-h,('s',0):F(1),('d',0):h},3*h),'e2':({('x',0):-3*h,('y',0):-3*h,('s',0):3*h,('d',0):F(1)},F(2))} # класс столбцов 0, строка c в классе 0; для сумм s и d меняются местами
ok=True
for m in map(int,sys.argv[1:]):
    U=usloviya(m); per=[(b,i) for b in 'xysd' for i in range(m)]; up,lo=2+F(2,m),2+F(4,m); naib=None
    sdv=lambda v,a:(-1,up) if v[0] in 'xy' else (1,-lo) # переменная = знак*z+сдвиг, z >= 0
    for im,(c,c0) in CELI.items():
        A=[];B=[]
        for _,k,r in U: A.append([k.get(v,0)*sdv(v,0)[0] for v in per]); B.append(r-sum(k[v]*sdv(v,0)[1] for v in k))
        # двойственная: min B*y, A^T*y >= c', y >= 0
        cc=[c.get(v,F(0))*sdv(v,0)[0] for v in per]; n=len(U); z,y=simplex([-b for b in B],[[-A[i][j] for i in range(n)] for j in range(len(per))],[-x for x in cc])
        # проверка множителей y: y >= 0, сумма y*(условие) совпадает с целью в каждой переменной (недостачу по границам переменных покрывают условия x<=, s>=)
        s={v:sum(y[i]*U[i][1].get(v,0) for i in range(n)) for v in per}; prav=sum(y[i]*U[i][2] for i in range(n))+c0
        for v in per:
            r=c.get(v,F(0))-s[v]
            if r>0 and v[0] in 'xy': prav+=r*up
            elif r<0 and v[0] in 'sd': prav+=-r*lo
            elif r: ok=False; print('множители не годятся',m,im,v)
        ok&=min(y)>=0; naib=prav if naib is None else max(naib,prav)
        if os.environ.get('PECH'): print(f'  m={m} {im} <= {prav}:',', '.join(f'{y[i]}*[{U[i][0]}]' for i in range(n) if y[i]),'| границы:',', '.join(f'{v[0]}{v[1]}:{c.get(v,F(0))-s[v]}' for v in per if c.get(v,F(0))-s[v]))
    ok&=naib==TABL[m]; print(f'E({m}) <= {naib} = {float(naib):.4f}',flush=True)
print('ВЕРНО' if ok else 'ОШИБКА')

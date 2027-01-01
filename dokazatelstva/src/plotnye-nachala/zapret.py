"""Теорема Д текста plotnye-nachala.md, всё, что доказывает правило краёв (лемма 24). Для каждого набора берём известный модуль, программа model6 считает h и B, а неравенство леммы 24 проверяем здесь сами, в точных дробях.
python3 zapret.py 6 8      наборы, у которых наибольшее число от 6 до 8 (ещё: 2 4, 9 9, 10 10).   python3 zapret.py spisok   проверка, что наборы теоремы покрывают все четвёрки до высоты 9"""
import subprocess,sys,re
from fractions import Fraction as F
from itertools import combinations
E={2:F(16),3:F(193,6),4:F(43,2),5:F(169,10),6:F(85,3),7:F(321,14),8:F(103,4),10:F(144,5),12:F(205,6)} # лемма 22, sertifikat.py
# набор: модуль; наименьшее k, если не 587, для l <= 2 и l = 3
N={'1,2':2,'1,3':6,'2,3':6,'1,4':12,'2,4':4,'3,4':12,'3,6':6,'2,6':(12,591,615),'2,5,6':6,'2,5,7':10,'3,5,7':2,'1,6,7':6,'2,6,7':2,'4,6,7':6,'5,6,7':2,'2,5,8':6,'1,6,8':2,'2,6,8':6,'4,6,8':2,'5,6,8':6,'1,7,8':7,'2,7,8':2,'3,7,8':2,'4,7,8':2,'5,7,8':2,'6,7,8':2,
 '2,5,9':6,'3,5,9':6,'1,6,9':6,'2,6,9':6,'4,6,9':6,'5,6,9':6,'1,7,9':6,'3,7,9':6,'4,7,9':6,'5,7,9':2,'6,7,9':6,'1,8,9':8,'2,8,9':6,'3,8,9':6,'4,8,9':2,'5,8,9':6,'6,8,9':6,'7,8,9':2,'2,6,10':2,'2,9,10':2,'3,9,10':6}
DOLI={'1,5','4,5','3,5,8'} # правило долей, model8 и doli, с k = 587
if sys.argv[1]=='spisok':
    Z=[set(map(int,x.split(','))) for x,v in N.items() if not isinstance(v,tuple)]+[set(map(int,x.split(','))) for x in DOLI]
    ost=[t for t in combinations(range(1,10),3) if not any(z<=set(t) for z in Z)]; t5=[t for t in combinations(range(1,5),2) if not any(z<=set(t) for z in Z)]
    print('четвёрок 0,a,b,c до 9:',84,'не запрещены при k >= 587:',ost); print('троек среди линий 0-4 не запрещено:',t5); print('ВЕРНО' if ost==[(2,7,9)] and not t5 else 'ОШИБКА'); sys.exit()
ok=True
for x,v in N.items():
    c=int(x.split(',')[-1])
    if not int(sys.argv[1])<=c<=int(sys.argv[2]): continue
    m,k2,k3=v if isinstance(v,tuple) else (v,587,587); o=subprocess.run(['./model6','3',str(m),x],capture_output=True,text=True).stdout
    for l,k in ((2,k2),(3,k3)):
        r=re.search(rf'L={l} .*\(kraj h=(\d) B=(\d+)\)',o)
        if not r: print(x,l,'НЕ ЗАПРЕЩЕНО',o); ok=False; continue
        h,B=int(r[1]),int(r[2]); est=F(k,m)-E[m]; nado=B+2*-(-(21+11*h)//m); ver=est>nado and 3*m*m+19<=k; ok&=ver
        if l==3 or k!=587: print(f'0,{x}: l <= {l}, модуль {m}, h = {h}, B = {B}, k = {k}: в классе не меньше {float(est):.1f}, нужно больше {nado}','' if ver else '   НЕ ХВАТАЕТ',flush=True)
print('ВЕРНО' if ok else 'ОШИБКА')

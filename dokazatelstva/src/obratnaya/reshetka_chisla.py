"""reshetka.md, пункты 4 и 5: числа для всех d от 2 до 60 в точных дробях."""
from fractions import Fraction as Fr
H,X,Y,g=5,4,2,4
def m(k,d): return Fr(k+26,2) if d==2 else Fr(2*k+2,d)+10 if d<=5 else Fr(4*k,d)+1
def zap(k,d): L,Ls=2*g,2*(g+Y+1); return k-4-m(k,d)-(L+Ls+d)*(1+H)-L-X
z={d:zap(587,d) for d in range(2,61)}; print('k=587, запас:',{d:round(float(z[d]),1) for d in (2,3,4,5,6,7,8,10,20,40,60)},'наименьший',float(min(z.values())),'при d =',min(z,key=z.get))
assert min(z.values())>0 and all(zap(k+1,d)>zap(k,d) for k in (587,5000) for d in range(2,61))
k0=next(k for k in range(100,587) if all(zap(k,d)>0 for d in range(2,61))); print('подсчёт проходит с k =',k0,'(но равномерность по модулям 3, 4, 5 проверена от n = 2349)')
M=29; assert (M-1)-H>2*g+2*(g+Y+1), 'мало строк'; assert 26//2>2*g+X
for d in (3,4,5):
    n=2349; h=2*(1+Fr(1,n))*Fr(8+8*d,n)/((1-Fr(7+2*d,n))**2*(1-Fr(d+13,n))-Fr(7072,10000)); print('d',d,'доля пустых классов <=',round(float(h),4),'<',round(1/d,3)); assert h<Fr(1,d)

"""Своя проверка теоремы Ж1 (Gemini): ψ_R(t)=min(t²,R²), 2ψ_{R/2}(x-a)+2ψ_{R/2}(y-b) <= ψ_R(s-a-b)+ψ_R(d-b+a), и сколько далёких диагоналей можно терпеть."""
import random
from fractions import Fraction as Fr
rn=random.Random(1); psi=lambda R,t:min(t*t,R*R)
hud=min(psi(R,x+y)+psi(R,y-x)-2*psi(R/2,x)-2*psi(R/2,y) for R,x,y in ((rn.uniform(.1,5),rn.uniform(-9,9),rn.uniform(-9,9)) for _ in range(10**6)))
print('неравенство для одного ферзя, наименьшая разность на миллионе случаев:',hud)
# испорченный вариант: ψ_R слева вместо ψ_{R/2}
print('испорченный вариант:',min(psi(R,x+y)+psi(R,y-x)-2*psi(R,x)-2*psi(R,y) for R,x,y in ((rn.uniform(.1,5),rn.uniform(-9,9),rn.uniform(-9,9)) for _ in range(10**5))))
def osi(m,R):   # наименьшая сумма ψ_{R/2} по m разным целым: расстояния (t-1)/2
    return sum(min(Fr((t-1)**2,4),R*R/4) for t in range(1,m+1))
def dop(k,R=None):   # наибольшее F: далёких диагоналей вместе, повторов не больше 4 всего, любое распределение
    best=-1
    for c in ([R] if R else [Fr(x,20) for x in range(24,41)]):
        r=c*k; hud=min((2*osi(2*k+1-i,r)+2*osi(2*k+1-j,r)-Fr(2*k*(k+1)*(2*k+1),3))/(r*r)-l for i in range(5) for j in range(5-i) for l in [4-i-j])
        best=max(best,(-(-hud.numerator//hud.denominator)-1 if hud>0 else -1))
    return best
for k in (38,84,300,587): print('k',k,'n',4*k+1,'далёких можно',dop(k),'доля k %.4f'%(dop(k)/k), '| при R=1,6k:',dop(k,Fr(8,5)))
F=lambda D1,D2,j=108:j+(D1+D2)//2+8
f=dop(587)/587
for t,x in (('случай 1 (сдвиги 379)',F(379,379)),('случай 2 (772 и 1050)',F(772,1050)),('если лишних 28 и сдвиги 60',F(60,60,28))): print(t,': далёких не больше',x,'-> n около',int(4*x/f)+1)

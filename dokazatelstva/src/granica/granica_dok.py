"""granica_dok.py : доказательство для всех больших досок n = 4k+1, только точные дроби (пояснение в granica.md).
Для каждого семейства наборов печатает k0: при k >= k0 левая часть неравенства больше правой, и расстановки нет."""
from fractions import Fraction as F
from math import isqrt
def koren(q,z=10**14):                      # границы корня из дроби
    q=F(q); r=isqrt(q.numerator*q.denominator*z*z); return F(r,q.denominator*z),F(r+1,q.denominator*z)
r1,r2,m,ms,cH,ci,cm,lam=(F(x,10000) for x in (21419,12249,5484,9230,2500,898,4312,2104)); co=1-2*cH-ci; cs=1-2*cm
# куски весов как многочлены a*t^2+b*t+c
P=lambda a,c,x0:(a,-2*a*x0,a*x0*x0+c)
p0,pH,ps=P(r1,0,0),P(-r2,cH,m),P(r1,cs,ms); qi,qm,qo=P(r2/2,ci,0),P(-r1/2,cm,ms),P(r2/2,co,2*m); g1=P(-r1/2,F(1,2),0); g2=P(r2/2,0,2*m)
zn=lambda p,t:p[0]*t*t+p[1]*t+p[2]
integ=lambda p,a,b:p[0]*(b**3-a**3)/3+p[1]*(b*b-a*a)/2+p[2]*(b-a)
def korni(p,q):                             # корни p=q и скачок наклона в них
    a,b,c=(x-y for x,y in zip(p,q)); D=koren(b*b-4*a*c)[1]; x=[(-b-D)/(2*a),(-b+D)/(2*a)]; return min(x),max(x),D
u0,u1,Ju=korni(p0,pH); u2,u3,Jsp=korni(ps,pH); t0,t1,J1=korni(qi,qm); t2,t3,J2=korni(qo,qm); s=koren(F(1,3)); b0,L0=1-s[1],1+s[0]; tS=koren(1/r1)[1]; E=F(1,10**9)
# лемма: сумма весов клетки не больше 1 (случаи, не сводящиеся к тождествам)
assert 0<u0<u1<u2<u3<1 and 0<t0<t1<(co-ci+2*r2*m*m)/(2*r2*m)<t2<t3<L0 and b0<tS<1<2*m<L0 and t0+u0>u1 and 2*m-2*u0>tS+E
assert zn(p0,u0)+zn(pH,t0+u0)+zn(qi,t0)+zn(qi,t0+2*u0)<1-E and zn(p0,u0)+zn(pH,t3-u0)+zn(qo,t3-2*u0)+zn(qo,t3)<1-E and 2*zn(p0,u0)+2*zn(qi,2*u0)<1-E and zn(p0,u0)+cH+zn(g2,1+u0)<1-E
assert zn(pH,F(1))>=0 and min(cs,ci,co,zn(qm,t1),zn(qm,t2))>0
I=2*(integ(p0,F(0),u1)+integ(pH,u1,u2)+integ(ps,u2,u3)+integ(pH,u3,F(1)))+integ(qi,F(0),t1)+integ(qm,t1,t2)+integ(qo,t2,L0)+integ(g1,F(0),b0)-E
sd=lambda p:(p[0]-lam/2,p[1],p[2])          # сдвиг весов диагоналей по закону параллелограмма
gL,gS=zn(sd(qo),L0)+E,zn(sd(g1),b0); dg=abs(gL-gS)+2*E
dno=lambda p:p[2]-p[1]**2/(4*p[0])          # вершина параболы
mL=min(ci,dno(sd(qo)),zn(sd(qm),t1),zn(sd(qm),t2))-E; mS=min(-lam*tS*tS/2,-2*lam*m*m,dno(sd(g2)))-E
Mc=2*(r1+lam); MA=r1+lam; nak=(r2-lam)*F(165,100)-2*r2*m; F2=max(F(0),(r1+r2)/2-2*r2*(1-m)+2*lam); Jc=Ju+2*Jsp; JA=2*(J1+J2)
def porog(imya,os0,vid10,sneg,s1,s2,db,M,ks,kl,bonus,prav,X,dX):
    """os0: осей (строки, столбцы) с чётными номерами; sneg,s1,s2: недостача, сумма модулей и квадратов у k(b+L-2); db: k|b-b'|; M: член закона параллелограмма;
    ks,kl: лишних линий коротких и длинных; bonus: добавка от концов осей; prav: поправка правой части 2k+1; X,dX: вынутых линий и их глубина"""
    C1=os0*2*(Mc/12+Jc/8)+(2-os0)*2*(Mc/24+Jc/8)+2*(F(34,10)*MA/12+JA/4)+2*(F(11,10)*MA/12)+(F(13,20) if vid10 else 0); C2=os0*F(5,2)*Mc+(2-os0)*F(7,4)*Mc+2*F(14,3)*MA
    k=200
    while True:
        B=(M+(4+F(5,k))*s1+F(3+4*X*dX,k)+4*db)/(4*(s[0]-F(4,k)))
        if B<=F(65,1000)*k and s1<=F(6,1000)*k:
            pot=1+prav-bonus+sneg*gL-ks*mS-kl*mL+2*dg*B; c1=C1+nak*s1*B+nak/2*s2+F2*B*B+F(13,10)*X*dX
            if 2*k*(I-1)>pot+c1/k+C2/(k*k): print(f'{imya:42s} k0={k:4d}  n >= {4*k+1}  (B={float(B):.2f}, потеря {float(pot):.4f}, C1={float(c1):.1f})'); return k
        k+=1
print(f'I-1 >= {float(I-1):.9f}, минимумы сдвинутых весов {float(mL):.6f} {float(mS):.6f}'); q=F(1,10); ee=zn(qo,F(2))-F(1,2)
a=[porog('00, лишние +-t и +-u',2,0,2,2,2,0,12,4,0,2*lam,0,0,0),porog('00, четыре лишние суммы',2,0,2,4,10,2,12,2,2,2*lam,0,0,0)]
b=[porog('11, лишние столбец и строка нечётные',0,0,0,0,0,1,8+q,1,1,0,0,0,0),porog('11, чётные, недостача не больше 1',0,0,1,4,10,2,12+q,3,0,0,ee,8,7),
   porog('11, чётные, угол',0,0,2,2,2,2,12+q,4,0,2*lam,ee,6,1),porog('11, два ферзя на нечётных диагоналях',0,0,2,2,2,0,5,0,0,2*lam,4*lam-F(198,100),6,1)]
c=[porog('10, лишний столбец нечётный',1,1,0,0,0,1,6+q,1,1,lam,0,0,0),porog('10, лишний столбец чётный',1,1,0,0,0,0,4+q,0,0,lam,2*lam-F(3,4),4,3),porog('10, лишний столбец крайний',1,1,2,2,2,2,8+q,2,0,2*lam,2*lam-F(3,4),4,1)]
print('порог n: вид 00',4*max(a)+1,' вид 11',4*max(b)+1,' вид 10',4*max(c)+1)

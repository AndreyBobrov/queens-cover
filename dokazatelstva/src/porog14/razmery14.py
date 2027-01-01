"""Числа леммы 8 текста porog14.md (шаги 3 и 5), точные дроби. Худший случай k = 3500, u = 2*gamma, gamma = 0,0107.
python3 razmery14.py      последняя строка обязана быть «ВСЁ СХОДИТСЯ»"""
from fractions import Fraction as F
from math import isqrt
PSI=F(7,10); EPS=F(518,10000)
def chisla(k,u):
    n=4*k+1; c=1-F(7,n); nu=4*u+F(8,n); w=(1+u/2)**2; Pi=(1+2*PSI*PSI*w+2*PSI*F(26,n))/(4*PSI); pv=1-F(2*k-12)/(n*(1+u/2))
    return n,c,nu,w,Pi,pv,{'а':(c+2*u,2+u),'б':(c-Pi+2*u,c-Pi)} # h(p) = b*p-a*p^2
def okr(x,vverh,z=10**4): return F(-((-x.numerator*z)//x.denominator) if vverh else x.numerator*z//x.denominator,z)
def prom(b,a,nu): # где b*p-a*p^2 > nu; концы округлены внутрь и проверены прямо, между ними верно по вогнутости
    d=b*b-4*a*nu
    if d<=0: return None
    N=10**20; r=F(isqrt(d.numerator*N*N//d.denominator),N); l,p=okr((b-r)/(2*a)+F(1,10**9),True),okr((b+r)/(2*a)-F(1,10**9),False)
    return (l,p) if l<p and all(b*x-a*x*x>nu for x in (l,p)) else None
def verno(k,g,pech=False):
    u=2*F(g,10000); n,c,nu,w,Pi,pv,h=chisla(k,u)
    if Pi>=c: return False
    A,B=prom(*h['а'],nu),prom(*h['б'],nu)
    if not A or not B or B[0]>=A[1] or B[1]<max(pv,2*A[0]) or A[0]/2>EPS: return False
    m=u*n/2; Y=2+F(2*k+2)/((1-EPS)*m); zap=F(4*k-8)/m-2-(1+4*EPS)*Y
    if pech: print(f"nu {float(nu):.5f}; w {float(w):.5f}; Pi {float(Pi):.5f}; h_а > nu на {float(A[0]):.4f}…{float(A[1]):.4f}; h_б > nu на {float(B[0]):.4f}…{float(B[1]):.4f}; p_ {float(pv):.5f}; запас шага 5: {float(zap):.2f}")
    return zap>0
ok=verno(3500,107,True); n=b=0
for k in (3500,4001,7777,9000,15000,60000,10**6):
    for g in range(2,108,5): n+=1; b+=not verno(k,g)
print('меньшие gamma и большие k: пар',n,'не прошло',b); print('X gamma = 0,0111:','прошло' if verno(3500,111) else 'не проходит, как и должно'); print('ВСЁ СХОДИТСЯ' if ok and not b else 'ОШИБКА')

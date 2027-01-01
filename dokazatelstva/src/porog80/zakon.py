# Закон параллелограмма (лемма 9 текста porog80.md): разность = многочлен от t = k-k0, коэффициенты по каждому E.
from fractions import Fraction as Fr
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def add(p,q,c=1):
    n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+c*(q[i] if i<len(q) else 0) for i in range(n)]
def sc(p,c): return [c*a for a in p]
def lin(a,b,k0): return [a*k0+b,a]          # a*k+b через t
def razn(k0,e,vid,Q=0):
    L=lambda a,b: lin(a,b,k0)
    m=L(2,-3); lev=sc(mul(m,add(mul(m,m),[1],-1)),4)
    R=L(1,-e-7); c=mul(sc(R,4),add(sc(mul(R,R),4),[1],-1))
    pov=sc(mul(L(12,2),L(12,2)),8)
    if vid==1: ost=add(sc(mul(L(2,4),L(2,4)),4*e+32),sc(mul(L(6,2*e+17),L(6,2*e+17)),2*e+4))
    if vid==2: M=L(4,2*e+21); ost=sc(mul(M,M),4*e+32)
    if vid==3: M=L(2,2*e+Q+17); ost=sc(mul(M,M),4*e+32)
    return add(lev,add(c,sc(add(ost,pov),3)),-1)
for k0 in (3500,15000):
    for vid,emax,Q in ((1,56,0),(2,56,0),(3,895,897)):
        worst=min(min(razn(k0,e,vid,Q)) for e in range(0,emax+1))
        print(k0,vid,emax,'наименьший коэффициент',worst,'проходит' if worst>0 else 'НЕТ')
# испорченный вариант: E до 3000 при k0=3500 обязан не пройти
print('проба на отказ:',min(min(razn(3500,e,3,897)) for e in range(0,3000,50))>0)
# лемма 7, шаг 3: на сетке по p, r, u, c противоречие есть всегда при p > 1/8; лемма 9: постоянная; лемма 20: число 444
def konec(p,r,u,c,k7=0.715): # наименьшее значение левой части (3) минус правая: должно быть > 0
    X0=min((2+u)*p*p,c*p*p+k7*p*(1-p)); X1=(2+u)*r*r
    return c*(p+r)-X0-X1-(8/60001+4*u-2*u*(p+r))
def nai(k7,u1=0.0214): return min(konec(.125+i*.3808/400,j*.5058/100,u,c,k7) for i in range(401) for j in range(101) for u in (0,.01,u1) for c in (.9996,1.0001))
print('лемма 7: наименьший запас',round(nai(.715),6),'; испорчено (0,72):',round(nai(.72),6),'; при u=0,022:',round(nai(.715,.022),6))
def Psi(d):
    a,b,c=2+2/d,2+4/d,4+8/d
    return max(1.5*(1+(d-q)*b)+min(1+(d-q)*b,c*q)+2.5*(d-q)*a+(4.5-1/d)*q for q in range(1,d+1))
print('лемма 9: Psi-49d/6 не больше',round(max(Psi(d)-49*d/6 for d in list(range(1,400))+list(range(400,5001,46))),3))
print('лемма 20:',max(e*(4*(h+1)+-(-33//e)+1)*(9-2*h)+8-2*h for h in range(5) for e in (1,3,4,5,7)[:h+1]))

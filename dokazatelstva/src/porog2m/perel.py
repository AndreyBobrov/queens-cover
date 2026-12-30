# лемма 16' и 17': свой пересчёт. Для каждого delta отдельно, по k на сетке, без округлений по delta
import sys
from math import isqrt, ceil
def consts(k,d,general):
    N0=2*k/d
    if not general:
        a1=2+2/d; a2=2+4/d
        return N0,[(a1,a1)],a2,None
    T=2*d*d+2*d
    emax=T/(2*k-2+2*d)     # e_A,e_B
    eta=emax/d
    a1m=2+(eta*N0+2/d)/(1-eta)
    a2=6.4+8.4/d
    for _ in range(30):
        # 2e_A(e_B(N0+1)+d*a2+1) <= (eA+eB)(emax(N0+1)+d a2+1)
        den=(2*k-2+2*d)-(emax*(N0+1)+d*a2+1)
        es=min(T/den,2*emax)
        a2n=2+4/d+es*(N0+a1m)/d
        if abs(a2n-a2)<1e-12: break
        a2=min(a2,a2n)
    # точные alpha при (eA,eB): alpha1A=2+(eB N0/d+2/d)/(1-eB/d)
    f=lambda e:2+(e/d*N0+2/d)/(1-e/d)
    pts=[]
    M=40
    for i in range(M+1):
        eA=emax*i/M
        eB=min(emax,es-eA)
        pts.append((f(eB),f(eA)))   # (alpha1A, alpha1B)
    return N0,pts,a2,(emax,es,a1m)
def spill(k,d,p,lam,beta,general):
    N0,pts,a2,inf=consts(k,d,general)
    kap=lam/(lam-1); worst=(0,)
    for a1A,a1B in pts:
        b1=lam*(d*a1B+p)*(0.5+(a1A+1.5)/(N0-1))
        b2=4.5*beta*d+(1.5+kap)*(d*a2+1)+kap*(d*a1A+1.5*(d*a1B+p))
        def b3(q): return (2.5+.5*a1A)*q+2*kap*(d*d+d)/q+.5*(d*a2+1)+.5*kap*(d*a1B+p)+kap*p
        c=[(b1,1),(b2,2),(b3(beta*d),3),(b3(d),4)]
        worst=max(worst,max(c))
    return worst,a2,inf
def run(k,l2,b2,C2,l1,b1,C1):
    n=4*k+1; D=int(0.002*n+1e-9); r2=r1=(-1e9,)
    mal=mal1=0;A1=A2=0
    ds=list(range(1,D+1)) if D<3000 else sorted(set(list(range(1,200))+[int(1+(D-1)*i/3000) for i in range(3001)]+[isqrt(k-2)+j for j in range(-3,4)]))
    for d in ds:
        for p in (0,1,3,10,50,300,1500,10**5):
            if d*d<k-1:
                w,_,_=spill(k,d,p,l2,b2,False); b=C2[0]*d+C2[1]*p+C2[2]; r2=max(r2,(w[0]-b,w[0]/b,d,p,w[1]))
            else:
                w,a2,inf=spill(k,d,p,l1,b1,True); b=C1[0]*d+C1[1]*p+C1[2]; r1=max(r1,(w[0]-b,w[0]/b,d,p,w[1])); A1=max(A1,inf[2]);A2=max(A2,a2)
    print(k,'Psi2 худш (превыш,доля,d,p,ветвь)',r2,'| Psi1',r1,'| alpha1',round(A1,5),'alpha2',round(A2,5))
for k in (15000,15001,15625,16000,20000,50000,10**5,249999):
    run(k,11.4,.25,(11.80,5.87,19),9.8,.15,(20.55,5.87,19))
for k in (250000,250001,300000,500000,10**6,10**7,10**9):
    run(k,11.7,.25,(11.79,5.90,19),9.8,.15,(20.39,5.90,19))

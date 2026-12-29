"""Независимый пересчёт постоянной леммы B4 (4.3) при tau=1e-3 и 6e-4: сетка по исходным неравенствам пунктов 1-5, без матриц."""
import numpy as np, sys
from math import pi,sqrt
def raschet(tau,N0,em,err,NR=260,NP=361):
    am=(1-tau)/2; aM=(1+tau)/2; D=1+1/N0; Rh=aM/2+1/(2*N0); ga=tau+1/N0; s0=.75+.25*tau+1/(4*N0)
    Cvar=(1+s0)**2/(1-tau); Cuv=(1+s0+.25*(1+tau))/(1-tau); Rm=sqrt((1+tau)/3.5*em)
    L=1+1/(4*N0); l0=am
    def F(t): return (2*L**3-2*(L-l0/2)**3)/(3*l0)+2*L/l0*t*t if t<=l0/2 else l0*l0/12+(L-l0/2+t)**2
    fm=F(aM+1/(2*N0))+F(0); hv=(fm-am*am/6)/em
    best={'A':(-1,),'B':(-1,)}
    ph=np.linspace(0,pi/2,NP); fr=np.linspace(0,1,17)[:,None]
    for R in np.linspace(1e-5,Rm,NR):
        z1=R*np.cos(ph);z2=R*np.sin(ph); e0=3.5*R*R/(1+tau); tot=.75*(z1+z2)+ga
        def vnesh(p1,p2,d):   # max z2(r1-z2/4)+z1(M-z1/4): p1 внешняя масса, p2 внутренняя, d=Delta этой оси
            r1m=(D-am+p2)/2; S=D-(am-p1-p2)/2+d
            a1=np.minimum(D,S-r1m); v1=p2*(r1m-p2/4)+p1*(a1-p1/4)
            M=np.minimum(D,S); r=np.clip(np.minimum(r1m,S-M),0,None); v2=p2*(r-p2/4)+p1*(M-p1/4)
            return np.maximum(v1,v2)
        # А: обе хорошие
        dE=fr*tot; dF=(1-fr)*tot
        r2=(D-am)/2+Rh+z1/4; rho2=(D-am)/2+Rh+z2/4
        X=(vnesh(z1,z2,dE)+2*dE*np.minimum(r2,D/2+dE))/am; Y=(vnesh(z2,z1,dF)+2*dF*np.minimum(rho2,D/2+dF))/am
        for et in np.geomspace(max(e0,1e-9),em,14):
            w=Cuv*et; v=(2*(X*X+Y*Y)+2*w*(X+Y)+w*w-err)/et; i=v.max()
            if i>best['A'][0]: best['A']=(i,R,et)
        # Б: E плохая, F хорошая
        dmin=(am-z1-z2)/2; dFb=tot-dmin; ok=dFb>=0
        if ok.any():
            r2b=(D-am)/2+Rh+z1/4; Xb=(am*r2b-am*am/2+D*z1+z2*z2/4)/am; Yb=(vnesh(z2,z1,np.maximum(dFb,0))+D*np.maximum(dFb,0))/am
            for et in np.geomspace(e0,em,14):
                w=Cuv*et; v=np.where(ok,(2*(Xb*Xb+Yb*Yb)+2*w*(Xb+Yb)+w*w)/et,-1); i=v.max()
                if i>best['B'][0]: best['B']=(i,R,et)
    print('tau',tau,'N0',N0,'фи_макс %.5f хвост %.3f Cvar %.4f'%(fm,hv,Cvar),'А %.4f Б %.4f'%(best['A'][0]+Cvar,best['B'][0]+Cvar),'-> C43 =',round(max(hv,best['A'][0]+Cvar,best['B'][0]+Cvar),3),flush=True)
raschet(1e-3,1e6,.135,.00121); raschet(6e-4,2.2e8,.135,.00044)

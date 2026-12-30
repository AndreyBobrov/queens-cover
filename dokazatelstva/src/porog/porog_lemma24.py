"""Лемма 2.4 (2.14) в трудном случае: есть диагонали вне отрезков (B > 0). Множества по 60-400 точек, отражённые отрезки с порчей. Нужен numpy. Запуск: porog_lemma24.py зерно"""
import random,sys,time
from math import sqrt
import numpy as np
random.seed(int(sys.argv[1])); T=time.time(); n=bad=0; mx=0
while time.time()-T<25:
    w=random.randint(30,200); a=random.randint(0,w); cx,cy=random.randint(-20,20),random.randint(-20,20)
    E={cx+s*(a+i) for i in range(w) for s in (1,-1)}; F={cy+s*(a+i) for i in range(w) for s in (1,-1)}
    for S,c in ((E,cx),(F,cy)):
        q=random.randint(0,3)                       # перенести q крайних точек с одной стороны на другую или дальше
        for _ in range(q):
            x=random.choice([max(S),min(S),c+a,c-a]); S.discard(x); S.add(random.choice([max(S)+random.randint(1,4),min(S)-random.randint(1,4),c+random.randint(-a,a)]))
    r=w+random.randint(-1,1); s0,d0=cx+cy,cy-cx; U=np.zeros(4001,bool); V=np.zeros(4001,bool); U[2000+s0-r+1:2000+s0+r]=1; V[2000+d0-r+1:2000+d0+r]=1; IU,IV=U.copy(),V.copy()
    e=np.array(sorted(E)); f=np.array(sorted(F)); X,Y=np.meshgrid(e,f)
    while True:                                     # докрыть жадно самой полезной диагональю
        m=~(U[2000+X+Y]|V[2000+Y-X])
        if not m.any(): break
        cs=np.bincount((2000+X+Y)[m],minlength=4001); cd=np.bincount((2000+Y-X)[m],minlength=4001)
        if cs.max()>=cd.max(): U[cs.argmax()]=1
        else: V[cd.argmax()]=1
    B=(int((U&~IU).sum())+int((V&~IV).sum()))*min(len(e),len(f)); R=(2*r-2)/2+1; z=sqrt(2*B); A=len(e)+len(f); g=max(0,2*R-A/2); D=max(e[-1]-e[0],f[-1]-f[0])+1
    if B==0 or 4*z+2*g>=min(len(e),len(f)): continue
    l=abs((e-(s0-d0)/2).sum())+abs((f-(s0+d0)/2).sum()); rr=z*(2*D-A/2+6*z+4*g)+(D+4*(z+g))*(z+g); n+=1; mx=max(mx,l/rr); bad+=l>rr
print('трудных испытаний',n,'нарушений',bad,'наибольшая доля',round(float(mx),3))

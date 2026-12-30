"""Независимый пересчёт всех чисел теорем 3.4 и 4.5 из porog.md и постоянной леммы 4.3. Нужен numpy."""
import numpy as np
from math import pi,sqrt,log10
print('--- теорема 3.4'); kf=5e19; rho=5e-16; eps=1.474e-6; G=150000; em=1e-5; ts=1e-6
Q=sqrt(3*pi/(34*kf)); c1=.5*4*pi**2*(rho/2/Q)**2*1.0001; c2=sqrt(102*pi/kf)
ver=max(3*pi/(2*kf*Q)+17*kf*0, 17*Q)  # значения на концах, n -> беск.
dA=eps+2*rho+sqrt(2/eps)*max(c1,c2); print('дельта_A',dA,'<4.43e-6',dA<4.43e-6,'; точнее вдвое меньше второе слагаемое:',ver,c2)
E=88*4.43e-6+16*em+16*rho+16*em*rho; print('E[eta]',E,E<=5.499e-4)
lM=log10(2)+1.0001*kf*log10(4); lN0=4e19-lM-log10(2); tr=log10(4*G/em)+(2.001/rho)*log10(1+4/em); print('log M',lM,'log N0',lN0,'обрезка',tr,tr<lN0-16)
z=sqrt(.031*(1+ts)/2); A1=(5.00001+20.0001*z)*sqrt(.5*(1+ts)); uv=2.002*sqrt(.031); K=1.001*(2*A1**2+2*A1*uv+uv**2); C=max(K,2.13/.031)+3.09; print('A1',A1,'коэф',K,2.13/.031,'C',C)
s=1/24+C*5.499e-4+4.13*7.5/G+1e-6; print('сумма дисперсий',s,'< 1/12:',s<1/12-1e-6)
print('--- теорема 4.5'); kf=1.2e16; rho=2e-13; eps=2.19e-5; G=250000; em=5e-6
Q=sqrt(.915*pi/(9.7625*kf)); c1=pi**2/6*1.0001*(rho/Q)**2; c2=2*sqrt(.915*pi*9.7625/kf); dA=2/3*eps+rho+sqrt(2.0002/eps)*max(c1,c2); print('дельта_ср',dA,dA<4.4e-5)
E=48*dA+16*em+8*rho+1e-9
a=[2]; [a.append(a[-1]**2-a[-1]+1) for _ in range(7)]; hs=sum(log10(x)/x for x in a[:7]); lM=log10(2)+8*log10(kf)+kf*hs; lN0=6e15-lM-log10(2); tr=log10(4*G/em)+(2.001/rho)*log10(1+4/em); print('основание Хэнсона',10**hs,'log M',lM,'log N0',lN0,'обрезка',tr,tr<lN0-14, 'границы Хэнсона',2*a[6]<=kf<a[7])
# лемма 4.3: наибольшее отношение по сетке, из неравенств пунктов 1-5, без собственных значений
ga=1.01e-6; am=(1-ts)/2; D=1+1e-12; best={'A':0,'B':0}; arg={}
Rm=sqrt((1+ts)/3.5*.142)
for R in np.linspace(1e-4,Rm,400):
    ph=np.linspace(0,pi/2,721); z1=R*np.cos(ph); z2=R*np.sin(ph); tot=.75*(z1+z2)+ga; mn=np.minimum(z1,z2); e0=3.5*R*R/(1+ts)
    X0=np.maximum(.5*z1+.25*z2,z1-.25*z2)+R*R/4+1e-6*R; Y0=np.maximum(.5*z2+.25*z1,z2-.25*z1)+R*R/4+1e-6*R
    for et in np.linspace(e0,.142,12):
        w=2.002/(1-ts)*et
        for f in np.linspace(0,1,21):
            X=(X0+mn*f*tot+(1.000004+.5*z1)*f*tot)/am; Y=(Y0+mn*(1-f)*tot+(1.000004+.5*z2)*(1-f)*tot)/am
            v=(2*(X*X+Y*Y)+2*w*(X+Y)+w*w-1e-7)/et; i=v.argmax()
            if v[i]>best['A']: best['A']=v[i]; arg['A']=(R,ph[i],f,et)
        s=z1+z2; dF=1.25*s+ga-am/2; ok=dF>=0
        if ok.any():
            X=.250002+2.25001*z1+.50001*z2**2; Y=(Y0+(mn+D)*dF)/am; v=np.where(ok,(2*(X*X+Y*Y)+2*w*(X+Y)+w*w)/et,0); i=v.argmax()
            if v[i]>best['B']: best['B']=v[i]; arg['B']=(R,ph[i],et)
print('лемма 4.3, мой наибольший коэффициент без дисперсии:',best,'заявлено 15.236 и 14.545',arg)
C=max(best['A'],best['B'],(113/48+1e-5-(1-ts)**2/24)/.142-3.09)+3.09; s=1/24+18.35*E+2.355*7.5/G+1e-6; print('C',C,'<=18.35',C<=18.35,'; E[eta]',E,'; сумма',s,'< 1/12:',s<1/12-1e-6)
print('--- замечание: в случае 2 наибольшее значение выпуклой функции на концах равно sqrt(ab/k), а не 2 sqrt(ab/k); поэтому хватает k_fact = 3e15')
kf=3e15; Q=sqrt(.915*pi/(9.7625*kf)); c1=pi**2/6*1.0001*(rho/Q)**2; kon=sqrt(.915*pi*9.7625/kf); dA=2/3*eps+rho+sqrt(2.0002/eps)*max(c1,kon+1e-14)+1e-11
lM=log10(2)+8*log10(kf)+kf*hs; lN0=1.5e15-lM-log10(2); E=48*dA+16*em+8*rho+1e-9; s=1/24+18.35*E+2.355*7.5/G+1e-6
print('Q/n',Q,'<1e-7',Q<1e-7,'; дельта_ср',dA,dA<4.4e-5,'; log M',lM,'log N0',lN0,'обрезка',tr,tr<lN0-14,'; границы Хэнсона',2*a[6]<=kf<a[7],'; сумма',s,'< 1/12:',s<1/12-1e-6)

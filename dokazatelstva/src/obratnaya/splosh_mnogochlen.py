"""splosh.md, раздел 5: разность левой и правой части при R = 2k-u это многочлен от x = k-k0 с положительными коэффициентами. Точные дроби."""
from fractions import Fraction as Fr
from splosh2_chisla import cep, raznost
f=lambda N:Fr(N*(N*N-1),3)
def D(k,T,u):
    c=cep(T); R=2*k-u
    return Fr(R*(R+1)*(2*R+1),6)+u*R*R-2*f(k+2)-2*f(k-1)-Fr((2*k+1)*(c['dU']**2+c['dV']**2),4)-(c['lish']+T)*R*R
def koef(g):   # многочлен 3-й степени по четырём точкам
    y=[g(x) for x in range(4)]; d=[y]
    while len(d[-1])>1: d.append([b-a for a,b in zip(d[-1],d[-1][1:])])
    a0,a1,a2,a3=(d[i][0] for i in range(4)); c3=a3/6; c2=a2/2-a3/2; c1=a1-a2/2+a3/3
    assert all(c3*x**3+c2*x*x+c1*x+a0==g(x) for x in (4,5,17,1000)); return c3,c2,c1,a0
for T,k0,u in ((0, 320, 39), (1, 264, 33), (2, 209, 15), (3, 153, 11), (4, 97, 9)):
    k=koef(lambda x:D(k0+x,T,u)); assert all(z>0 for z in k)
    assert all(raznost(q,T,2*q-u)>=D(q,T,u) for q in (k0,k0+1,k0+50,587 if k0<587 else k0+9))   # все распределения повторов не хуже
    print(f'T={T} k0={k0} n>={4*k0+1} u={u}: x^3 {k[0]}, x^2 {k[1]}, x {k[2]}, свободный {k[3]}')

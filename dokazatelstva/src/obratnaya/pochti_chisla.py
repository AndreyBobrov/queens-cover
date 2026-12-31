"""pochti.md: все числа. Почти сплошной край: c+1, c+2 свободны, среди c+3..c+M не больше HM дыр; так же сверху; W>=H.
p строк пропущено снизу и сверху вместе (g'=g+p). Точные дроби, финиш из splosh2_chisla (теорема Ж1)."""
from fractions import Fraction as Fr
import splosh2_chisla as s
def tonko(g): return max((4*g+6-4*h)*(1+h) for h in range(g+1))      # лишних одного вида, если каждая дыра стоит двух потерь
def sdvig(l,g,p=0): return 14+p+2*g+2*l                               # разность середин (|E0-E1|<=6, |F0-F1|<=6+p)
def grubo(p,HM,M,k):   # первый проход и лемма 3: на сколько кусок уходит за угол
    g=4+p; l=(4*g+6)*(1+HM); assert l<k-8 and M-1-HM>2*g+2*(g+1); sd=sdvig(l,g,p); raz=10+l
    return l,sd,raz,(2*(k-p-1-Fr(g,2)-l)-4-(sd+raz))/2
f=lambda N:Fr(N*(N*N-1),3)
def D(k,T,p,u):
    g=4-T+p; l=tonko(g); R=2*k-u; return Fr(R*(R+1)*(2*R+1),6)+u*R*R-2*f(k+2)-2*f(k-1)-Fr((2*k+1)*sdvig(l,g,p)**2,2)-(2*l+T)*R*R
def zapas(k,T,p):
    g=4-T+p; l=tonko(g); c=dict(dU=sdvig(l,g,p),dV=sdvig(l,g,p),lish=2*l); s.cep=lambda _:c
    return max(s.raznost(k,T,k*z//20)/Fr(k)**3 for z in range(26,39)),l,c['dU']
if __name__=='__main__':
    from splosh_mnogochlen import koef
    print('l по g:',[tonko(g) for g in range(8)])
    for p in range(4):
        l,sd,raz,men=grubo(p,5,37,587); assert men>37
        print(f'p={p}: грубо l={l}, сдвиг {sd}, размеры {raz}, кусок уходит за угол на {float(men):.1f} > 37')
        for T in range(5):
            u=next((u for u in range(T,400) if all(z>0 for z in koef(lambda x:D(587+x,T,p,u)))),None); assert u is not None
            best=max(range(u,400),key=lambda q:D(587,T,p,q)); K=koef(lambda x:D(587+x,T,p,best)); assert all(z>0 for z in K)
            print(f'   T={T}: l={tonko(4-T+p)}, Δ={sdvig(tonko(4-T+p),4-T+p,p)}, u={best}, коэффициенты',[round(float(z),1) for z in K])
    print('запас при k=587 (доля k^3), худший T:',{p:round(float(min(zapas(587,T,p)[0] for T in range(5))),3) for p in range(5)})

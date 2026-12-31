"""Сплошные края: цепочка постоянных с усилениями рецензента (А, В) и потенциалом min(t²,R²) (теорема Ж1). Точные дроби.
T повторов всего: g=4-T. Печатает для каждого T наименьшее k, с которого противоречие есть при всех проверенных k."""
from fractions import Fraction as Fr
from functools import lru_cache
def cep(T):
    g=4-T; L=2*g; Ls=2*(g+2); l1=L+Ls+2; lish=2*l1            # потери двух строк, лишних каждого вида и всего
    raz=(2)-(-4-T-l1)                                          # |J| от k-4-T-l1 до k+2
    D=lish+L+Ls                                                # руки на строках c и c+1
    stolb=2*D+L; strok=stolb+T                                 # не хватает столбцов и строк в случае 2
    th=2*D+2+2*L-2; ph=2*(strok+lish)+2+2*L-2
    ds=Fr(2*raz+th+ph,2); dk=th+ds
    dU=max(2*D+1+raz,ds+raz); dV=max(2*D+1+raz,Fr(th+ph,2))   # разности: κ+λ = θ-φ+2c-2a, размеры не нужны (в Lean serediny_sil)
    return dict(T=T,g=g,l1=l1,lish=lish,raz=raz,D=D,stolb=stolb,strok=strok,th=th,ph=ph,ds=ds,dk=dk,dU=dU,dV=dV)
def osi(m,R2):   # сумма min(((t-1)/2)^2, (R/2)^2), t=1..m; R2 = R (целое)
    q=min(m,R2+1)                                              # (t-1)/2 <= R/2 при t <= R+1
    return Fr((q-1)*q*(2*q-1),24)+(m-q)*Fr(R2*R2,4)
def sprava(k,c,R,rSD):   # куски: N0+N1 <= 2k+1, каждый <= k+2; наибольшее при (k+2,k-1)
    s=0
    for d in (c['dU'],c['dV']):
        s+=sum(Fr(N*(N*N-1),3) for N in (k+2,k-1))+(2*k+1)*Fr(d,2)**2
    return s+(c['lish']+rSD)*R*R
def raznost(k,T,R):
    c=cep(T); w=None
    for rC in range(T+1):
        for rR in range(T+1-rC):
            x=2*osi(2*k+1-rC,R)+2*osi(2*k+1-rR,R)-sprava(k,c,R,T-rC-rR); w=x if w is None else min(w,x)
    return w
if __name__=='__main__':
    for T in range(5):
        c=cep(T); ok=lambda k:any(raznost(k,T,k*z//20)>0 for z in range(26,38))
        k0=next(k for k in range(40,3000) if all(ok(k+i) for i in (0,1,2,5,10)))
        assert all(ok(k) for k in range(k0,k0+400)) and all(ok(k) for k in range(k0+400,20000,373))
        print({a:str(b) for a,b in c.items()},'-> k >=',k0,'n >=',4*k0+1)
    print('запас при k=587, доля от левой части, по T:',[max((float(raznost(587,T,587*z//20)/ (4*osi(2*587+1,587*z//20))),z/20) for z in range(26,38)) for T in range(5)])
    # независимая сверка osi прямой суммой
    assert all(osi(m,R)==sum(min(Fr((t-1)**2,4),Fr(R*R,4)) for t in range(1,m+1)) for m in (1,7,50,81) for R in (3,10,79,80,200))

# К kraj-bez-progressij.md, теорема 7г: самый короткий возможный хвост (первая программа, автор теоремы). Запуск: python3 reshpoln2.py k d h i m0 [tolko]
# h дыр в решётке, i свободных строк ниже неё, m0 свободных строк между f и f+d. tolko = 1: в m(q) брать только число k/q+const (так доказывается переход ко всем большим k).
# Правило 2 записано готовыми границами (в hvosty7g.cpp прямым счётом клеток).
import sys, time
from fractions import Fraction as Fr
def m(q,k,tolko=0):   # лемма К: мест одного класса по модулю q на строке, без её потерь
    v=[] if tolko else [Fr(4*k,q)+1]
    if 3*q*q+19<=k: v+=([] if tolko else [Fr(2*k+2,q)+2])+[(Fr(k,q)+Fr(13*q,2)+7-Fr(14,q)) if q%2==0 else (Fr(k,q)+9*q+2-Fr(13,2*q))]
    return min(v)
class Stop(Exception): pass
def naim(k,d,h,i0,m0,tolko=0,sek=600):
    M=2*d; Lc=8+2*i0;   # строка f и столбец a выше неё: стороны одного прямоугольника, потерь вместе не больше 2(4+i0)
    vn=(1+h)*(18+4*i0+2*m0)+d; Q=Fr(2*k-9,2)-Fr(3*i0,2)-vn; dob=Lc
    m1={q:float(m(q,k,tolko)+Fr(3*i0,2)) for q in range(2,M+1) if M%q==0}; Q=float(Q); BIG=10**6; t0=time.time()
    def mozhno(cap):
        cap=[min(c,m1[M]+dob) for c in cap]
        for q,mq in m1.items():
            if sum(min(sum(cap[r] for r in range(u,M,q)),mq) for u in range(q))+dob<Q: return False
        return True
    def uslov(kap,x):
        out=[]
        for s in range(M):
            t=(kap-s)%M; w1=(s+t-kap)//M; r=(s-t)%M; w2=(r-(s-t))//M; svob=t%d==0
            L=Lc+h if svob else Lc; kon=max(1,w1-x)+L-1
            var=[(s,kon+x-w1+1),(r,2*(kon+1)+x-w1-w2)]
            if not svob: var.append((t,kon+2*(Lc+h)+1))
            out.append(var)
        return out
    def est(x):
        vid=set()
        def f(cap):
            if time.time()-t0>sek: raise Stop
            if min(cap)<x or not mozhno(cap): return None
            if cap in vid: return None
            vid.add(cap)
            for kap in range(M):
                if cap[kap]>=BIG: continue
                for var in uslov(kap,cap[kap]):
                    if any(cap[v]<=c or v==kap and c>=cap[v] for v,c in var): continue
                    for v,c in sorted(set(var),key=lambda z:-z[1]):
                        cc=list(cap); cc[v]=c; z=f(tuple(cc))
                        if z: return z
                    return None
            return cap
        for kap in range(M):
            cap=[BIG]*M; cap[kap]=x; z=f(tuple(cap))
            if z: return z
        return None
    x=0
    while x<300:
        z=est(x)
        if z: return x,z
        x+=1
    return 300,None
if __name__=='__main__':
    k,d,h,i0,m0=map(int,sys.argv[1:6])
    try:
        x,z=naim(k,d,h,i0,m0,int(sys.argv[6]) if len(sys.argv)>6 else 0); print(f'k={k} d={d} h={h} i={i0} m0={m0}: хвосты не короче {x}, разности подряд до {2*d*x-1}; потолки',*[v if v<10**6 else 'любой' for v in z])
    except Stop: print('не успел')

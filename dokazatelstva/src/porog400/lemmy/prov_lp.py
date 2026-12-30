# лемма 2 линейным программированием на малых модулях. запуск из этой папки: python3 prov_lp.py секунды (нужен numpy)
import sys; sys.dont_write_bytecode=True
sys.path.insert(0,'.')
import numpy as np, time
from lp import simplex
def V2b(m,q,c=4.,con=5.5,al=2.,a2=2.,eps=0.,p=0.):
    P=eps+(m-q)*a2; pts=[P] if c*q>=P else [c*q,P]; f=lambda z:max(z-c*q,0)/m
    return max(1.5*P+v+2.5*(m-q)*(al-f(v)) for v in pts)+1.5*p+con*q   # W из леммы 2
def lpv(m,I,f,rng,mode):
    par=m%2==0; q=len(I)
    def baza(t):
        g=[list(range(m))] if t<2 or not par else [list(range(0,m,2)),list(range(1,m,2))]; cols=[]
        for h in g:
            for a in h[:-1]: v=np.zeros(m); v[a]=1; v[h[-1]]=-1; cols.append(v)
        return np.array(cols).T
    B=[baza(t) for t in range(4)]; of=np.cumsum([0]+[b.shape[1] for b in B]); N=of[-1]
    def e(t,i): v=np.zeros(N); v[of[t]:of[t+1]]=B[t][i%m]; return v
    A=[];b=[]
    for i in range(m):
        for j in range(m): A.append(-(e(2,i+j)+e(3,j-i)-e(0,i)-e(1,j))); b.append(2.)
    c=np.zeros(N); k=0
    for i in I:
        l=f-i
        for h in I:
            j=h+l; w=(rng.random()<mode)
            if w: c+=(1.5*e(3,l)+e(2,h+j)-.5*e(0,h)-1.5*e(1,j))/q; k+=4/q
            else: c+=(e(3,l)+.5*e(2,h+j)-.5*e(0,h)-.5*e(1,j))/q; k+=3.5/q
    A=np.array(A); r=simplex(np.concatenate([c,-c]),np.hstack([A,-A]),np.array(b))
    return None if r is None or r==np.inf else r+k
if __name__=='__main__':
    rng=np.random.default_rng(1); T=float(sys.argv[1]); t0=time.time(); n=0; bad=0; b1=b2=b3=0; wr=0; w2={}; none=0
    while time.time()-t0<T:
        m=int(rng.integers(3,12)); q=int(rng.integers(1,m+1)); I=sorted(rng.choice(m,q,replace=False).tolist()); r=lpv(m,I,int(rng.integers(m)),rng,rng.choice([0,1,.5,.8]))
        if r is None: none+=1; continue
        n+=1; V=V2b(m,q); bad+=r>V+1e-6; b1+=r>V2b(m,q,con=3)+1e-6; b2+=r>V2b(m,q,c=1.)+1e-6; b3+=r>V-2.5*(m-q)+1e-6; wr=max(wr,r/V); w2[m]=max(w2.get(m,0),r/m)
    print('sluchaev',n,'bez otveta',none,'narusheniy',bad,'; isporcheny: con=3:',b1,' c=1:',b2,' X,Y vdvoe:',b3,'; max LP/ocenka',round(wr,4)); print({m:round(v,3) for m,v in sorted(w2.items())})

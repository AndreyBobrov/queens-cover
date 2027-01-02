# Рецензент 8. Оценка (П3): E(m, VD, VS) своим симплексом (numpy) и проверка ответа точными дробями через множители (двойственная задача).
# Переменные x_i, y_j, s_t, d_r свободного знака. Строка 0 в классе строк 0; разность столбца i лежит в классе -i, сумма в классе i.
import sys, itertools
import numpy as np
from fractions import Fraction as Fr
def usl(m):
    N=4*m; A=[]; b=[]
    def le(d,v):
        r=[Fr(0)]*N
        for k,c in d: r[k]+=c
        A.append(r); b.append(Fr(v))
    X=lambda i:i%m; Y=lambda i:m+i%m; S=lambda i:2*m+i%m; D=lambda i:3*m+i%m
    for i in range(m):
        for j in range(m): le([(X(i),1),(Y(j),1),(S(i+j),-1),(D(j-i),-1)],2)
    a=2+Fr(2,m); be=2+Fr(4,m)
    for i in range(m): le([(X(i),1)],a); le([(Y(i),1)],a); le([(S(i),-1)],be); le([(D(i),-1)],be)
    for f,z,v in ((X,-1,0),(Y,-1,0),(S,1,1),(D,1,1)):
        le([(f(i),z) for i in range(m)],v)
        if m%2==0:
            for p in (0,1): le([(f(i),z) for i in range(p,m,2)],3 if z<0 else 2)
    return A,b
def simpl(c,A,b):
    M,N=A.shape; T=np.hstack([A,-A,np.eye(M),b[:,None]]); z=np.concatenate([-c,c,np.zeros(M+1)]); B=list(range(2*N,2*N+M))
    rng=np.random.default_rng(1); T[:,-1]+=1e-7*rng.random(M)
    for it in range(20000):
        q=int(np.argmin(z[:-1]))
        if z[q]>-1e-9: break
        col=T[:,q]; ok=col>1e-9
        assert ok.any()
        rat=np.where(ok,T[:,-1]/np.where(ok,col,1),np.inf); i=int(np.argmin(rat))
        T[i]/=T[i,q]; f=T[:,q].copy(); f[i]=0; T-=np.outer(f,T[i]); z-=z[q]*T[i]; B[i]=q
    else: raise Exception('dolgo')
    return z[2*N:2*N+M]
def E(m,VD,VS,pech=False):
    A,b=usl(m); An=np.array([[float(x) for x in r] for r in A]); bn=np.array([float(x) for x in b]); N=4*m
    vid=[('D',i) for i in range(m) if VD>>i&1]+[('S',i) for i in range(m) if VS>>i&1]; h=Fr(1,2); best=None
    for ch in itertools.product((1,2),repeat=len(vid)):
        c=[Fr(0)]*N; k=Fr(0)
        for (t,i),w in zip(vid,ch):
            s,d=2*m+i,3*m+(-i)%m
            if t=='S': s,d=d,s
            c[i]-=3*h
            if w==1: c[m]-=h; c[s]+=1; c[d]+=h; k+=3*h
            else: c[m]-=3*h; c[s]+=3*h; c[d]+=1; k+=2
        y=simpl(np.array([float(x) for x in c]),An,bn); dobr=False
        for den in (60,2520,27720,360360,10**7):
            yy=[max(Fr(0),Fr(float(v)).limit_denominator(den)) for v in y]
            nz=[i for i,v in enumerate(yy) if v]
            if all(sum(yy[i]*A[i][j] for i in nz)==c[j] for j in range(N)): dobr=True; break
        if not dobr: return None
        v=sum(yy[i]*b[i] for i in nz)+k
        if best is None or v>best: best=v
    return best
if __name__=='__main__':
    if sys.argv[1]=='odin':
        for m in range(int(sys.argv[2]),int(sys.argv[3])+1):
            e=E(m,1,0); e2=E(m,0,1); print(m,e,float(e) if e is not None else None,'summy:',e2,flush=True)
    else:
        a=list(map(int,sys.argv[1:]))
        for i in range(0,len(a),3): e=E(*a[i:i+3]); print(*a[i:i+3],e,float(e))

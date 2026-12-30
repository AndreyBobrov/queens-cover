"""Худший перелив при общих ограничениях на отклонения размеров классов (мод m, доли). Переменные x_i=|A_i|-N0, y_j, s, d; g_ij = s_{i+j}+d_{j-i}+2-x_i-y_j >= 0, суммы нулевые.
Для множества I (классы с переливом, по модулю m) средний избыток: сумма по i из I min по опорам i' из I. Здесь I = {0}: V = d/2+(x0-y)+/2+g+2.5, вклад V/m на единицу delta."""
import numpy as np
def simplex(c,A,b):   # max c x, A x <= b, x >= 0, b >= 0
    m,n=A.shape; T=np.zeros((m+1,n+m+1)); T[:m,:n]=A; T[:m,n:n+m]=np.eye(m); T[:m,-1]=b; T[m,:n]=-c; B=list(range(n,n+m))
    for it in range(20000):
        j=int(np.argmin(T[m,:-1])) if it<3000 else next((k for k in range(n+m) if T[m,k]<-1e-9),-1)
        if j<0 or T[m,j]>-1e-9: return T[m,-1]
        col=T[:m,j]; r=np.where(col>1e-9,T[:m,-1]/np.where(col>1e-9,col,1),np.inf); i=int(np.argmin(r))
        if r[i]==np.inf: return np.inf
        T[i]/=T[i,j]
        for k in range(m+1):
            if k!=i and abs(T[k,j])>1e-12: T[k]-=T[k,j]*T[i]
        B[i]=j
    return None
def V(m,l):
    # свободные переменные z = z+ - z-; последняя каждого вида выражена через остальные (сумма 0)
    N=4*(m-1); 
    def e(t,i):
        v=np.zeros(N); i%=m
        if i<m-1: v[t*(m-1)+i]=1
        else: v[t*(m-1):(t+1)*(m-1)]=-1
        return v
    rows=[];b=[]
    for i in range(m):
        for j in range(m): rows.append(-(e(2,i+j)+e(3,j-i)-e(0,i)-e(1,j))); b.append(2.0)
    A=np.array(rows); A=np.hstack([A,-A]); b=np.array(b); best=0
    j=l%m; g=e(2,j)+e(3,l)-e(0,0)-e(1,j)
    for w in (0,1):
        c=.5*e(3,l)+w*.5*(e(0,0)-e(1,j))+g; r=simplex(np.concatenate([c,-c]),A,b); best=max(best,r+2+2.5)
    return best
if __name__=="__main__":
  for m in range(2,13): 
      v=[V(m,l) for l in range(m)]; print(f'm={m}: V до {max(v):.3f}, перелив на delta: {max(v)/m:.3f}  (сейчас доказано 11.8)')

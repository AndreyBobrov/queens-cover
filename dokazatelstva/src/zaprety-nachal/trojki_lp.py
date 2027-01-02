"""E(m) из recenzent5/ITOG5.md, раздел 1: симплекс в точных дробях, своя запись. python3 trojki_lp.py 2 3 4 6
Отклонения размеров классов: |A_i| = 2k/m+a_i, так же b, s, d. Разностей класса i на крайней строке не меньше |A_i| минус большее из (|S|+g+1)/2 и (|S|+|A_i|-|B_j|)/2+g, g = |S|+|D|+2-|A_i|-|B_j|; отклонение от k/m:
 (1) 3a/2+b/2-s-d/2-3/2;  (2) 3a/2+3b/2-3s/2-d-2. Ищем наименьшее. Для сумм меняются ролями s и d."""
import sys
from fractions import Fraction as F
def simplex(c,A,b):
    # максимум c*x, A x <= b, x >= 0, b >= 0 (иначе двухфазный через добавку x0)
    m,n=len(A),len(c); T=[[F(v) for v in A[i]]+[F(int(i==j)) for j in range(m)]+[F(-1),F(b[i])] for i in range(m)]; B=[n+i for i in range(m)]; N=n+m
    def piv(T,z,B,r,j):
        p=T[r][j]; T[r]=[v/p if v else v for v in T[r]]; R=T[r]; nz=[i for i,v in enumerate(R) if v]
        for row in T+[z]:
            if row is not R and row[j]:
                f=row[j]
                for i in nz: row[i]-=f*R[i]
        B[r]=j
    def hod(T,z,B,zapret):
        it=0
        while 1:
            it+=1; cand=[j for j in range(N+1) if z[j]<0 and j not in zapret]
            if not cand: return
            j=min(cand,key=lambda q:z[q]) if it<200 else cand[0]  # потом правило Бленда
            r=None
            for i in range(m):
                if T[i][j]>0:
                    k=(T[i][-1]/T[i][j],B[i])
                    if r is None or k<r[0]: r=(k,i)
            if r is None: raise Exception('не ограничено')
            piv(T,z,B,r[1],j)
    if min(b)<0:
        z=[F(0)]*(N+2); z[N]=F(1); r=min(range(m),key=lambda i:b[i]); piv(T,z,B,r,N); hod(T,z,B,()); assert z[-1]==0,'нет решений'
        if N in B:
            r=B.index(N); j=next(j for j in range(N) if T[r][j]); piv(T,z,B,r,j)
    z=[-F(v) for v in c]+[F(0)]*(m+2)
    for i,j in enumerate(B):
        if z[j]:
            f=z[j]
            for q in range(N+2): z[q]-=f*T[i][q]
    hod(T,z,B,(N,)); x=[F(0)]*(N+1)
    for i,j in enumerate(B): x[j]=T[i][-1]
    return z[-1],x[:n]
def E(m,bez=()):
    # переменные со сдвигом: a = up-a', b = up-b' (a', b' >= 0), s = s'-lo, d = d'-lo
    up=F(2)+F(2,m); lo=F(2)+F(4,m); n=4*m; hud=None
    a=lambda i:i%m; b=lambda j:m+j%m; s=lambda t:2*m+t%m; d=lambda t:3*m+t%m
    A=[];R=[]
    def ogr(k,pr): # сумма k[x]*отклонение <= pr
        row=[F(0)]*n
        for x,v in k.items():
            if x<2*m: row[x]-=v; pr-=v*up
            else: row[x]+=v; pr+=v*lo
        A.append(row);R.append(pr)
    for i in range(m):
        for j in range(m): ogr({a(i):F(1),b(j):F(1),s(i+j):F(-1),d(j-i):F(-1)},F(2))
    for bl,zn,pr in ((a,-1,0),(b,-1,0),(s,1,1),(d,1,1)):
        ogr({bl(i):F(zn) for i in range(m)},F(pr))
        if m%2==0 and 'чёт' not in bez:
            for w in (0,1): ogr({bl(i):F(zn) for i in range(w,m,2)},F(3) if zn<0 else F(2))
    for vid in ('разн','сумм'):
        # класс столбцов 0, строка c в классе 0 (по симметрии сдвигов i и j); сумм класс 0, разностей класс 0
        for c in ({a(0):F(3,2),b(0):F(1,2),s(0):F(-1),d(0):F(-1,2)},F(-3,2)),({a(0):F(3,2),b(0):F(3,2),s(0):F(-3,2),d(0):F(-1)},F(-2)):
            k,pos=c; k=dict(k)
            if vid=='сумм': k[s(0)],k[d(0)]=k[d(0)],k[s(0)]
            # максимум минус (сумма k*откл + pos)
            cc=[F(0)]*n; p0=-pos
            for x,v in k.items():
                if x<2*m: cc[x]+=v; p0-=v*up
                else: cc[x]-=v; p0+=v*lo
            z,_=simplex(cc,A,R); z+=p0
            if hud is None or z>hud: hud=z
    return hud
if __name__=='__main__':
    for m in map(int,sys.argv[1:]): e=E(m); print(f'E({m}) = {e} = {float(e):.4f}',flush=True)

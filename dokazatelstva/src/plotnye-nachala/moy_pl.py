# лемма 25 ровно по тексту, точные дроби; наборы узоров из moy_pl.txt (moy_pl 25). Симплекс взят из trojki_lp.py, ответ проверяется двойственными множителями, условия мои.
import sys; sys.dont_write_bytecode=True
from fractions import Fraction as F
from trojki_lp import simplex
def lp(c,A,b): # максимум; проверка: y >= 0, yA >= c, yb = ответ
    z,y=simplex(c,A,b); m=len(A); w,u=simplex([-v for v in b],[[-A[i][j] for i in range(m)] for j in range(len(c))],[-v for v in c]); assert min(u)>=0 and all(sum(u[i]*A[i][j] for i in range(m))>=c[j] for j in range(len(c))); g=sum(u[i]*b[i] for i in range(m)); assert g==z,(g,z); return g
def granitsy(m): # E(m) снизу и E'(m) сверху: отклонения x=up-X, y=up-Y, s=-lo+S, d=-lo+D
    up,lo=2+F(2,m),2+F(4,m); n=4*m; A=[];b=[]
    def st(k,r): # сумма k[(буква,i)]*перем <= r
        row=[F(0)]*n; r=F(r)
        for (q,i),v in k.items():
            t='xysd'.index(q)
            if t<2: row[t*m+i]-=v; r-=v*up
            else: row[t*m+i]+=v; r+=v*lo
        A.append(row); b.append(r)
    for i in range(m):
        for j in range(m): st({('x',i):1,('y',j):1,('s',(i+j)%m):-1,('d',(j-i)%m):-1},2)
    for q in 'xy': st({(q,i):-1 for i in range(m)},0)
    for q in 'sd': st({(q,i):1 for i in range(m)},1)
    if m%2==0:
        for w in (0,1):
            for q in 'xy': st({(q,i):-1 for i in range(w,m,2)},3)
            for q in 'sd': st({(q,i):1 for i in range(w,m,2)},2)
    def naib(k,k0):
        c=[F(0)]*n
        for (q,i),v in k.items():
            t='xysd'.index(q)
            if t<2: c[t*m+i]-=v; k0+=v*up
            else: c[t*m+i]+=v; k0-=v*lo
        return lp(c,A,b)+k0
    h=F(1,2); X,Y,S,D=('x',0),('y',0),('s',0),('d',0)
    e=max(naib({X:-3*h,Y:-h,S:1,D:h},3*h),naib({X:-3*h,Y:-3*h,S:3*h,D:1},F(2)))
    e1=max(naib({D:1,S:h,X:-h,Y:-h},3*h),naib({D:3*h,S:1,X:-h,Y:-3*h},F(2))) # d/2+g/2+1/2 и d/2+(x-y)/2+g при g=s+d+2-x-y
    return e,e1
L=[l.split() for l in open('moy_pl.txt')]; M,h,l=map(int,L[0]); dr=lambda s:F(s).limit_denominator(5000)
B={int(x[1]):dr(x[2])+F(1,1000) for x in L if x[0]=='B'}; U=[[dr(v) for v in x[2:]] for x in L if x[0]=='U']; pr=[x[1]=='1' for x in L if x[0]=='U']; N=[list(map(int,x[1:])) for x in L if x[0]=='N']; assert all(pr)
E={d:granitsy(d) for d in B if d>1}; print("E, E':",{d:(str(a),str(b)) for d,(a,b) in E.items()}); kmax=F(0); por=int(sys.argv[1]) if len(sys.argv)>1 else 0 # порча: 1 без краёв слева и справа не бывает; 2: E вдвое больше
for z in N:
    A=[];b=[]; r=len(z)
    for d in E:
        kr=2*-(-(21+11*h)//d); e,e1=E[d]; e*=1+(por==2)
        for s in (0,1):
            for i in range(d):
                g=[sum(U[u][s*M+y] for y in range(i,M,d)) for u in z]; A.append([-v for v in g]+[F(1,d)]); b.append(e+B[d]+kr); A.append(g+[-F(1,d)]); b.append(e1+l+B[d])
    for s in (0,1): A.append([-sum(U[u][s*M:s*M+M]) for u in z]+[F(1)]); b.append(F(9,2)+B[1]+2*(21+11*h))
    A.append([F(1)]*r+[F(-4)]); b.append(F(1)); z_,x=simplex([F(0)]*r+[F(1)],A,b); kmax=max(kmax,z_)
print(f'M={M} h={h} l={l}: наборов {len(N)}, наибольшее годное k = {float(kmax):.2f}, запрещено с {int(kmax)+1}')

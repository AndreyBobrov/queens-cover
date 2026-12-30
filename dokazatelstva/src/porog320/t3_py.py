# теорема T3, лемма H, Psi, M(R): отдельный счёт по формулам текста, без общего кода с prov3
from functools import lru_cache
import math
k=80000; n=4*k+1; LIM=107*n//10000
@lru_cache(None)
def Psi0(d):
    a=2+2/d; a2=2+4/d; c=a2+2*a-2; b=0
    for q in range(1,d+1):
        P=1+(d-q)*a2; vs={0,P,min(c*q,P)}|({P*i/12 for i in range(13)} if d<60 else set())
        for v in vs: b=max(b,1.5*P+v+2.5*(d-q)*(a-max(0,v-c*q)/d)+(4.5+a/2)*q)
    return b
@lru_cache(None)
def c(j,m):
    if j==0: return 0 if m==0 else math.inf
    if j==1: return m
    return min([c(j-1,m)]+[c(j-1,t)+(m-t)/t for t in range(1,m)])
@lru_cache(None)
def MM(R):
    return max(min(max((c(j,a)+c(i,R-a))/2,1.5*(j+i)) for j in ([0] if a==0 else [1,2,3,4]) for i in ([0] if a==R else [1,2,3,4])) for a in range(R+1))
@lru_cache(None)
def I(L,p,d):
    R=L if p==0 else 8+2*p-L; ps=Psi0(d)+1.5*p; kap=4+10/d
    return min(R*(2*k/d+1)+2*ps+d, R*k/d+2*ps+d+MM(R)*(2*d+p+2)+3*kap*R+3*R)
def Rr(L,p): return L if p==0 else 8+2*p-L
def lem3(L,t,d): # p=0
    N=2*k/d;h=min(N/2+2+2/d+2,N+1); return (8+2*t-2*L)*h+L*(N+1)
def Z0(L,t,d): return min(I(L,0,d),lem3(L,t,d),(2*(4+t)-L)*(2*k/d+1))
dG=[8,8,8,7,9]
def cost(L,t,lo,hi,r,p,D):
    q=max(d*Psi0(d) for d in range(1,hi+1))/(t-dG[L]); h=r+D-1; g=k-1-h-hi-q
    if not(t>dG[L] and h>=2*hi and h+hi+q+2<=k and g>2*h+hi and r+2*D-2+hi<=0.0107*n): return math.inf
    X=Rr(L,p)+2*Rr(L,p+1)+Rr(L,p+2)
    b1=max(Rr(L,s)+d*(X+2)/2+I(L,s,d) for s in (p,p+1) for d in range(D-1,r+2*D-2+hi+1))
    m=2*(4+p+D)-L; return max(b1,L+max(Z0(L,t,d) for d in range(lo,hi+1))+m*(2*k/g+1)+m*(2*k/(g-hi)+1))
w=0;cnt=0;better=0
for i,s in enumerate(open('t3p.txt')):
    f=s.split()[1:]; L,t,lo,hi,M,r,p,D=map(int,f[:8]); v=float(f[8]); w=max(w,abs(cost(L,t,lo,hi,r,p,D)-v)); cnt+=1
    if i%7==0: better+=min(cost(L,t,lo,hi,r,p,e) for e in range(2*hi-r+1,170))<v-1e-3
print('пар',cnt,'наибольшее расхождение',w,'нашлось D лучше:',better)

"""Рост по k: правило П, цены пары и W из правил о крае (разделы 8 и 16 текста porog14.md). Закрытое при k0 = 3500 обязано остаться закрытым при больших k.
В конце: с какого k правило КР запрещает свободные вместе строки 0, d, 2d. python3 rost14.py зерно секунды"""
import random,sys,time
from math import ceil
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); K0=3500; KK=[3501,3550,3700,4000,4500,5000,6000,8000,12000,30000,200000,10**6]
def m(k,q):
    o=[4*k/q+1]
    if 3*q*q+19<=k: o+=[(2*k+2)/q+2,k/q+9*q+2-6.5/q if q%2 else k/q+6.5*q+7-14/q]
    return min(o)
def P(k,q,i,N,np,R,F,ok,por=0):
    M=m(k,q)+1.5*np if q>1 else 0; T=k-4.5-1.5*np-ok
    for s in range(q):
        if s*i>N: break
        Ts=T-(s*M+R if s else 0)
        if Ts<=0: return bool(por)
        if F+q>=s+Ts/(i+(min(i-1,N) if q==1 else min(i-1,(M+R)*(N-s*i)/Ts))): return False
    return True
def f4(k,p,d,R,J): # число 4 леммы 2: полный перебор
    al,be=2+2/d,2+4/d
    def f(N,x):
        if not N: return 0
        I=max(1,N-x); return N*(k/d+3.5+1/d)+2.5*(1+(d-N)*be)+1.5*((d-N)*al+p)+N*(d-I)*al/I
    F=[[f(N,x) for x in range(R+1)] for N in range(d+1)]
    for N in range(1,d+1): F[N]=[max(a,b) for a,b in zip(F[N],F[N-1])] # N1 <= a, N2 <= b
    return max(F[a][x]+F[min(d,J-a)][R-x] for a in range(min(d,J)+1) for x in range(R+1))/2
def Z(k,p,q,d,l,sg,y=0): # цена пары: лемма 2, при промежутке лемма 2а
    R=2*p+sg if p else l; o=[Z1(k,p,d,l,sg,R,2*q+sg)]
    if p and y>=d: o.append(Z1(k,p,d,l,sg,R,R+(2*p+sg)//(y//d))+p+sg/2)
    return min(o)
def Z1(k,p,d,l,sg,R,J):
    N=min(J/2,d); al,be=2+2/d,2+4/d; malo=10000*d<=107*(4*k+1); M=m(k,d)
    if malo: M=min(M,2*k/d+2+2/d)
    o=[N*M+l]
    if malo: o+=[N*(k/d+20+47/d)+(2*d+p+2)*max(3,.5+R/4)+l+1,N*(k/d+2+2/d)+3.5*(d*be+1)+3*(d*al+p)+(.5+R/4)*d*al+l+1]
    if malo and d<=12: o.append(f4(k,p,d,R,J))
    return min(o)
st={}; kr=0
def ch(n,b): s=st.setdefault(n,[0,0]); s[0]+=1; s[1]+=b
t0=time.time()
while time.time()-t0<srok:
    q=rn.choice((1,2,3,6,12,rn.randint(1,54),rn.randint(30,54))); i=rn.randint(1,12); np=rn.randint(0,40); N=rn.randint(0,q*i-1); F=int(10**rn.uniform(0,3)); ok=rn.randint(0,700); R=rn.randint(0,90); a=(q,i,N,np,R,F,ok)
    if P(K0,*a):
        kr+=m(K0,q)<(K0/q+(9*q+2-6.5/q if q%2 else 6.5*q+7-14/q))-1e-9
        for k in KK: ch('правило П',not P(k,*a))
    t=sorted(rn.sample(range(0,rn.choice((40,200,800))),3)); n=[0]+sorted(rn.sample(range(1,44),2)) if t[0]==0 or rn.random()<.3 else sorted(rn.sample(range(1,44),3)); l,sg=rn.choice(((2,4),(3,3),(3,8))); f=lambda k:sum(Z(k,n[x],n[y],t[y]-t[x],l,sg,t[x]) for x,y in ((0,1),(0,2),(1,2)))+(2*n[0]+sg if n[0] else l); por=rn.randint(150,400)
    if f(K0)<K0-por:
        for k in KK: ch('правило Т',f(k)>=k-por)
    C=rn.randint(0,3000); W=lambda k:ceil((k-C)/(m(k,q)+1.5*np))
    for k in KK: ch('W не убывает',W(k)<W(K0))
for n,(z,b) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}')
print('закрытий правилом П, где при k0 наименьшее второе число леммы К:',kr)

def KR(k,d,l,sg): # правило КР для строк 0, d, 2d: r = e = 1, L = 4, rho = 3; номер строки d не больше d
    q=2*d; R1=min(2*d+sg,l+2*d); L=l+R1; h=k-4.5-(q-1)*(k/q+6.5*q+7-14/q)-l-3*L-d
    return 4>l and 3*q*q+19<=k and q*h>=21+11*L+q and all(k-52-20*a-2*((1+b)*(18+8*a)+1)-3*a>=160 for a in range(L+1) for b in range(L+1-a))
print('КР для строк 0, d, 2d, d = 1..6, наименьшее k:',{c:[next(k for k in range(587,20000) if KR(k,d,*c)) for d in range(1,7)] for c in ((2,4),(3,3))})

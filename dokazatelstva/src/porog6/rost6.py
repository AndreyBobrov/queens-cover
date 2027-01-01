"""Рост по k (раздел 7 текста porog6.md): закрытое при k0 обязано остаться закрытым при больших k. И с какого k правило КР запрещает свободные вместе строки 0, d, 2d.
python3 rost6.py зерно секунды [k0, по умолчанию 1500]"""
import random,sys,time
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); K0=int(sys.argv[3]) if len(sys.argv)>3 else 1500; KK=[K0+1,K0+30,int(K0*1.1),int(K0*1.3),K0*2,K0*3,K0*6,K0*20,K0*100,10**6]
malo=lambda k,q:1000*q<=39*(4*k+1)
def m(k,q): # лемма К
    o=[4*k/q+1]
    if malo(k,q): o.append((2*k+2)/q+2)
    if q>1 and 3*q*q+19<=k: o.append(k/q+9*q+2-6.5/q if q%2 else k/q+6.5*q+7-14/q)
    return min(o)
def F(k,q,N,i,R): # лемма 13
    o=[N*(m(k,q)+1.5*i)+R]; al,be=2+2/q,2+4/q
    if malo(k,q): ob=2.5*(1+(q-N)*be)+1.5*((q-N)*al+i); o+=[N*(k/q+3.5+1/q)+ob+N*(q-1)*al,N*(k/q+1.5+al+be)+ob+N*(q-1)*al/2]
    return min(o)
W=lambda k,q,P,i,R:next((N for N in range(1,q+1) if F(k,q,N,i,R)>=P),q+1)
def praviloP(k,q,i,N,np,R,Fi,okno):
    M=m(k,q)+1.5*np; T=k-4.5-1.5*np-okno
    for s in range(q):
        if s*i>N or (q==1 and s): break
        Ts=T-(s*M+R if s else 0)
        if Ts<=0: return False
        if Fi+q>=s+Ts/(i+(min(i-1,N) if q==1 else min(i-1,(M+R)*(N-s*i)/Ts))): return False
    return True
def cislo(k,p,d,l,R,J): # Z(J)
    N=min(J/2,d); al,be=2+2/d,2+4/d; M=4*k/d+1; sm=malo(k,d)
    if sm: M=min(M,2*k/d+2+2/d)
    if d>1 and 3*d*d+19<=k: M=min(M,m(k,d))
    o=[N*M+l]
    if sm:
        o+=[N*(k/d+20+47/d)+(2*d+p+2)*max(3,.5+R/4)+l+1,N*(k/d+2+2/d)+3.5*(d*be+1)+3*(d*al+p)+(.5+R/4)*d*al+l+1]
        if d<=12:
            def f(N,x):
                if not N: return 0
                I=max(1,N-x); ob=2.5*(1+(d-N)*be)+1.5*((d-N)*al+p); op=N*(d-I)*al/I; return min(N*(k/d+3.5+1/d)+ob+op,N*(k/d+1.5+al+be)+ob+op/2)
            G=[[f(N,x) for x in range(R+1)] for N in range(d+1)]
            for N in range(1,d+1): G[N]=[max(a,b) for a,b in zip(G[N],G[N-1])]
            o.append(max(G[a][x]+G[min(d,J-a)][R-x] for a in range(min(d,J)+1) for x in range(R+1))/2)
    return min(o)
def cena(k,p,q,d,l,sg,y):
    R=2*p+sg if p else l; z=cislo(k,p,d,l,R,2*q+sg)
    return min(z,cislo(k,p,d,l,R,R+(2*p+sg)//(y//d))+p+sg/2) if p and y>=d else z
st={}
def ch(n,b): s=st.setdefault(n,[0,0]); s[0]+=1; s[1]+=b
t0=time.time()
while time.time()-t0<srok:
    q=rn.choice((1,2,3,6,12,rn.randint(1,60),rn.randint(1,234))); i=rn.randint(1,12); np=rn.randint(0,30); a=(q,i,rn.randint(0,q*i-1),np,rn.randint(0,70),int(10**rn.uniform(0,3)),rn.randint(0,500))
    if praviloP(K0,*a):
        for k in KK: ch('правило П',not praviloP(k,*a))
    t=sorted(rn.sample(range(0,rn.choice((40,200,800))),3)); n=[0]+sorted(rn.sample(range(1,44),2)) if t[0]==0 or rn.random()<.3 else sorted(rn.sample(range(1,44),3)); l,sg=rn.choice(((2,4),(3,3),(3,8)))
    f=lambda k:sum(cena(k,n[x],n[y],t[y]-t[x],l,sg,t[x]) for x,y in ((0,1),(0,2),(1,2)))+(2*n[0]+sg if n[0] else l)+n[1]+n[2]+sg/2
    if f(K0)<K0:
        for k in KK: ch('правило Т',f(k)>=k)
    C=4.5+rn.randint(0,900); q=rn.randint(2,60); w=W(K0,q,K0-C,np,a[4]); h=lambda k:k-C-F(k,q,q-1,np,a[4])
    for k in KK: ch('W не убывает',W(k,q,k-C,np,a[4])<w)
    if h(K0)>0:
        for k in KK: ch('h в правиле КР не убывает',h(k)<h(K0)-1e-6)
for n,(z,b) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}')
kr=lambda k,H:all(k-52-20*a-2*((1+b)*(18+8*a)+1)-3*a>=160 for a in range(H+1) for b in range(H+1-a)) # условие (Кр)
def KR(k,d,l,sg): # строки 0, d, 2d: r = e = 1, rho = 3, номер строки d не больше d
    q=2*d; R1=min(2*d+sg,l+2*d); L=l+R1; H=L+d; h=k-4.5-F(k,q,q-1,0,l)-3*L-d
    return 4>l and ((L<=8 or kr(k,L)) and q*h>=21+11*L+q or (H<=8 or kr(k,H)) and q*h>=21+11*H)
print('КР для строк 0, d, 2d, d = 1..8, наименьшее k >= 587:',{c:[next((k for k in range(587,30000) if KR(k,d,*c) and KR(k+1,d,*c)),None) for d in range(1,9)] for c in ((2,4),(3,3))})

"""Леммы Ц1-Ц3 текста porog80.md на случайных примерах. python3 proverka3.py зерно секунды. Строки с X испорчены нарочно, нарушения обязаны находиться."""
import random,sys,time
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); st={}
def ch(n,l,r): s=st.setdefault(n,[0,0,0]); s[0]+=1; s[1]+=l>r; s[2]+=l==r and l>0
def tsveta():
    L=rn.randint(12,60); O=40; n=rn.randint(2,4); t=[0]+sorted(rn.sample(range(1,9),n-1)); z=t[-1]+rn.randint(0,2)
    m=rn.randint(1,6); v=rn.randrange(4); c1,c2=rn.randrange(m),rn.randrange(m); sh=rn.choice((0,.03,.15))
    def fun(c,j): return [int((rn.random()<.5) if v==0 else (x%m==c) if v<3 else (x<O+L/2)==j)^(rn.random()<sh) for x in range(L+2*O)]
    aa,bb=fun(c1,0),fun(c2,1)
    if rn.random()<.5: # узел двойных мест у левого края: ловит ошибку в запасе
        kr=rn.randint(0,z+8)
        for x in range(kr,kr+rn.randint(2,6)): aa[x+O+rn.choice((0,2*t[-1],t[-1]))]=1; bb[x+O]=1
    a=lambda x:aa[x+O]; b=lambda x:bb[x+O]
    A={X for X in range(L+1) if all(b(X-h) or a(X+h) for h in t) and rn.random()<.97}
    R=[sum(b(X-h)+a(X+h)-(X in A) for X in range(L+1)) for h in t]
    N=lambda s,x1,x2:sum(1 for x in range(x1,x2+1) if b(x) and a(x+s))
    P=lambda s,u:N(s,u+z,L-u-z) # лучшая оценка с запасом u
    for p in range(n): ch('Ц2.1 строка',P(2*t[p],0),R[p])
    for _ in range(3):
        p,q=sorted(rn.sample(range(n),2)); d=t[q]-t[p]; s=rn.randint(-4,16); u,u1=rn.randint(0,6),rn.randint(0,6); e=R[p]+P(t[p]+t[q],u1); w=max(u+d,u1)
        if L-2*(w+z)<0: continue
        ch('Ц2.3 вниз',P(s-d,w),P(s,u)+e); ch('Ц2.3 вверх',P(s+d,w),P(s,u)+d+e)
        ch('X Ц2.3 вниз без R_p',P(s-d,w),P(s,u)+e-R[p]); ch('X Ц2.3 вверх без d',P(s+d,w),P(s,u)+e)
        k=rn.randint(0,L//2); M=range(k+1,L-k); G=sum(a(X+t[q])!=b(X-t[p]) for X in M); mA=sum(X in A for X in M); y=N(t[p]+t[q],k-t[q],L-k)
        ch('Ц1 пара',mA,2*y+G); ch('X Ц1 без двойки',mA,y+G)
def shag():
    T=[0]; pl=rn.choice((.2,.5,.8))
    while len(T)<40: T.append(T[-1]+1+(0 if rn.random()<pl else rn.randint(0,6)))
    j=rn.randint(0,6); t,v=T[j],j+rn.randint(0,3); por={}
    nom={y:i for i,y in enumerate(T)}
    def zakryt(y,k): # не убывающая по номеру цена; верный набор закрыт быть не может
        if y not in por: por[y]=rn.randint(j,j+14) if y not in nom else rn.randint(j-1,nom[y]-1)
        return k<=por[y]
    G=t+rn.randint(1,25); q=rn.randint(2,4); r=rn.randrange(q); kl=rn.random()<.5; U=0; X=0
    for y in range(t+1,T[-1]+1):
        if y>=G or kl and y%q==r:
            if y in nom: ch('Ц3 номер первой строки из Y',nom[y],v+1+U); ch('X Ц3 без счёта',nom[y],v+1); return
        elif not zakryt(y,v+1+U): U+=1
t0=time.time()
while time.time()-t0<srok: tsveta(); shag()
for n,(z,b,r) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}, равенств {r}')

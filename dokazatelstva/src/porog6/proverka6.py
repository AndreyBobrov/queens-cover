"""Новые неравенства текста porog6.md на случайных накрытиях: правила Т и Ц с точными краями, лемма 12 (поля), лемма 11 (второе число, по классам), окно правила П, лемма 14.
python3 proverka6.py зерно секунды. Строки с X испорчены нарочно: у них нарушения обязаны находиться, у остальных их быть не должно."""
import random,sys,time
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,0]); s[0]+=1; s[1]+=l>r+1e-9; s[2]+=abs(l-r)<1e-9
po=lambda t:max(0,t)
class Kraj: # строки T (отступы), a и b заданы всюду, столбцы A в [0,L]: накрытые на всех строках T
    def __init__(s,T=None,L=None):
        dano=T is not None; s.L=L=L or rn.randint(14,90); s.O=O=70
        if T is None:
            T=[0]; h=rn.choice((1,1,2,4))
            while len(T)<rn.randint(3,9) and T[-1]<30: T.append(T[-1]+rn.randint(1,h))
        s.T=T; v=rn.randrange(5); m=rn.randint(1,6); sh=rn.choice((0,.01,.04,.15)); c1=rn.sample(range(m),rn.randint(1,m)); c2=rn.sample(range(m),rn.randint(1,m)); mid=rn.randint(0,L)
        def f(c,j): return [int({0:rn.random()<.5,1:x%m in c,2:(x<O+mid)==j,3:(x<O+mid)==j and x%m in c or x%m==c[0],4:(x//(m+2))%2==j}[v])^(rn.random()<sh) for x in range(L+2*O)]
        s.aa,s.bb=f(c1,0),f(c2,1)
        if not dano and rn.random()<.4: # накрытие почти без потерь: строки через g, разности с периодом 2g, суммы на остальных местах
            g=rn.choice((1,2,3,5,8)); s.T=[0]+sorted(rn.sample([g*i for i in range(1,max(3,40//g))],min(rn.randint(1,5),39//g,2 if g>10 else 5))); w=[rn.random()<rn.choice((.5,.5,1)) for _ in range(2*g)]; sh=rn.choice((0,0,.01,.03)); s.bb=[int(w[x%(2*g)])^(rn.random()<sh) for x in range(L+2*O)]; s.aa=[(1-s.bb[x])^(rn.random()<sh) for x in range(L+2*O)]
        s.obnov(1.0 if rn.random()<.5 else .97)
    def obnov(s,d=1.0): s.A={X for X in range(s.L+1) if all(s.b(X-h) or s.a(X+h) for h in s.T) and rn.random()<d}; s.Ts=set(s.T)
    def a(s,x): return s.aa[x+s.O] if 0<=x+s.O<len(s.aa) else 0
    def b(s,x): return s.bb[x+s.O] if 0<=x+s.O<len(s.bb) else 0
    def r(s,X,y): return s.b(X-y)+s.a(X+y)-(X in s.A and y in s.Ts)
    def R(s,y): return sum(s.r(X,y) for X in range(s.L+1))
def kraj(K):
    L,T=K.L,K.T; n=len(T); R=[K.R(y) for y in T]; M=range(L+1); D0=[x for x in M if K.b(x)]; S0=[x for x in M if K.a(x)]; vs=len(D0)+len(S0)
    la=lambda y1,y2:sum(K.r(X,y) for X in (0,L) for y in range(y1,y2) if y not in K.Ts); pr=lambda X,y1,y2:sum(K.r(X,y) for y in range(y1,y2) if y not in K.Ts)
    Z={}
    for q in range(1,n):
        for p in range(q):
            d=T[q]-T[p]; G=lambda X:K.a(X+T[q])-K.b(X-T[p]); mi=[X for X in M if G(X)==-1]; pl=[X for X in M if G(X-d)==1]; Z[p,q]=(sum(X>=T[p] for X in mi),sum(X+T[p]<=L for X in pl))
            # лемма 11, второе число: любая опора, чей первый столбец левее a1+d; al не меньше y', be не меньше -d_l и -s
            B1=[y for y in T if y>=T[p]]; cn=lambda q_,i:sum((x-i)%d==0 for x in q_); S_=[x for x in range(-K.O,L+K.O) if K.a(x)]; D_=[-x for x in range(-K.O,L+K.O) if K.b(x)]
            for i in {X%d for X in M}:
                o=rn.choice([v for v in range(d) if v in K.A] or [None]); l=(T[p]-i)%d
                if o is None or not cn(B1,o+l): continue
                raz=sum(K.b(X-T[p]) for X in M if X%d==i); Q=rn.choice((cn(K.A,o),cn(B1,o+l),rn.uniform(0,9))); xx,yy,dd,ss=cn(K.A,o)-Q,cn(B1,o+l)-Q,cn(D_,l)-Q,cn(S_,2*o+l)-Q
                al=yy+rn.choice((0,0,1)); be=max(-dd,-ss)+rn.choice((0,0,1)); ab=max(al+be,.5); E2=Q/2+1.5*dd+ss-xx/2-1.5*yy+1; ch("лемма 11, f' по классам",raz,E2+ab+.5); ch("X лемма 11, f' без d",raz,E2+ab+.5-1.5*dd)
            # правило Ц
            t=T[-1]; l,r=rn.randint(0,4),rn.randint(0,t+5); s=T[p]+T[q]; I=range(l,L-max(r,t)+1)
            if len(I):
                ns=sum(K.b(x) and K.a(x+s) for x in I); kr=l+po(r-t)+n-1; ch('правило Ц, D0',len(D0),ns+Z[p,q][0]+kr+pr(L,0,t)); ch('X правило Ц без n_t',len(D0),ns+Z[p,q][0]+kr-(n-1)+pr(L,0,t))
                n2=sum(K.a(x) and K.b(x-s) for x in range(max(r,t),L-l+1)); ch('правило Ц целиком',vs,ns+n2+sum(Z[p,q])+2*kr+la(0,t)); ch('X правило Ц без потерь сторон',vs,ns+n2+sum(Z[p,q])+2*kr)
    for r in range(2,n):
        for q in range(1,r):
            for p in range(q): c=sum(map(sum,(Z[p,q],Z[p,r],Z[q,r])))+2*R[p]+2*(q+r); ch('правило Т целиком',vs,c+la(0,T[r])); ch('X правило Т без потерь сторон и номеров',vs,c-2*(q+r))
    # лемма 12
    t=T[-1]; N=lambda s,i1,i2:sum(K.b(x) and K.a(x+s) for x in range(i1,i2+1)); P=lambda s,l,r:N(s,l,L-r)
    for _ in range(14):
        p,q=sorted(rn.sample(range(n),2)); d=T[q]-T[p]; s=rn.randint(-4,2*t); l,r,l1,r1=(rn.randint(0,9) for _ in range(4)); e=R[p]+P(T[p]+T[q],l1,max(r1,T[p]))
        ch('лемма 12.2',P(2*T[p],0,T[p]),R[p])
        a,b=max(l1,l+d),max(r1,T[p],r-d)
        if a+b<=L: ch('лемма 12.3 вниз',P(s-d,a,b),P(s,l,r)+e); ch('X лемма 12.3 вниз, поле слева не растёт',P(s-d,max(l1,l),b),P(s,l,r)+e)
        a,b=max(l1,l-d),max(r1,T[p],r+d)
        if a+b<=L: ch('лемма 12.3 вверх',P(s+d,a,b),P(s,l,r)+d+e)
        q0=rn.choice((1,-1))*rn.randint(1,6); a,b=max(l1,l-q0),max(r1,r+q0) # сдвиг на период: P' настоящее число мест с b(x)=1, b(x+q0)=0
        if a+b<=L: pe=sum(K.b(x) and not K.b(x+q0) for x in range(a,L-b+1)); ch('лемма 12.4',P(s+q0,a,b),P(s,l,r)+pe); ch('X лемма 12.4 без цены',P(s+q0,a,b),P(s,l,r))
        b2=max(r1,r); pe2=sum(K.b(x) and not K.b(x+q0) for x in range(a,L-b2+1)) if a+b2<=L else 0
        if a+b2<=L: ch('X лемма 12.4, поле справа не растёт',P(s+q0,a,b2),P(s,l,r)+pe2)
    # окно правила П
    for _ in range(4):
        z0,p=sorted(rn.choices(range(n),k=2)); tau=T[p]-T[z0]; l,r=rn.randint(0,L//4),rn.randint(0,L//4); ok=sum(K.b(X-T[p]) for X in range(l+tau,min(L,L-r+tau)+1)); v=sum(K.b(X-T[p]) for X in M); ch('правило П: окно',v-l-max(r,tau),ok); ch('X правило П: окно L+R',v-l-r,ok)
def lemma14(): # хорошие классы: разности строки f на первых h местах; плохие классы какие угодно, но никакие два не отличаются на g2-g1
    q=rn.randint(2,7); f=rn.randint(0,12); g1,g2=sorted(rn.sample(range(0,16),2))
    if (g2-g1)%q==0: return
    De=(g2-g1)%q; pl=set()
    for c in rn.sample(range(q),q):
        if rn.random()<.6 and (c+De)%q not in pl and (c-De)%q not in pl: pl.add(c)
    N0=rn.randint(3,45); qh=N0+po(f-g1); W=N0+20; sh=rn.choice((0,.1,.5)); D={} # D[X]: разность строки f в месте X
    for X in range(-40,W+60): D[X]=X>=0 and X%q not in pl and X//q*q<qh or rn.random()<sh
    # на строке g разность в столбце X стоит на f в месте X+f-g; суммы случайны, столбец свободен, если накрыт на обеих строках
    S={v:rn.random()<sh for v in range(-60,W+120)}; A={X for X in range(W) if all(D[X+f-g] or S[X+g] for g in (g1,g2)) and rn.random()<rn.choice((1,.7))}
    R=sum(D[X+f-g]+S[X+g]-(X in A) for g in (g1,g2) for X in range(N0)); zan=sum(X not in A for X in range(N0)); ch('лемма 14',zan,R+po(g2-f)); ch('X лемма 14 без непокрытых столбцов',zan,R)
    R1=sum(D[X+f-g1]+S[X+g1]-(X in A) for X in range(N0)); ch('X лемма 14, платит одна строка',zan,R1+po(g2-f))
t0=time.time()
while time.time()-t0<srok: kraj(Kraj()); [lemma14() for _ in range(25)]
plokho=0
for n,(z,b,r) in sorted(st.items()): ok=(b>0)==(n[0]=='X'); plokho+=not ok; print(f'{n}: случаев {z}, нарушений {b}, равенств {r}'+('' if ok else '   <-- НЕ ТАК'))
print('ВСЁ КАК ДОЛЖНО' if not plokho else f'НЕ ТАК: {plokho}')

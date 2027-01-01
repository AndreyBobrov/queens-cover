"""Неравенства текста porog14.md на случайных накрытиях: (1), леммы 1, 2, 2а, 4, правила Т, Ц, П с краями, леммы Ц, Ш, С(б). Леммы о кусках и С(а) проверяет kuski_kraj.cpp.
python3 proverka14.py зерно секунды. Строки с X испорчены нарочно: у них нарушения обязаны находиться, у остальных их быть не должно."""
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
def polov(E,F,U,V):
    a,b,c,t=min(E),max(E),min(F),max(F); g=len(U)+len(V)+2-len(E)-len(F); v=sum(d<c-a for d in V)
    if b-a<=t-c: ch('лемма 4, не шире',2*v,len(V)+g-1); ch('X лемма 4, не шире, -1',2*v,len(V)+g-2)
    else: ch('лемма 4, шире',2*v,len(V)+len(E)-len(F)+2*g-2); ch('X лемма 4, шире, -1',2*v,len(V)+len(E)-len(F)+2*g-3)
def kraj(K):
    L,T=K.L,K.T; n=len(T); R=[K.R(y) for y in T]; M=range(L+1); D0=[x for x in M if K.b(x)]; S0=[x for x in M if K.a(x)]
    ch('(1)',abs(len(D0)+len(S0)-len(K.A)-R[0]),0)
    la=lambda X,y1,y2:sum(K.r(X,y) for y in range(y1,y2) if y not in K.Ts) # потери бокового столбца X на занятых строках [y1,y2)
    Z={}
    for q in range(1,n):
        for p in range(q):
            d=T[q]-T[p]; G=lambda X:K.a(X+T[q])-K.b(X-T[p]); mi=[X for X in M if G(X)==-1]; pl=[X for X in M if G(X-d)==1]
            Nm,Np=len({X%d for X in mi}),len({X%d for X in pl}); J=2*(q-p)+la(0,T[p]+1,T[q])+la(L,T[p]+1,T[q])+R[p]
            ch('лемма 1',Nm+Np,J); ch('X лемма 1, -1',Nm+Np,J-1)
            zm=sum(X>=T[p] for X in mi); zp=sum(X+T[p]<=L for X in pl); Z[p,q]=(zm,zp); kl=max(sum(X%d==i for X in K.A) for i in range(d)); ch('лемма 2, число 1',zm+zp,(Nm+Np)*kl+2*R[0]); ch('X лемма 2, число 1 без потерь',zm+zp,(Nm+Np)*kl)
            # лемма 2: чистые и грязные классы, неравенство (3) при любом числе вместо Q0
            B1=[y for y in T if y>=T[p]]; cn=lambda q_,i:sum((x-i)%d==0 for x in q_); S_=[x for x in range(-K.O,L+K.O) if K.a(x)]; D_=[-x for x in range(-K.O,L+K.O) if K.b(x)]
            kls={i:[X for X in mi if X%d==i] for i in {X%d for X in mi}}; ch_=[i for i in kls if all(K.r(X,T[p])==0 for X in kls[i])]
            for i in kls:
                if i in ch_: ch('чистый класс: минусы подряд от начала и в A',sum(X!=i+d*j or X not in K.A for j,X in enumerate(kls[i])),0); o=rn.choice(ch_)
                elif K.A and min(K.A)==0: o=0
                else: continue
                l=(T[p]-i)%d; Q=rn.choice((cn(K.A,o),cn(B1,o+l),cn(D_,l),cn(S_,2*o+l),rn.uniform(0,9))); pr=Q/2+2+1.5*po(cn(D_,l)-Q)+po(cn(S_,2*o+l)-Q)+po(Q-cn(K.A,o))/2+1.5*po(Q-cn(B1,o+l))
                gr=i not in ch_; ch('лемма 2, (3): '+('грязный' if gr else 'чистый')+' класс',len(kls[i]),pr-gr+(gr and i==0)); ch('X лемма 2, (3) без d',len(kls[i]),pr-gr+(gr and i==0)-1.5*po(cn(D_,l)-Q))
            # лемма 2, (3'): любая опора, чей первый столбец левее a1+d; alz любое число не меньше обоих отклонений
            for i in kls:
                o=rn.choice([v for v in range(d) if v in K.A] or [None]); l=(T[p]-i)%d
                if o is None or not cn(B1,o+l): continue
                Q=rn.choice((cn(K.A,o),cn(B1,o+l),rn.uniform(0,9))); xx,yy=cn(K.A,o)-Q,cn(B1,o+l)-Q; alz=max(xx,yy)+rn.choice((0,0,1)); pr=Q/2+1.5*(cn(D_,l)-Q)+cn(S_,2*o+l)-Q-xx-1.5*yy+2+alz/2+.5; ch("лемма 2, (3')",len(kls[i]),pr); ch("X лемма 2, (3') без d",len(kls[i]),pr-1.5*(cn(D_,l)-Q))
            # лемма 2а: близкие места и классы с далёкими
            if p and T[p]>=d:
                la0=la(0,1,T[p])+la(L,1,T[p]); e=T[p]//d; bl=sum(X<T[p] for X in mi)+sum(L-X<T[p] for X in pl); ch('лемма 2а: близких',bl,2*p+la0); ch('X лемма 2а: близких, -1',bl,2*p+la0-1)
                kp={i:[X for X in pl if X%d==i] for i in {X%d for X in pl}}; kn=0
                for G_,dal in ((kls,lambda X:X>=T[p]),(kp,lambda X:L-X>=T[p])):
                    for v in G_.values(): kn+=any(K.r(X,T[p])>0 for X in v) or any(dal(X) for X in v)
                ch('лемма 2а: классов',kn,R[p]+(2*p+la0)//e); ch('X лемма 2а: классов без промежутка',kn,R[p])
            # плохие классы правила П
            pa={X%d for X in range(L-d+1) if K.b(X-T[p]) and K.b(X+d-T[p])}; ch('правило П: плохих классов',len(pa),q-p+R[p]+la(0,T[p]+1,T[q])); ch('X правило П: плохих классов, -1',len(pa),q-p+R[p]+la(0,T[p]+1,T[q])-1)
            # правило Ц
            z=rn.randint(0,3); t=T[-1]; s=T[p]+T[q]; I=range(z,L-t-z+1); Ns=sum(K.b(x) and K.a(x+s) for x in I); kr=2*z+n-1+la(L,0,t)
            if len(I): ch('правило Ц с краями',len(D0),Ns+zm+kr); ch('X правило Ц без полосы справа',len(D0),Ns+zm+2*z)
    for r in range(2,n):
        for q in range(1,r):
            for p in range(q):
                ce=Z[q,r][0]+Z[p,r][1]+Z[p,q][0]+R[p]; ch('правило Т с краями',len(D0),ce+q+r+la(L,0,T[r])); ch('X правило Т без краёв',len(D0),ce); ch('X правило Т без R_p',len(D0),ce-R[p]+q+r+la(L,0,T[r]))
                c2=Z[q,r][1]+Z[p,r][0]+Z[p,q][1]+R[p]; ch('правило Т, отражение',len(S0),c2+q+r+la(0,0,T[r]))
    # лемма Ц, пункты 2 и 4, с припуском из раздела 5
    z,t=rn.randint(0,2),T[-1]; N=lambda s,i1,i2:sum(K.b(x) and K.a(x+s) for x in range(i1,i2+1)); P=lambda s,u:N(s,u+z,L-t-u-z)
    for _ in range(16):
        p,q=sorted(rn.sample(range(n),2)); d=T[q]-T[p]; s=rn.randint(-4,2*t); u,u1=rn.randint(0,5),rn.randint(0,5); w=max(u+d,u1); e=R[p]+P(T[p]+T[q],u1); ch('лемма Ц.2',P(2*T[p],0),R[p])
        if L-t-2*w-2*z<0: continue
        ch('лемма Ц.4 вниз',P(s-d,w),P(s,u)+e); ch('лемма Ц.4 вверх',P(s+d,w),P(s,u)+d+e); ch('X лемма Ц.4 вниз без R_p',P(s-d,w),P(s,u)+e-R[p])
    # правило П целиком: настоящие Ф, число разностей и размеры классов; места от строки f_*
    for _ in range(4):
        p,j=sorted(rn.sample(range(n),2)); z0=rn.randint(0,p); h=T[j]-T[p]; q=rn.choice([x for x in range(1,h+1) if h%x==0]); i=h//q; mu=rn.randint(0,L//4); tau=T[p]-T[z0]; bz=lambda y:K.b(y-T[z0]); F=sum(bz(y) and not bz(y+q) for y in range(mu,L-mu+1))
        okno=[X for X in range(mu+tau,min(L,L-mu+tau)+1) if K.b(X-T[p])]; vs=sum(K.b(X-T[p]) for X in M); T0=vs-max(2*mu,mu+tau); ch('правило П: в окне не меньше',T0,len(okno)); ch('X правило П: окно 2 mu',vs-2*mu,len(okno))
        W=set(okno); ku=sum(X+q not in W for X in okno); ch('правило П: кусков не больше',ku,F+q); ch('X правило П: кусков без q',ku,F)
        NN=j-p+R[p]+la(0,T[p]+1,T[j]); m1=max([sum(X%q==c and K.b(X-T[p]) for X in M) for c in range(q)])
        if h>NN and T0>0 and m1:
            g=1e9
            for s in range(q):
                if s*i>NN: break
                Ts=T0-s*m1
                if Ts<=0: g=min(g,s); break
                g=min(g,s+Ts/(i+(min(i-1,NN) if q==1 else min(i-1,m1*(NN-s*i)/Ts))))
            ch('правило П целиком',g,F+q); ch('X правило П целиком, без q справа',g,F)
def lemmaSb():
    q=rn.randint(1,3); i=rn.randint(1,3); y0=rn.randint(0,4); K=Kraj([y0,y0+q*i],rn.randint(8*i*q,16*i*q)); c=rn.randrange(q); M=(K.L-c)//q
    for vid in (0,1):
        if rn.random()<.85:
            n=rn.randint(4*i-1,4*i+2); z=rn.randint(i,i+4)+(rn.randint(-3,6) if vid else 0); f=K.bb if vid==0 else K.aa; s=(-y0 if vid==0 else y0)+K.O
            for j in range(z-i,z+n+(1 if vid==0 else 0)):
                X=c+q*j if vid==0 else K.L-(K.L-c)%q-q*j
                if 0<=X+s<len(f): f[X+s]=int(z<=j<z+n)
    K.obnov(); R=K.R(y0); w=0
    for vid in (0,1):
        f=(lambda X:K.b(X-y0)) if vid==0 else (lambda X:K.a(X+y0))
        for c1 in range(q):
            k=list(range(c1,K.L+1,q)); g=[f(X) for X in k]; g=g if vid==0 else g[::-1]; ok=False; pu=dl=0; okno=False
            for v in g:
                if v: dl+=1; pu=0; ok|=okno and dl>=4*i
                else: pu+=1; dl=0; okno|=pu>=i
            w+=ok
    if w: ch('лемма С(б)',w*i,R); ch('X лемма С(б), +1',w*i+1,R)
def shag():
    T=[0]; pl=rn.choice((.2,.5,.8))
    while len(T)<40: T.append(T[-1]+1+(0 if rn.random()<pl else rn.randint(0,6)))
    j=rn.randint(0,6); t,v=T[j],j+rn.randint(0,3); nom={y:i for i,y in enumerate(T)}; por={}
    def zakryt(y,k): # верный набор закрыт быть не может
        if y not in por: por[y]=rn.randint(j,j+14) if y not in nom else rn.randint(j-1,nom[y]-1)
        return k<=por[y]
    G=t+rn.randint(1,25); q=rn.randint(2,4); r=rn.randrange(q); kl=rn.random()<.5; U=0
    for y in range(t+1,T[-1]+1):
        if y>=G or kl and y%q==r:
            if y in nom: ch('лемма Ш',nom[y],v+1+U); ch('X лемма Ш без счёта',nom[y],v+1); return
        elif not zakryt(y,v+1+U): U+=1
def sluch():
    E=sorted(rn.sample(range(rn.randint(6,14)),rn.randint(1,6))); F=sorted(rn.sample(range(rn.randint(6,14)),rn.randint(1,6))); U,V=set(),set()
    for x in E:
        for y in F:
            if x+y not in U and y-x not in V: (U.add(x+y) if rn.random()<.5 else V.add(y-x))
    if U and V: polov(E,F,U,V)
if __name__=='__main__':
    t0=time.time()
    while time.time()-t0<srok: kraj(Kraj()); [lemmaSb() for _ in range(4)]; [sluch() for _ in range(10)]; shag()
    plokho=0
    for n,(z,b,r) in sorted(st.items()): ok=(b>0)==(n[0]=='X'); plokho+=not ok; print(f'{n}: случаев {z}, нарушений {b}, равенств {r}'+('' if ok else '   <-- НЕ ТАК'))
    print('ВСЁ КАК ДОЛЖНО' if not plokho else f'НЕ ТАК: {plokho}')

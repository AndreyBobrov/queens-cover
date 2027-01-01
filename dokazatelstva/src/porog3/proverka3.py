"""Леммы 18-21, источник (б) для Sh и правила Р, Р+ текста porog3.md прямым подсчётом на случайных строках. Вместо оценок из других лемм (потери, ёмкости классов, число внутренних рядов) берём настоящие числа.
Лемму 16 проверяет test_h6.cpp, лемму 17 ryady_kuski.cpp.
python3 proverka3.py зерно секунды. Строки с X испорчены нарочно: у них нарушения обязаны находиться, у остальных их быть не должно."""
import random,sys,time
from math import gcd
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,0]); s[0]+=1; s[1]+=l>r+1e-9; s[2]+=abs(l-r)<1e-9
po=lambda t:max(0,t); O=80
class Doska: # a1 = 0, a2 = W; b[x] разность и a[x] сумма в месте x самой нижней строки; строки T (отступы) свободны, строка y занята, если её нет в T
    def __init__(s,W,T,b,a): s.W,s.T,s.bb,s.aa=W,T,b,a; s.obn()
    def obn(s): s.A={X for X in range(s.W+1) if all(s.b(X-t) or s.a(X+t) for t in s.T)}
    def b(s,x): return s.bb[x+O]
    def a(s,x): return s.aa[x+O]
    def r(s,X,y): return s.b(X-y)+s.a(X+y)-(X in s.A and y in s.T)
    def R(s,y): return sum(s.r(X,y) for X in range(s.W+1))
def doska():
    W=rn.randint(18,70); q=rn.randint(1,6); T=sorted({0}|{rn.randint(1,rn.choice((6,16,30))) for _ in range(rn.randint(1,6))}); v=rn.randrange(4); mid=rn.randint(W//4,W); sh=rn.choice((0,.02,.08,.3)); gr=[rn.randint(0,W) for _ in range(q)]; g2=[rn.randint(0,W) for _ in range(q)]
    def f(j): # ряды от своего края до границы своего класса, иногда внутренние
        def z(x):
            if v==0: return (x<mid)^j
            if v==1: return (x<gr[x%q])if not j else (x>gr[x%q])
            if v==2: return (x<gr[x%q] or g2[x%q]<x<g2[x%q]+9) if not j else (x>gr[x%q])
            return rn.random()<.5
        return [int(bool(z(x))^(rn.random()<sh)) for x in range(-O,W+O+1)]
    D=Doska(W,T,f(0),f(1))
    if v<3 and rn.random()<.6: # спуск: потери меньше
        R=sum(D.R(t) for t in T)
        for _ in range(40):
            m=[(rn.randrange(2),rn.randint(O-10,O+W+10)) for _ in range(rn.randint(1,3))]
            for k,x in m: (D.aa if k else D.bb)[x]^=1
            D.obn(); R1=sum(D.R(t) for t in T)
            if R1<=R: R=R1
            else:
                for k,x in m: (D.aa if k else D.bb)[x]^=1
                D.obn()
    return D
def ryady(D,y,q,zn): # ряды строки y: (класс, номер первого места, длина) ; номера считаем от своего края: у разностей слева, у сумм справа
    f=(lambda X:D.b(X-y)) if zn==0 else (lambda X:D.a(D.W-X+y)); o=[]
    for c in range(q):
        k=[f(X) for X in range(c,D.W+1,q)]; j=0
        while j<len(k):
            e=j
            while e<len(k) and k[e]: e+=1
            if e>j: o.append((c,j,e-j))
            j=e+1
    return o
def istochnik(D): # источник (б): мест в коротких внутренних рядах не больше (T-1)(F+q)+L+max(tau,R); при T = 1 рядов вне полос не больше F+q
    for _ in range(5):
        q=rn.randint(1,6); w0,B=sorted(rn.choices(D.T,k=2)); tau=B-w0; L=rn.randint(0,12); R=rn.randint(0,14); T=rn.randint(2,9); zn=rn.choice((1,-1)); W=D.W
        I=range(L,W-R+1); F=sum(D.b(y-w0) and not D.b(y-w0+zn*q) for y in I); ry=[(c+q*j,l) for c,j,l in ryady(D,B,q,0) if j>0]; kor=sum(l for X,l in ry if l<T); po_=L+max(tau,R)
        ch('источник (б), места',kor,(T-1)*(F+q)+po_); ch('X источник (б) без полос',kor,(T-1)*(F+q))
        vne=[l for X,l in ry if any(L+tau<=Y<=min(W,W-R+tau) for Y in range(X,X+q*l,q))]; ch('источник (б), T = 1: рядов',len(vne),F+q); ch('источник (б), T = 1: остальные места',sum(l for X,l in ry)-sum(vne),po_)
def lemma18(D):
    for _ in range(4):
        q=rn.randint(1,4); B,b=sorted(rn.choices(D.T,k=2)); I=[(t-b)//q for t in D.T if t>b and (t-b)%q==0]
        if not I: continue
        T=rn.randint(2,12); y0=2*min(I)-1; c=lambda N:sum(2*i<=N for i in I); y=max([(N-y0)/c(N) for N in range(2*min(I),T)] or [0]); Rb=D.R(b)
        for zn in (0,1): r=[l for _,j,l in ryady(D,B,q,zn) if j>0 and l<T]; ch('лемма 18',sum(r),min(y0,T-1)*len(r)+y*Rb+b-B); ch('X лемма 18 без потерь',sum(r),min(y0,T-1)*len(r)+b-B)
def pravilo(D):
    for _ in range(6):
        q=rn.randint(1,5); T=D.T
        if len(T)<2: return
        ib,ig=sorted(rn.sample(range(len(T)),2)); B,g=T[ib],T[ig]; h=g-B; i0=h//q
        if i0<1: continue
        por=rn.randint(1,8); rya=[ryady(D,B,q,z) for z in (0,1)]; kl=[[0]*q,[0]*q]
        for z in (0,1):
            for c,j,l in rya[z]: kl[z][c]+=l
        J=sum(j>0 and l>=por for z in (0,1) for c,j,l in rya[z]); Sh2=sum(l for z in (0,1) for c,j,l in rya[z] if j>0 and l<por) # сразу 2Sh
        RB,Rg=D.R(B),D.R(g); bok=sum(D.r(X,y) for X in (0,D.W) for y in range(B+1,g) if y not in D.T); f=(lambda X:D.b(X-B),lambda X:D.a(D.W-X+B))
        plh=[{X%h for X in range(D.W-h+1) if f[z](X) and f[z](X+h)} for z in (0,1)]; Nn=len(plh[0])+len(plh[1]); ch('лемма 19',Nn,2*(ig-ib)+bok+2*RB); ch('X лемма 19 без R_B',Nn,2*(ig-ib)+bok)
        e=[[0]*q,[0]*q]
        for z in (0,1):
            for c,j,l in rya[z]:
                if j==0: e[z][c]=l
        s20=0
        for z in (0,1):
            for c in range(q):
                c1=(c+h)%q; u={X%h for X in range(c,min(h,D.W-h+1),q) if f[z](X) and f[z](X+h)}; v=min(e[z][c],i0,e[z][c1]-i0-(h%q>0)); ch('лемма 20',v,len(u)); ch('X лемма 20 на 1 больше',v+1,len(u))
        vse=sum(map(sum,kl)); mest=sorted(kl[0]+kl[1],reverse=True); C2=lambda m:sum(mest[:max(0,m)]) # настоящая наибольшая ёмкость m классов
        om=q//gcd(h,q); F0=2*(q//om)*(om//2) if om>1 else 0; y=B; KB=sum(f[z](X) for z in (0,1) for X in range(min(y,D.W+1))); v=KB//(y//q) if y>=q else None
        V=Vs=Vbez=-1
        for x in range(min(2*q,Nn//i0)+1):
            Rest=Nn-x*i0
            if om>1:
                m=min(2*q,F0+x+J); a=C2(m)+(2*q-m)*(i0+1)+Rest+Sh2; b=C2(min(2*q,min(F0+x,v)+J))+v*(i0+1)+Rest+KB+Sh2 if v is not None else 1e9; bs=b; a0=C2(min(2*q,F0+J))+(2*q-min(2*q,F0+J))*(i0+1)+Rest+Sh2
            else:
                m=min(2*q,x); ob=J*i0+(1+J)*Rest+Sh2; a=C2(m)+(2*q-m)*i0+ob; b=C2(min(2*q,x,v+J))+v*i0+ob+KB if v is not None else 1e9; bs=C2(min(2*q,x,v))+v*i0+ob+KB if v is not None else 1e9; a0=C2(0)+2*q*i0+ob
            V=max(V,min(a,b)); Vs=max(Vs,min(a,bs)); Vbez=max(Vbez,min(a0,b))
        ch('правило Р, круг '+('из одного класса' if om==1 else 'длиннее'),vse,V); ch('X правило Р без полных классов',vse,Vbez)
        if om==1 and v is not None: ch('X правило Р, прежняя ошибка',vse,Vs)
        # лемма 21 и правило Р+: настоящее s0 это наименьшее расстояние ряда от края одного знака до другого края
        s0=min([D.W+1]+[D.W-(c+q*(l-1)) for z in (0,1) for c,j,l in rya[z] if j==0])
        if h<s0:
            u=min(i0,(s0-h)//q)
            if u>=1:
                iskl=[set(),set()]
                for z in (0,1):
                    for c,j,l in rya[1-z]: # длинный внутренний ряд другого знака; его место X от своего края стоит в месте W-X от чужого
                        if j>0 and l>=por: iskl[z].add((D.W-c-h)%q)
                su=sum(min(e[z][c],u) for z in (0,1) for c in range(q) if c not in iskl[z]); Bu=Rg+Nn+Sh2; ch('лемма 21',su,Bu); ch('X лемма 21 без R_g и N_h',su,Bu-Rg-Nn)
                ch('правило Р+',vse,max(C2(min(2*q,2*J+x))+Bu-x*u+Sh2 for x in range(Bu//u+1)))
t0=time.time()
while time.time()-t0<srok: D=doska(); istochnik(D); lemma18(D); pravilo(D)
plokho=0
for n,(z,b,r) in sorted(st.items()): ok=(b>0)==(n[0]=='X'); plokho+=not ok; print(f'{n}: случаев {z}, нарушений {b}, равенств {r}'+('' if ok else '   <-- НЕ ТАК'))
print('ВСЁ КАК ДОЛЖНО' if not plokho else f'НЕ ТАК: {plokho}')

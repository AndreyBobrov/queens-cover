"""Свои случайные испытания лемм отчёта: (4.2), (4.3), лемма 2.4 (2.14), сдвиги диагоналей, лемма 3.2. Запуск: porog_lemmy.py зерно [секунд]"""
import random,time,sys
from math import sqrt
random.seed(int(sys.argv[1])); T0=time.time(); N=dict(kraj=0,l24=0,sdvig=0,l24_uzko=0); bad=[]; tes={'kraj':0,'l24':0}
dl=lambda W,r:2*len(W-{w+r for w in W})
def sets():
    t=random.random(); L=random.randint(6,45)
    if t<.35: E={x for x in range(L) if random.random()<.6}; F={x for x in range(random.randint(6,45)) if random.random()<.6}
    else:
        w=random.randint(3,14); a=random.randint(0,12); st=random.choice([1,1,1,2,3]); E={s*(a+i)*st for i in range(w) for s in (1,-1)}; F=set(E) if random.random()<.6 else {s*(a+i)*st+random.randint(0,3)*0 for i in range(max(3,w-1)) for s in (1,-1)}
        for S in (E,F):
            for x in list(S):
                if random.random()<.04: S.discard(x)
            if random.random()<.3: S.add(random.randint(-30,30))
    return E,F
def cover(E,F):
    P=[(x,y) for x in E for y in F]; random.shuffle(P); U,V=set(),set(); m=random.random(); c=random.uniform(3,30)
    if m<.6: U={s for s in range(-90,91) if abs(s)<=c}; V={d for d in range(-90,91) if abs(d)<=c}
    for x,y in P:
        if x+y not in U and y-x not in V:
            if (abs(x+y)<=abs(y-x)) ^ (random.random()<.1): U.add(x+y)
            else: V.add(y-x)
    for S,f in ((U,0),(V,1)):          # выбросить лишние диагонали
        for q in random.sample(sorted(S),len(S)):
            S.discard(q)
            if any((x+y not in U and y-x not in V) for x,y in P if (x+y==q if f==0 else y-x==q)): S.add(q)
    return U,V
while time.time()-T0<(float(sys.argv[2]) if len(sys.argv)>2 else 50):
    E,F=sets()
    if len(E)<3 or len(F)<3: continue
    U,V=cover(E,F)
    if not U or not V: continue
    a,b,c=min(E),max(E),min(F); f={x:int(x+c in U) for x in range(a-60,b+61)}; g={x:int(c-x in V) for x in range(a-60,b+61)}; De=[f[x]+g[x]-(x in E) for x in range(a,b+1)]; assert min(De)>=0; L=sum(De); W=b-a+1
    gz=len(U)+len(V)+2-len(E)-len(F)
    if not(gz>=0 and L<=2*gz): bad.append(('баланс',E,F))
    for h in [y-c for y in F if 0<y-c<=min(W,30)]:
        ph=lambda u:sum(f[u+i] for i in range(h))/h-sum(g[u-h+i] for i in range(h))/h
        P=[ph(u) for u in range(a,b+2)]; ps=P[:]
        for i in range(len(ps)-2,-1,-1): ps[i]=min(ps[i],ps[i+1])
        pm=P[:]
        for i in range(1,len(pm)): pm[i]=max(pm[i],pm[i-1])
        lU=sum(abs(f[a+i]-(0 if i<h else max(0,ps[i]))) for i in range(W)); lV=sum(abs(g[a+i]-(0 if i>W-1-h else max(0,-pm[i]))) for i in range(W))
        dU=[dl(U,r) for r in range(1,h+1)]; dV=[dl(V,r) for r in range(1,h+1)]; A=lambda d:sum(d[:-1])/h; Ap=lambda d:sum(d)/h
        r1=A(dU)+Ap(dU)/2+L+W*L/h+h; r2=Ap(dV)+A(dV)/2+L+W*L/h+h; N['kraj']+=1; tes['kraj']=max(tes['kraj'],lU/r1,lV/r2)
        if lU>r1+1e-9 or lV>r2+1e-9: bad.append(('край',h,E,F,U,V))
    # лемма 2.4: отрезки той же длины, лучшие по совпадению, и немного сдвинутые
    def seg(S):
        k=len(S); return max(((sum(x in S for x in range(t,t+k)),-abs(t)),t) for t in range(min(S)-1,max(S)+2-k+1))[1]+random.choice([0,0,0,1,-1]),k
    (tu,ku),(tv,kv)=seg(U),seg(V); mU=len(U-set(range(tu,tu+ku))); mV=len(V-set(range(tv,tv+kv))); s0=tu+(ku-1)/2; d0=tv+(kv-1)/2; R=(max(ku,kv)-1)/2+1; A_,B_=len(E),len(F); Bb=(mU+mV)*min(A_,B_); z=sqrt(2*Bb); gm=max(0,2*R-(A_+B_)/2); D=max(max(E)-min(E),max(F)-min(F))+1
    if 4*z+2*gm<min(A_,B_):
        x0=(s0-d0)/2;y0=(s0+d0)/2; l=abs(sum(x-x0 for x in E))+abs(sum(y-y0 for y in F)); r=z*(2*D-(A_+B_)/2+6*z+4*gm)+(D+4*(z+gm))*(z+gm); N['l24']+=1; N['l24_uzko']+=Bb>0
        if r: tes['l24']=max(tes['l24'],l/r)
        if l>r+1e-9: bad.append(('2.4',E,F,U,V))
    for h in range(1,6):
        E2={x for x in E if x+h in E}; F2={y for y in F if y+h in F}
        if len(E2)>0 and len(F2)>0:
            N['sdvig']+=1; q=dl(E,h)+dl(F,h)+2*gz
            if dl(U,2*h)>q or dl(V,2*h)>q: bad.append(('сдвиг',h,E,F,U,V))
print('испытаний',N,'нарушений',len(bad),'наибольшая доля левой части от правой',{k:round(v,3) for k,v in tes.items()}); [print(x) for x in bad[:3]]

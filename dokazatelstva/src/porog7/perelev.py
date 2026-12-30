"""Проверка лемм 17 и 18 из porog7.md на списках наборов линий (stroenie.md). запуск: python3 src/porog7/perelev.py n33.txt 0.03
Общая оценка 23d+3p+30 на таких досках больше самой доски и проверить ничего не может. Поэтому лемма 17 проверяется до подстановки чисел:
  пары:   длина участка l_i <= (|D_l|+(|A_i'|-|B'_j'|)+)/2 + g' + 2 для каждой пары хороших классов i, i' с участками;
  сумма:  Sum l_i <= сумме по i средних этих оценок по i' (усреднение);
  лемма 18, оценка I: ненулевых в середине <= R(2k/d+1) + настоящие переливы слева и справа + d."""
import sys,random
def chit(f,mode):
    for l in open(f):
        if l[0]!='L': continue
        x,y,d,s=l.split()[1:5]; h=(len(x)-1)//2; fr='.' if mode==0 else '.?'
        yield h//2,{i-h for i,c in enumerate(x) if c in fr},{i-h for i,c in enumerate(y) if c in fr},{i-2*h for i,c in enumerate(s) if c=='#'},{2*h-i for i,c in enumerate(d) if c=='#'}
rn=random.Random(9); f,dol=sys.argv[1],float(sys.argv[2]); N=M1=I=par=0; o1=o2=o3=o4=0.0
def stor(A,B,S,D):
    yield A,B,S,D
    yield {-x for x in A},{-y for y in B},{-s for s in S},{-d for d in D}
    yield B,A,S,{-d for d in D}
    yield {-y for y in B},{-x for x in A},{-s for s in S},D
for mode in (0,1):
    for k,A0,B0,S0,D0 in chit(f,mode):
        if rn.random()>dol or len(A0)<2*k or len(B0)<2*k or max(sum(z%2==r for z in Z) for Z in (S0,D0) for r in (0,1))>k+2: continue
        g=len(S0)+len(D0)+2-len(A0)-len(B0)
        for A,B,S,D in stor(A0,B0,S0,D0):
            F=sorted(B); a1,a2=min(A),max(A)
            for p in range(7):
                for q in range(p+1,min(p+7,len(F)-1)):
                    de=F[q]-F[p]; fp=F[p]
                    if de>12: continue
                    G={x:(x+fp+de in S)-(fp-x in D) for x in range(a1-de,a2+1)}
                    sp=[x for x in range(a1+k+1,a2-k) if G[x]!=0]; sp2=[x for x in range(a1+k+1,a2-k) if G[x-de]!=0]
                    gr2=2*(g+q)*(2*k/de+1); M1+=1; assert max(len(sp),len(sp2))<=gr2; o2=max(o2,max(len(sp),len(sp2))/gr2)
                    pl={x%de for x in range(a1,a2+1) if (x+fp in S)+(fp-x in D)-(x in A)}
                    x1=lambda z: z%de not in pl
                    pm=sum(G[x]==-1 for x in range(a1+k+1,a2+1) if x1(x)); pp=sum(G[x-de]==1 for x in range(a1,a2-k) if x1(x))
                    gr=len(pl)*(2*k/de+1)+pm+pp+de; I+=1; assert max(len(sp),len(sp2))<=gr; o3=max(o3,max(len(sp),len(sp2))/gr)
                    kl=lambda Z: [[z for z in Z if z%de==c] for c in range(de)]
                    Ak,Bk,Sk,Dk=kl(A),kl([y for y in F if y>=fp]),kl(S),kl(D); j0=fp%de
                    L={c:sum(G[x]==-1 for x in range(a1,a2+1) if x%de==c) for c in range(de) if c not in pl}; L={c:v for c,v in L.items() if v and G[a1+(c-a1)%de]==-1}
                    vs=0; est=True
                    for c,v in L.items():
                        oc=[]; l=(j0-c)%de
                        for c2 in L:
                            a,b=len(Ak[c2]),len(Bk[(c2+l)%de])
                            if b<2: continue
                            oc.append((len(Dk[l])+max(0,a-b))/2+len(Sk[(2*c2+l)%de])+len(Dk[l])+2-a-b+2); par+=1; assert v<=oc[-1],(k,p,q,c,c2); o4=max(o4,v/oc[-1])
                        if oc: vs+=sum(oc)/len(oc)
                        else: est=False
                    if L and est: N+=1; assert sum(L.values())<=vs; o1=max(o1,sum(L.values())/vs)
print(f.split('/')[-1],'оценка II:',M1,'доля %.2f |'%o2,'оценка I:',I,'доля %.2f |'%o3,'пары классов:',par,'доля %.2f |'%o4,'суммы:',N,'доля %.2f'%o1,flush=True)

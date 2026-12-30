"""Проверка линейной оценки перелива: сумма по хорошим классам i (mod delta) числа x>a1+k с G=-1 (и зеркально x<a2-k с G=+1) не больше 17*delta+19+(f_p-b1); и оценок (u1)-(u4) размеров классов.
запуск: python3 src/stroenie/pereliv.py n33.txt 0.05   (файл наборов из stroenie.md, доля выборки)"""
import sys,random
def chit(f,mode):
    for l in open(f):
        if l[0]!='L': continue
        x,y,d,s=l.split()[1:5]; h=(len(x)-1)//2; fr='.' if mode==0 else '.?'
        yield h//2,{i-h for i,c in enumerate(x) if c in fr},{i-h for i,c in enumerate(y) if c in fr},{i-2*h for i,c in enumerate(s) if c=='#'},{2*h-i for i,c in enumerate(d) if c=='#'}
rn=random.Random(4); f,dol=sys.argv[1],float(sys.argv[2]); N=0; naib=-10**9; otn=0; prop=0; NU=0
def stor(A,B,S,D):
    yield A,B,S,D
    yield {-x for x in A},{-y for y in B},{-s for s in S},{-d for d in D}
    yield B,A,S,{-d for d in D}
    yield {-y for y in B},{-x for x in A},{-s for s in S},D
for mode in (0,1):
    for k,A0,B0,S0,D0 in chit(f,mode):
        if rn.random()>dol or len(A0)<2*k or len(B0)<2*k: continue
        if max(sum(z%2==r for z in Z) for Z in (S0,D0) for r in (0,1))>k+2: continue
        for A,B,S,D in stor(A0,B0,S0,D0):
            Bs=sorted(B); a1,a2,b1=min(A),max(A),Bs[0]
            for p in range(3):
                for q in range(p+1,min(p+5,len(Bs)-1)):
                    fp=Bs[p]; de=Bs[q]-fp
                    if de>8: continue
                    cl=lambda Z:[sum(z%de==i for z in Z) for i in range(de)]
                    cA,cB,cS,cD=cl(A),cl(B),cl(S),cl(D)
                    if min(cA+cB)<2: prop+=1; continue
                    N0=2*k/de; NU+=1
                    assert max(cA+cB)<=N0+2+2/de+1e-9 and min(cS+cD)>=N0-2-4/de-1e-9 and sum(max(0,N0-z) for z in cA)<=2*de+2+1e-9 and sum(max(0,z-N0) for z in cD)<=2*de+5+1e-9
                    pl=set()
                    for x in range(a1,a2+1):
                        r=(x+fp in S)+(fp-x in D)-(x in A); assert r>=0
                        if r: pl.add(x%de)
                    m=pz=0
                    for x in range(a1,a2+1):
                        if x%de in pl: continue
                        G=(x+fp+de in S)-(fp-x in D); m+=(G==-1 and x>a1+k); pz+=(G==1 and x<a2-k)
                    gr=17*de+19+(fp-b1); N+=2; assert max(m,pz)<=gr,(m,pz,gr); otn=max(otn,max(m,pz)/gr); naib=max(naib,max(m,pz))
print(f.split('/')[-1],'проверок размеров',NU,'перелива',N,'пропущено из-за пустых классов',prop,'| наибольший перелив',naib,'доля оценки %.2f'%otn,flush=True)

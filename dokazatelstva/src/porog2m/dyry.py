# лемма 15'': перебор ВСЕХ дыр в 1..T (не только 1..22), T=34; своя запись, плюс точные min i,j
from itertools import combinations
from fractions import Fraction as F
T=34
prs=[(1,2),(3,6),(4,8),(5,10),(7,14)]
best={}; ijmax=0; cnt=0
for h in range(5):
    L=8-2*h
    for H in combinations(range(1,T+1),h):
        cnt+=1
        Hs=set(H)
        e=next((a for a,b in prs if a not in Hs and b not in Hs),None)
        assert e
        if e==1: J=T-1+1
        else:
            mn={}
            for x in range(1,T+1):
                if x not in Hs: mn.setdefault(x%e,x)
            ML=MR=0
            for t in range(1,e):
                i=mn[t]; j=mn[e-t]; m=(i+j)//e; assert (i+j)%e==0
                ijmax=max(ijmax,i,j)
                ML=max(ML,j+m*e); MR=max(MR,i+max(m+1,3)*e)
            J=ML+MR+(T-2)+2*e     # sum_r (L_r+1), (L_r-1)e<=ML+MR+T-2
        tot=(L+1)*J+L
        if tot>best.get(e,(0,))[0]: best[e]=(tot,h,L,J,H)
print(cnt,'наборов дыр; max i,j =',ijmax)
for e in best: print('e=',e,best[e])
M=max(v[0] for v in best.values()); E=2*M+7; print('пустых <=',M,'E<=',E)
def P(k,E,w):
    r=k-E-7; lhs=F((2*k-2)*(2*k-3)*(2*k-4),3); A=F(4,3)*(F(r)+F(1,2))**3
    q=A+(2*E+28)*(k+2)**2+2*E*(3*k+E+9)**2+8*(5*k)**2 if w==1 else A+(4*E+32)*(2*k+E+11)**2+8*(6*k+1)**2
    return lhs-q
for w in (1,2):
    k0=15000
    y=[P(k0+i,E,w) for i in range(4)]
    d1=y[1]-y[0]; d2=y[2]-2*y[1]+y[0]; d3=y[3]-3*y[2]+3*y[1]-y[0]
    c3=d3/6; c2=d2/2-d3/2; c1=d1-d2/2+d3/3; print(w,'коэф. в точке 15000:',*[float(c) for c in (y[0],c1,c2,c3)])
    k=1200
    kk=[k for k in range(1100,20000) if P(k,E,w)>0]; print('  мин k:',kk[0], 'сплошь' if kk[-1]-kk[0]+1==len(kk) else 'с дырами')
# рост правой части по E при k=15000..: проверка на всех E до k-20
for k in (15000,15001,20000):
    for w in (1,2):
        pr=None; ok=True
        for E1 in range(0,k-20,1 if k==15000 else 37):
            v=P(k,E1,w)
            if pr is not None and v>pr: ok=False
            pr=v
        print(k,w,'левая-правая убывает по E:',ok)
# E=2*1055 (если считать каждое пустое место дважды, как в теореме K)
for E2 in (2*524+7,2*(524+531)):
    print('E=',E2,'мин k:',next(k for k in range(1100,60000) if min(P(k,E2,1),P(k,E2,2))>0))

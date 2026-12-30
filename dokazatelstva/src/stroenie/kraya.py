"""Проверка усиленного блока «края => противоречие»: леммы 6-10 из kraya.md (зазор, квадратность, дыра, лишние далёкие, число далёких).
запуск: python3 src/stroenie/kraya.py n33.txt 0.3   (файл наборов из stroenie.md, доля выборки)"""
import sys,random
def chit(f,mode):
    for l in open(f):
        if l[0]!='L': continue
        x,y,d,s=l.split()[1:5]; h=(len(x)-1)//2; fr='.' if mode==0 else '.?'
        yield h//2,{i-h for i,c in enumerate(x) if c in fr},{i-h for i,c in enumerate(y) if c in fr},{i-2*h for i,c in enumerate(s) if c=='#'},{2*h-i for i,c in enumerate(d) if c=='#'}
rn=random.Random(2); C=dict.fromkeys('всего зазор квадрат дыра лишние далёкие'.split(),0); mg=dict(зазор=0,квадрат=0,дыра=-99,лишние=0,далёкие=-99)
f,dol=sys.argv[1],float(sys.argv[2])
for mode in (0,1):
    for k,A,B,S,D in chit(f,mode):
        if rn.random()>dol: continue
        if len(A)<2*k or len(B)<2*k: continue
        if max(sum(z%2==r for z in Z) for Z in (S,D) for r in (0,1))>k+2: continue
        C['всего']+=1; a1,a2,b1,b2=min(A),max(A),min(B),max(B); W,H=a2-a1,b2-b1; g=len(S)+len(D)+2-len(A)-len(B)
        AL=[x for x in A if x<=a1+k];AR=[x for x in A if x>=a2-k];BL=[y for y in B if y<=b1+k];BR=[y for y in B if y>=b2-k]
        E=4*k+4-len(AL)-len(AR)-len(BL)-len(BR); mA=sum(a1+k<x<a2-k for x in A); mB=sum(b1+k<y<b2-k for y in B); assert E<=4+mA+mB
        if H>W: z=sum(a2+b1<s<a1+b2 for s in S)+sum(b1-a1<d<b2-a2 for d in D); C['зазор']+=1; mg['зазор']=max(mg['зазор'],z); assert z<=2
        if E<=k-9: C['квадрат']+=1; mg['квадрат']=max(mg['квадрат'],abs(W-H)); assert abs(W-H)<=3
        cS=(a1+a2+b1+b2)/2; cD=(b1+b2-a1-a2)/2; r=k-E-7
        if abs(W-H)<=3 and E<=k-20 or abs(W-H)<=3:
            ro=min([abs(s-cS) for s in range(int(cS)-3*k,int(cS)+3*k) if s not in S]+[abs(d-cD) for d in range(int(cD)-3*k,int(cD)+3*k) if d not in D]); mg['дыра']=max(mg['дыра'],r-ro)
            if E<=k-20: C['дыра']+=1; assert ro>=r
            if r>0 and ro>=r:
                om=sum(min(s-a1-b1,a2+b2-s)<r-1.5 for s in S)+sum(min(d-b1+a2,b2-a1-d)<r-1.5 for d in D); C['лишние']+=1; mg['лишние']=max(mg['лишние'],om-g); assert om<=g
        if W+H>6*k+4 and abs(W-H)<=3:
            fi=sum(abs(s-cS)>k+2 for s in S)+sum(abs(d-cD)>k+2 for d in D); C['далёкие']+=1; mg['далёкие']=max(mg['далёкие'],fi-2*E-4); assert fi<=2*E+4
print(f.split('/')[-1],C,'ближе всего к границе:',mg,flush=True)

# Проверка леммы 5 из stroenie.md и число далёких диагоналей у наборов, равномерных по модулю 3.
# запуск: python3 src/stroenie/polovina_kraj.py n25.txt 0.2   (файл наборов, доля случайной выборки)
import sys,random
from collections import Counter
def sets(p):
    x,y,d,s=p; h=(len(x)-1)//2
    return ({i-h for i,c in enumerate(x) if c=='.'},{i-h for i,c in enumerate(y) if c=='.'},{i-2*h for i,c in enumerate(s) if c=='#'},{2*h-i for i,c in enumerate(d) if c=='#'})
rn=random.Random(1); f=sys.argv[1]; dol=float(sys.argv[2]); n2=0; tes=0; far=Counter(); farall=Counter(); mx=-99; kmx=Counter(); Nn=0; prim={}
for l in open(f):
    if l[0]!='L' or rn.random()>dol: continue
    p=l.split()[1:5]; E,F,U,V=sets(p); n=len(p[0]); k=(n-1)//4; Nn+=1
    # опора 1: V_b <= (|V|+(|E|-|F|)+)/2+g+1 во всех классах по модулю M, 4 стороны x 2 направления
    for M in (1,2,3):
        for i in range(M):
            for j in range(M):
                e={(z-i)//M for z in E if (z-i)%M==0}; q={(z-j)//M for z in F if (z-j)%M==0}
                if len(e)<2 or len(q)<2: continue
                u={(z-i-j)//M for z in U if (z-i-j)%M==0}; v={(z+i-j)//M for z in V if (z+i-j)%M==0}
                for (e1,q1,u1,v1) in ((e,q,u,v),(q,e,u,{-z for z in v})):
                    g=len(u1)+len(v1)+2-len(e1)-len(q1); a,b,c,t=min(e1),max(e1),min(q1),max(q1); dl=max(0,len(e1)-len(q1))
                    for Vb,X in ((sum(c-b<=z<=c-a for z in v1),v1),(sum(t-b<=z<=t-a for z in v1),v1),(sum(a+c<=z<=b+c for z in u1),u1),(sum(a+t<=z<=b+t for z in u1),u1)):
                        gr=(len(X)+dl)/2+g+1; n2+=1; assert Vb<=gr,(M,i,j,Vb,gr); mx=max(mx,Vb-(len(X)+dl)/2-g)
    if '?' in ''.join(p): continue
    ce=(min(E)+max(E))/2; cf=(min(F)+max(F))/2
    fr=sum(abs(z-ce-cf)>k+1 for z in U)+sum(abs(z-cf+ce)>k+1 for z in V); farall[min(fr,40)]+=1
    dev=max(abs(sum(z%3==r for z in Z)-len(Z)/3) for Z in (E,F,U,V) for r in range(3))
    if dev<=4: far[fr]+=1; prim[fr]=p
print(f.split('/')[-1],'наборов',Nn,'проверок опоры 1:',n2,'нарушений нет, наибольшее превышение половины сверх запаса %.1f'%mx)
print('   далёких диагоналей у всех:',sorted(farall.items())[-6:]); print('   у равномерных по модулю 3:',sorted(far.items()))
if far: print('   худший:',*prim[max(far)])

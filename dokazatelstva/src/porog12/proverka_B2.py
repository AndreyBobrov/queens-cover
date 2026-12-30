"""Независимая проверка леммы B2(1) (блочная монотонность), неравенства (2.1) и коллапса периодов (B5, шаг 2-4) на списках."""
import sys,random
from math import gcd
def stor(E,F,U,V):
    for t in (0,1):
        for s in (0,1):
            e,f,u,v=(F,E,U,{-z for z in V}) if t else (E,F,U,V)
            if s: f,u,v={-y for y in f},{-z for z in v},{-z for z in u}
            yield e,f,u,v
rn=random.Random(11); d=float(sys.argv[2]); n1=n2=n3=0; mL=mR=0
def bloki(z):
    r=[];i=0
    while i<len(z):
        j=i
        while j<len(z) and z[j]==z[i]: j+=1
        r.append((i,j-i,z[i])); i=j
    return r
for l in open(sys.argv[1]):
    if l[0]!='L' or rn.random()>d: continue
    x,y,dd,s=l.split()[1:5]; h0=(len(x)-1)//2
    E={i-h0 for i,c in enumerate(x) if c=='.'};F={i-h0 for i,c in enumerate(y) if c=='.'};U={i-2*h0 for i,c in enumerate(s) if c=='#'};V={2*h0-i for i,c in enumerate(dd) if c=='#'}
    for par in (None,0,1,2,3): # вся доска и четыре пары чётностей в своих координатах
        if par is None: q=(E,F,U,V)
        else:
            p,r=par>>1,par&1; e={(v-p)//2 for v in E if v%2==p}; f={(v-r)//2 for v in F if v%2==r}
            u={(v-p-r)//2 for v in U if (v-p-r)%2==0}; w={(v+p-r)//2 for v in V if (v+p-r)%2==0}; q=(e,f,u,w)
        for e,f,u,v in stor(*q):
            if len(e)<2 or len(f)<2: continue
            assert all(a+b in u or b-a in v for a in e for b in f)
            a,b,c=min(e),max(e),min(f)
            for uu,vv in ((u,v),):
                L=sum((t+c in uu)+(c-t in vv)-(t in e) for t in range(a,b+1)); z=[int(t+c in uu) for t in range(a,b+1)]; B=bloki(z)
                for h in sorted(t-c for t in f if t-c>L)[:4]:
                    n1+=1; st=[i for i,k,o in B if o and k>=h+L+1]; s1=st[0] if st else len(z)
                    for i,k,o in B:
                        if o and i<s1: assert k<=h+L; mL=max(mL,k/(h+L))
                        if not o and i>=s1: assert k<=h-1; mR=max(mR,k/max(1,h-1))
            S=sorted(f); g=len(u)+len(v)+2-len(e)-len(f)
            for jb in range(3):
                for jt in range(3):
                    if jb+jt+6>len(S): continue
                    def X(fs,sg):
                        R=0
                        for i in range(3):
                            yy=fs[i]; R+=sum((t+yy in u)+(yy-t in v)-(t in e) for t in range(a,b+1))
                        return 2*R
                    xb=X(S[jb:jb+3],1); xt=X(S[::-1][jt:jt+3],-1); n2+=1; assert xb+xt<=12*g+12*(jb+jt)+24
print(sys.argv[1].split('/')[-1],'монотонность:',n1,'совместная оценка:',n2,'нарушений нет; ближе всего к границе: %.2f слева, %.2f справа'%(mL,mR),flush=True)

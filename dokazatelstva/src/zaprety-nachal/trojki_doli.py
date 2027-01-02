"""Правило долей в точных дробях: python3 trojki_doli.py файл_от_trojki_doli... Для каждого множества узоров наибольшее k (через двойственную задачу), порог = наибольшее по множествам + 1. Модули d <= 13: размеры классов из Lean."""
import sys
from fractions import Fraction as F
from trojki_lp import simplex
E={2:F(16),3:F(193,6),4:F(43,2),5:F(169,10),6:F(85,3),7:F(321,14),8:F(103,4),9:F(521,18),10:F(144,5),12:F(205,6)}
def Everh(m): # разностей класса не больше k/m+E'(m)+потери: d+s/2-a/2-b/2+3/2 или 3d/2+s-a/2-3b/2+2
    up=F(2)+F(2,m); lo=F(2)+F(4,m); n=4*m; A=[];R=[]
    def ogr(k,pr):
        row=[F(0)]*n
        for x,v in k.items():
            if x<2*m: row[x]-=v; pr-=v*up
            else: row[x]+=v; pr+=v*lo
        A.append(row);R.append(pr)
    for i in range(m):
        for j in range(m): ogr({i:F(1),m+j:F(1),2*m+(i+j)%m:F(-1),3*m+(j-i)%m:F(-1)},F(2))
    for o in range(4):
        zn=-1 if o<2 else 1; ogr({o*m+i:F(zn) for i in range(m)},F(0 if o<2 else 1))
        if m%2==0:
            for w in (0,1): ogr({o*m+i:F(zn) for i in range(w,m,2)},F(3) if o<2 else F(2))
    hud=None
    for k,pos in (({0:F(-1,2),m:F(-1,2),2*m:F(1,2),3*m:F(1)},F(3,2)),({0:F(-1,2),m:F(-3,2),2*m:F(1),3*m:F(3,2)},F(2))):
        cc=[F(0)]*n; p0=pos
        for x,v in k.items():
            if x<2*m: cc[x]-=v; p0+=v*up
            else: cc[x]+=v; p0-=v*lo
        z=simplex(cc,A,R)[0]+p0; hud=z if hud is None else max(hud,z)
    return hud
Ev={}
def reshit(f,DM=13):
    uz=[];B={};mn=[]
    for l in open(f):
        t=l.split()
        if t[0]=='nabor': T,M,L,h=t[1],int(t[3]),int(t[5]),int(t[7])
        elif t[0]=='uzor': uz.append(list(map(int,t[1:])))
        elif t[0]=='B': B[int(t[1])]=F(t[2])+F(1,10**8)
        elif t[0]=='mnozh': mn.append(list(map(int,t[1:])))
    D=[d for d in range(2,min(M,DM)+1) if M%d==0]; kr=lambda d:2*((21+11*h+d-1)//d)
    for d in D:
        if d not in Ev: Ev[d]=Everh(d)
    def stolb(z): # столбцы (доли по видам и классам, длина) одного узора
        p,q,r=z[0],z[1:M+1],z[M+1:]
        if p>0: return [([[F(x,p) for x in q],[F(x,p) for x in r]])]
        o=[]
        for s in range(2*M):
            if z[1+s]: y=[[F(0)]*M,[F(0)]*M]; y[s//M][s%M]=F(1); o.append(y)
        return o
    SU=[]
    for z in uz:
        co=[]
        for y in stolb(z):
            a=[]
            for d in D:
                for s in (0,1):
                    for i in range(d):
                        g=sum(y[s][i::d]); a+=[-g,g]
            a+=[-sum(y[0]),-sum(y[1]),F(1)]; co.append(a)
        SU.append(co)
    b=[];kk=[]
    for d in D:
        for s in (0,1):
            for i in range(d): b+=[E[d]+B[d]+kr(d),Ev[d]+L+B[d]]; kk+=[F(1,d),F(-1,d)]
    t=F(9,2)+B[1]+2*(21+11*h); b+=[t,t,F(1)]; kk+=[F(1),F(1),F(-4)]
    hud=(F(-1),None); pam={}
    for m in mn:
        co=[c for z in m for c in SU[z]]
        # двойственная: min b*y, для каждого узора (столбец)*y >= 0, kk*y >= 1, y >= 0
        try: z=-simplex([-x for x in b],[[-x for x in c] for c in co]+[[-x for x in kk]],[F(0)]*len(co)+[F(-1)])[0]
        except AssertionError: z=F(10**9)  # k не ограничено
        if z>hud[0]: hud=(z,m)
    k=max(587,int(hud[0])+1) if hud[0]<10**8 else None
    print(f'{{0,{T}}} M={M} l<={L} h={h}: множеств {len(mn)}, наибольшее k = {float(hud[0]):.3f}, запрещено при k >= {k}; модули {D}; узоры худшего {hud[1]}',flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]: reshit(f)
    print("E'(m):",{d:str(v) for d,v in Ev.items()})

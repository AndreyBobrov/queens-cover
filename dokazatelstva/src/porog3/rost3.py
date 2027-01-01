"""Рост по k правил Р и Р+ (раздел 6 текста porog3.md): закрытое при k0 обязано остаться закрытым при больших k. Ещё: до какого m годится лемма 15.
python3 rost3.py зерно секунды [k0, по умолчанию 800]"""
import random,sys,time
from math import gcd
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); K0=int(sys.argv[3]) if len(sys.argv)>3 else 800; KK=[K0+1,K0+20,int(K0*1.1),int(K0*1.3),K0*2,K0*3,K0*6,K0*20,K0*100,10**6]
def F(k,q,N,i,R): # лемма 13
    m=[4*k/q+1,(2*k+2)/q+2]
    if q>1 and 3*q*q+19<=k: m.append(k/q+9*q+2-6.5/q if q%2 else k/q+6.5*q+7-14/q)
    al,be=2+2/q,2+4/q; ob=2.5*(1+(q-N)*be)+1.5*((q-N)*al+i); return min(N*(min(m)+1.5*i)+R,N*(k/q+3.5+1/q)+ob+N*(q-1)*al,N*(k/q+1.5+al+be)+ob+N*(q-1)*al/2)
def dannye(k,q,nB,RB):
    C=[0]+[min(F(k,q,a,nB,RB),k+4.5+1.5*nB) for a in range(1,q+1)]; C2=[max(C[a]+C[m-a] for a in range(max(0,m-q),min(m,q)+1)) for m in range(2*q+1)]; return C,C2
def R(k,q,nB,RB,h,ng,J,Sh2,sg,y): # наибольшее по x из min(V,V')-2k
    C,C2=dannye(k,q,nB,RB); i0=h//q; N=2*ng+sg+RB; om=q//gcd(h,q); F0=2*(q//om)*(om//2) if om>1 else 0; K=2*nB+sg; v=K//(y//q) if y>=q else None; w=-1e9
    for x in range(min(2*q,N//i0)+1):
        Rest=N-x*i0; e=om>1; m=min(2*q,F0+x+J) if e else min(2*q,x); dob=(Rest if e else J*i0+(1+J)*Rest)+Sh2; a=C2[m]+(2*q-m)*(i0+e)+dob
        if v is not None: a=min(a,C2[min(2*q,min(F0+x,v)+J) if e else min(2*q,x,v+J)]+v*(i0+e)+K+dob)
        w=max(w,a)
    return w-2*k
def Rplus(k,q,nB,RB,Rg,h,ng,J,Sh2,sg):
    C,C2=dannye(k,q,nB,RB); s0=2*k+18-q*C[1]; i0=h//q
    if h>=s0: return 1
    u=min(i0,int((s0-h)//q))
    if u<1: return 1
    B=Rg+2*ng+sg+RB+Sh2; return max(C2[min(2*q,2*J+x)]+B-x*u+Sh2 for x in range(B//u+1))-2*k
st={}
def ch(n,b): s=st.setdefault(n,[0,0]); s[0]+=1; s[1]+=b
t0=time.time()
while time.time()-t0<srok:
    q=rn.choice((1,2,3,4,6,8,rn.randint(1,24),rn.randint(1,60))); nB=rn.randint(0,12); sg=rn.choice((3,4,8)); RB=2*nB+sg if nB else 2; h=rn.randint(q,rn.choice((60,300,900))); ng=nB+rn.randint(1,12); J=rn.choice((0,0,1,2,4,8)); Sh2=rn.randint(0,rn.choice((10,80,300))); y=rn.choice((0,nB,nB+rn.randint(0,500))); a=(q,nB,RB,h,ng,J,Sh2,sg,y)
    if R(K0,*a)<0:
        for k in KK: ch('правило Р',R(k,*a)>=1e-6)
    b=(q,nB,RB,2*ng+sg,h,ng,J,Sh2,sg)
    if Rplus(K0,*b)<0:
        for k in KK: ch('правило Р+',Rplus(k,*b)>=1e-6)
for n,(z,b) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}')
kr=lambda k,H:H<=8 or all(k-52-20*a-2*((1+b)*(18+8*a)+1)-3*a>=160 for a in range(H+1) for b in range(H+1-a))
print('лемма 15: наибольшее m, при котором она годится:',{k:max(m for m in range(40) if all(kr(k,j+1) for j in range(m+1))) for k in (587,800,1000,1200,1500)})

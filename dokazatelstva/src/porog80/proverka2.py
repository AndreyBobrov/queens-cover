"""Леммы 3, 8, 9 (шаги 2-4), 11.1 и 12 на полных досках из списков. python3 proverka2.py зерно секунды файл"""
import random,sys,time
rn=random.Random(int(sys.argv[1])); srok=float(sys.argv[2]); st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,-10**9]); s[0]+=1; s[1]+=l>r+1e-9; s[2]=max(s[2],l-r)
po=lambda t:max(0,t)
def doska(A,B,S,D,n):
    k=(n-1)//4; a,b=min(A),max(A); f=sorted(B); H=f[-1]-f[0]
    if len(S)>2*k+1 or len(D)>2*k+1 or len(A)<2*k or len(B)<2*k: return
    r=lambda x,y:(x+y in S)+(y-x in D)-(x in A and y in B); R=lambda y:sum(r(x,y) for x in range(a,b+1))
    bok=lambda y:r(a,y)+r(b,y); l=R(f[0]); sg=l+sum(bok(f[0]+i) for i in range(1,k)); sv=R(f[-1])+sum(bok(f[-1]-i) for i in range(1,k))
    ch('лемма 3.4: sigma низа и верха',sg+sv,8); ch('X лемма 3.4, 7',sg+sv,7)
    ch('лемма 3.3: углы дважды',R(f[0])+R(f[-1])+sum(bok(y) for y in range(f[0],f[-1]+1)),8)
    M=range(a+k+1,b-k); mA=sum(x in A for x in M)
    for _ in range(4):
        p,q,w=sorted(rn.sample(range(min(len(f),12)),3)); La=sum(bok(y) for y in range(f[p]+1,f[q])); Rp=l if p==0 else 2*p+sg
        if f[q]-f[0]<=k-1: ch('лемма 3.1',R(f[p])+La,2*p+sg); ch('X лемма 3.1, -1',R(f[p])+La,2*p+sg-1)
        ch('лемма 3.2',R(f[p])+La,2*p+8)
        G=lambda i,j,x:(x+f[j] in S)-(f[i]-x in D)
        z=lambda i,j,c:sum(G(i,j,x-c*(f[j]-f[i]))!=0 for x in M)
        d=f[q]-f[p]; s1=sg if f[q]-f[0]<=k-1 else 8
        ch('лемма 11.1',max(z(p,q,0),z(p,q,1)),(2*q+s1)*(2*k/d+1))
        t=R(f[p])+z(p,q,1)+z(p,w,0)+z(q,w,0); ch('лемма 12',mA,t); ch('X лемма 12 без одной пары',mA,t-z(q,w,0))
    for _ in range(4):
        d=rn.randint(2,7); p=rn.randrange(min(6,len(f))); N=2*k/d; al=2+2/d; be=2+4/d; c=4+8/d; ka=4+10/d
        kl=lambda M_:[sum(1 for x in M_ if x%d==i)-N for i in range(d)]
        x,y,y1,s,e=kl(A),kl(B),kl([v for v in B if v>=f[p]]),kl(S),kl(D)
        if min(s[(i+j)%d]+e[(j-i)%d]+2-x[i]-y[j] for i in range(d) for j in range(d))<0: continue
        ch('лемма 7: размеры',max(max(x),max(y))-al,0); ch('лемма 7: размеры диагоналей',-be-min(min(s),min(e)),0)
        for kk,im in ((ka,'лемма 8'),):
            ch(im,sum(po(-v-kk) for v in x+y1)+sum(po(v-kk) for v in s+e),2*d+p+2)
        q=rn.randint(1,d); I=rn.sample(range(d),q); j0=f[p]%d; ls=[(j0-i)%d for i in I]; dob=[u for u in range(d) if u not in ls]; P=1+(d-q)*be
        W=sum(1.5*e[(j0-i)%d]+s[(2*i1+j0-i)%d]-x[i1]-1.5*y1[(i1+j0-i)%d] for i in I for i1 in I)/q+1.5*sum(po(e[u]) for u in dob)
        ch('лемма 9, шаги 2-4',W,1.5*P+min(P,c*q)+2.5*(d-q)*al+1.5*p); ch('X лемма 9 без s и x, y',W,1.5*P*.3+1.5*p)
t0=time.time()
for s in open(sys.argv[3]):
    if time.time()-t0>srok: break
    z=s.split()
    if len(z)<5 or '?' in ''.join(z[1:5]): continue
    n=len(z[1]); A,B=({i for i,x in enumerate(z[v]) if x=='.'} for v in (1,2)); S={i for i,x in enumerate(z[4]) if x=='#'}; D={n-1-i for i,x in enumerate(z[3]) if x=='#'}
    doska(A,B,S,D,n); doska({n-1-x for x in A},B,{(n-1)+v for v in D},{v-(n-1) for v in S},n)
for n,(z,b,d) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b}, ближе всего {d:.3g}')

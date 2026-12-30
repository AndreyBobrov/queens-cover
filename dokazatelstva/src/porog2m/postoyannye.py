"""Свой пересчёт постоянных лемм 16' и 17' (отчёт Gemini) перебором delta и p, без его программы. Ветви выписаны заново из текста."""
import math
def konst(k0,cs,lam2,b2,lam1,b1):
    out={}
    for rezh in (2,1):
        mx=[0,None]; lam,be=(lam2,b2) if rezh==2 else (lam1,b1)
        for k in (k0,2*k0,10*k0,1000*k0):
            n=4*k+1; dm=.002*n; root=math.sqrt(k-1)
            ds=sorted({max(1,int(x)) for x in ([1,2,3,5,8,13,30]+[root*i/40 for i in range(1,41)] if rezh==2 else [root+(dm-root)*i/200 for i in range(201)])})
            for d in ds:
                if rezh==2 and d*d>=k-1: d=math.isqrt(int(k)-2)
                if rezh==1: d=min(max(d,math.isqrt(int(k)-1)),int(dm))
                N=2*k/d
                if rezh==2: ver=[(2+2/d,2+2/d)]; a2=2+4/d
                else:
                    # e_A,e_B по отдельности и суммой; c_sum считаем сами точкой неподвижности
                    e1=(d*d+d)/(k-1+d); es=2*e1; eta=e1/d
                    for _ in range(60):
                        a1=2+(e1*N/d+2/d)/(1-e1/d); a2=2+4/d+es*(N+a1)/d
                        zn=2*k-2+2*d-(e1*(N+1)+d*a2+1); es=min(es,(2*d*d+2*d)/zn)
                    ver=[]
                    for eA,eB in ((0,0),(e1,0),(0,e1),(min(e1,es),max(0,es-e1)),(max(0,es-e1),min(e1,es))):
                        ver.append((2+(eB*N/d+2/d)/(1-eB/d),2+(eA*N/d+2/d)/(1-eA/d)))
                    out.setdefault('a',[0,0,9]); out['a'][0]=max(out['a'][0],max(max(v) for v in ver)); out['a'][1]=max(out['a'][1],a2); out['a'][2]=min(out['a'][2],2*(d*d+d)/(es*k))
                for aA,aB in ver:
                    ka=lam/(lam-1)
                    for p in (0,1,5,20,50,200,1000):
                        v1=lam*(d*aB+p)*(.5+(aA+1.5)/(N-1))
                        v2=4.5*be*d+(1.5+ka)*(d*a2+1)+ka*(d*aA+1.5*(d*aB+p))
                        v3=max((2.5+.5*aA)*q+2*ka*(d*d+d)/q+.5*(d*a2+1)+.5*ka*(d*aB+p)+ka*p for q in (be*d,d))
                        for i,v in enumerate((v1,v2,v3)):
                            r=v-(11.79*d if rezh==2 else 20.39*d)-5.9*p-19
                            if mx[1] is None or r/d>mx[0]: mx=[r/d,(k,d,p,i+1,round(v/d,3))]
        out[rezh]=mx
    return out
print('k>=250000 (lam,beta)=(11.7,.25),(9.8,.15):',konst(250000,0,11.7,.25,9.8,.15))
print('k>=500000                               :',konst(500000,0,11.7,.25,9.8,.15))

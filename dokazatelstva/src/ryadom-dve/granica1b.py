# ITOG6, раздел 2: правая часть для {0,1,b}; k = 587 и проверка роста по k
def cap(k,m,bez=False): return 4*k/m+1 if bez else min(4*k/m+1,2*k/m+2+2/m)
def pr(k,b,l,s,sg): T=4+sg; c=lambda m: cap(k,m,m>0.039*(4*k+1)); return T*c(b)+T*c(b-1)+(l+2)*(b-1+T)+2*l+4+s
for nm,v in (('(2,4)',[(l,4-l,4) for l in range(3)]),('(3,3)',[(3,0,3)])):
    ok=[b for b in range(3,400) if all(max(pr(k,b,*x) for x in v)<2*k for k in list(range(587,3000))+[5000,10000,20000])]
    print(nm,'b от',ok[0],'до',ok[-1],'подряд' if ok==list(range(ok[0],ok[-1]+1)) else ok,{b:round(max(pr(587,b,*x) for x in v),1) for b in (16,17,18,19,20,24,91,92,150,230,231)})

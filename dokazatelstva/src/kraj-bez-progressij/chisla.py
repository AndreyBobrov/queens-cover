# К kraj-bez-progressij.md: числа леммы К и теорем 6в, 7а, 7б, 8. Запуск: python3 chisla.py
from fractions import Fraction as Q
def razm(d,k):  # границы размеров классов: столбцы/строки от mE до ME, суммы/разности до MU
    ME=Q(2*k+2,d)+2; mE=2*k-(d-1)*ME
    if d%2: mU=(4*k-(2*k+1)-2*d)/Q(d); MU=2*k+1-(d-1)*mU
    else: mU=(4*k-2*(k+2)-2*d)/Q(d); MU=k+2-(Q(d,2)-1)*mU
    return mE,ME,MU
def m(d,k,i0=0): # разностей одного класса по модулю d на строке, без её потерь
    v=[Q(4*k,d)+1]
    if 3*d*d+19<=k:
        mE,ME,MU=razm(d,k); g=2*MU+2-2*mE
        v+=[ME, max((MU+g+i0+1)/2,(5*MU+4-4*mE+3*i0)/2)]
    return min(v)
if __name__=='__main__':
    k=587
    print('m(d):',{d:float(round(m(d,k),1)) for d in range(2,15)})
    # сверка с формулами текста
    for K in (587,700,1999):
        for d in range(2,14):
            f=Q(K,d)+Q(13*d,2)+7-Q(14,d) if d%2==0 else Q(K,d)+9*d+2-Q(13,2*d); mE,ME,MU=razm(d,K); assert (5*MU+4-4*mE)/2==f and (MU+2*MU+2-2*mE+1)/2<f
    # 7а: сколько дыр
    def z7(d,k,h,g,i0):
        m0=(1 if d>2 else 0)+g; b=m(d,k)+8+Q(7*i0,2); s=1 if d==2 else 2   # m0 взято наибольшее
        return k-Q(9,2)-Q(3*i0,2)-(s*b+2*(d-1)*(1+h)+g+16+4*i0+(1+h)*(18+4*i0+2*m0)+d)
    print('7а: наименьший запас при h=g=i=0:',min((float(z7(d,k,0,0,0)),d) for d in range(2,4*k//34+1)))
    for i0 in (1,2,4): print('7а: i =',i0,'дыр не больше:',{d:max([h for h in range(40) if z7(d,k,h,0,i0)>0],default=-1) for d in (2,3,4,5,6,7,8,10,13,14,20,30,40,58)})
    print('7а: дыр не больше, i = 0 (посторонних нет / столько же):',{d:tuple(max([h for h in range(40) if z7(d,k,h,x*h,0)>0],default=-1) for x in (0,1)) for d in (2,3,4,5,6,7,8,10,13,14,20,30,40,58)})
    for d in range(2,70):
        pred=z7(d,587,0,0,0)
        for K in range(588,4000): 
            z=z7(d,K,0,0,0); assert z>=pred-Q(1,10**9),(d,K); pred=z
    print('7а: запас не убывает по k от 587 до 4000 при всех d от 2 до 69')
    # 6в: I=(1+h)l+1; три случая
    def sl(i,h):
        I=(1+h)*(18+4*i)+1; b=Q(k+26,2)+Q(3*i,2)+8+2*i; n=k-Q(9,2)-Q(3*i,2)
        net=n>i+8+I; odin=n>b+i+8+I; oba=(k-52-10*i-2*I-(i+8))>=125
        return net,odin,oba
    for h in range(9): print('6в: дыр',h,'наибольшее i (ни один, один, оба):',[max([i for i in range(200) if all(sl(j,h)[q] for j in range(i+1))],default=-1) for q in range(3)],'строк подряд нужно 21+4i+%d'%h)
    # 7б
    for s in (1,2): print('7б: классов',s,{d:max([i for i in range(200) if k-Q(9,2)-Q(3*i,2)>s*(m(d,k)+8+2*i+Q(3*i,2))+i+8+(18+4*i+2)+d],default=-1) for d in (2,3,4,5,6,8,10,13,14,20,30)})
    # теорема 8: сумма у края, дыр до eps при nu<=2 (eps<=8+2nu), N>=168+27nu, d=l/L<=4k/N
    for nu in (0,1,2):
        e=8+2*nu; N=168+27*nu; hud=max((1+h1)*(18+4*i0)+Q(3*i0,2)+j for h0 in range(e+1) for h1 in range(e+1-h0) for i0 in range(2*h0+1) for j in (0,)); d=4*k//N; rz=max(h0+i0+18+4*i0+h1+2 for h0 in range(e+1) for h1 in range(e+1-h0) for i0 in range(2*h0+1))
        print('8: nu',nu,'внутренних и 1,5i0 не больше',float(hud),'+ d',d,'+ хвосты',e,'+4,5 =',float(hud+d+e)+4.5,'< 587; размах',rz,'<=',N)

# К ugol-poteri.md: все числа теоремы 2 (раздел 6) и шага 6 теоремы 3 (раздел 7), точные дроби. Запуск: python3 chisla.py (несколько секунд)
from fractions import Fraction as Fr
k=587
print('== Теорема 2, шаг d>=2: h0 дыр до первой тройки свободных, h1 после, i0<=2h0')
def levo(h0,h1,i0,d,k):
    Lf=8+2*i0-h1; l=Lf+10+2*i0-h1; ro=1+h1
    if l<0: return None
    if d==2: m=Fr(k+26,2)+Fr(3*i0,2)
    elif d==3: m=Fr(2*k+161,6)+Fr(3*i0,2)
    elif 3*d*d+19<=k: m=min(Fr(2*k+2,d)+2+Lf, Fr(4*k,d)+1)
    else: m=Fr(4*k,d)+1
    return m+ro*l+d+8+Fr(3*i0,2)
for H in (4,8):
    z=[]
    for K in (587,588,700,1000,3000,10000):
        z.append(min((K-Fr(9,2)-levo(h0,h1,i0,d,K),d,h0,h1,i0) for d in range(2,K//16+1) for h0 in range(H+1) for h1 in range(H+1-h0) for i0 in range(2*h0+1) if levo(h0,h1,i0,d,K) is not None))
    print(f'дыр до {H}: наименьший запас по k:',[(float(a),b) for a,*b in z]); assert all(a[0]>0 for a in z)
print('размах строк: 20+11h; h=4:',20+44,' h=8:',20+88)

print('== Теорема 3, конец: все четыре угла сплошные, каждая дыра стоит двух потерь')
f=lambda N:Fr(N*(N*N-1),3)
def D(k,T,l,De,u): R=2*k-u; return Fr(R*(R+1)*(2*R+1),6)+u*R*R-2*f(k+2)-2*f(k-1)-Fr((2*k+1)*De*De,2)-(2*l+T)*R*R
def koef(F):      # коэффициенты многочлена третьей степени по значениям в 0..3
    y=[F(x) for x in range(4)]; d1=[y[i+1]-y[i] for i in range(3)]; d2=[d1[i+1]-d1[i] for i in range(2)]; d3=d2[1]-d2[0]
    return [d3/6, d2[0]/2-d3/2, d1[0]-d2[0]/2+d3/3, y[0]]
hud=None
for T in range(5):
    for H0 in range(5-T):
        for H1 in range(5-T-H0):
            for p in range(2*H0+1):
                g=4-T+p; l=(4*g+6-4*H1)*(1+H1); De=14+p+2*g+2*l; assert l<587-8
                b=max((D(587,T,l,De,u),u) for u in range(0,400) if all(z>0 for z in koef(lambda x:D(587+x,T,l,De,u)))) # падает, если u нет
                q=(float(b[0]/587**3),T,H0,H1,p,l,De,b[1]); hud=min(hud,q) if hud else q
print('худший случай: запас %.3f k^3, T=%d, дыр до тройки %d, после %d, p=%d, лишних %d, сдвиг %d, u=%d'%hud)

# К krajnyaya-stroka.md: пороги теорем Б, В, Г и усиленная 6а для любого h. python3 porogi.py
import math
M=lambda k,q:(k-14)/q+6.5*q+7 if q%2==0 else (k-6.5)/q+9*q+2
def porog(L,B,NZ,m):
    k=max(587,188+47*NZ if NZ>8 else 587); sp=math.ceil((21+11*NZ)/m)
    while not(3*m*m+19<=k and k-4.5-(m-1)*M(k,m)-L>B+sp): k+=1
    return f'k >= {k}, n >= {4*k+1}; нужно больше {B}+{sp}, есть {k-4.5-(m-1)*M(k,m)-L:.1f}'
print('Б: ',porog(2,88,2,2)); print('В: ',porog(8,124,22,2)); print('В, (1,7,11) и (4,10,11): ',porog(8,92,13,2)); print('Г, модуль 2:',porog(2,74,2,2),'| модуль 4:',porog(2,39,2,4),'| модуль 6:',porog(2,24,2,6))
for h in range(1,60):
    k=max(587,188+47*h)
    for h0 in range(h+1):
        for h1 in range(h-h0+1):
            for i in range(2*h0+1):
                r=1 if h1==0 else 2; l=18+4*i; y=h0+i; assert y+l+h1+2<=20+11*h and k-38-6*i-2*r*l-y>=125
print('усиленная 6а: k >= 188+47h хватает, h до 59')

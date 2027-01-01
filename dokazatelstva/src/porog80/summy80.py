"""Хватает ли порогов porog80.md при любом распределении потерь. Угол стоит 2 и входит в l двух краёв; потеря на стороне входит в l своего края
и, если она у конца стороны, в sigma соседнего края. Вместе не больше 8. Коллапсу нужно m_A+m_B > k-47, поэтому допустимо 1-47/20000."""
from itertools import product
T={(4,4):.60,(2,5):.515,(2,4):.4985,(1,5):.482,(3,4):.535,(0,6):.462,(2,2):.465,(1,4):.462,(0,4):.397}
def razb(n,m): # все наборы из m неотрицательных чисел с суммой не больше n
    if m==0: yield (); return
    for i in range(n+1):
        for r in razb(n-i,m-1): yield (i,)+r
def sost(sered):
    S=set()
    for nl,nr,vl,vr in product((0,1),repeat=4):
        for z in razb(8-2*(nl+nr+vl+vr),12 if sered else 8):
            Nl,Nr,Vl,Vr,Ln,Lv,Pn,Pv=z[:8]; n,v,l,p=z[8:] if sered else (0,0,0,0) # буква: край (низ, верх, лево, право), вторая буква: у какого конца
            a,b,c,d=nl+nr+Nl+Nr+n,vl+vr+Vl+Vr+v,nl+vl+Ln+Lv+l,nr+vr+Pn+Pv+p
            S.add(((a,a+Ln+Pn),(b,b+Lv+Pv),(c,c+Nl+Vl),(d,d+Nr+Vr)))
    return S
def hud(T,S):
    m={}
    def c(q):
        if q not in m: m[q]=min([v for (l,s),v in T.items() if l>=q[0] and s>=q[1]] or [9])
        return m[q]
    return max((min(c(n),c(v))+min(c(l),c(p)),(n,v,l,p)) for n,v,l,p in S)
if __name__=='__main__':
    for sered in (False,True):
        S=sost(sered); h=hud(T,S); print('с серединами сторон' if sered else 'без середин сторон','распределений',len(S),'наибольшая сумма',round(h[0],6),h[1],'допустимо',1-47/20000,'ПРОХОДИТ' if h[0]<=1-47/20000 else 'НЕТ')
        print('  сумма sigma противоположных краёв не больше',max(max(n[1]+v[1],l[1]+p[1]) for n,v,l,p in S))
    for q in T:
        U=dict(T); del U[q]; print('  без случая',q,'сумма',round(hud(U,S)[0],4))

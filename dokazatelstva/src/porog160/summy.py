"""Хватает ли таблицы c[(l, sigma)] при любом распределении 8 потерь (угол стоит 2). c монотонна: случай (l,s) закрыт всякой записью (l',s') с l'>=l, s'>=s."""
import sys
from itertools import product
def rasp(n,k):
    if k==1: yield (n,); return
    for i in range(n+1):
        for r in rasp(n-i,k-1): yield (i,)+r
def situacii():
    var=set()
    for bl,br,tr,tl in product((0,1),repeat=4):
        n=8-2*(bl+br+tr+tl)
        for (Bl,Br,Ru,Rl,Tr,Tl,Lu,Ll) in rasp(n,8):
            b,t,l,r=Bl+Br+bl+br,Tl+Tr+tl+tr,Ll+Lu+bl+tl,Rl+Ru+br+tr
            var.add((((b,b+Ll+Rl),(t,t+Lu+Ru)),((l,l+Bl+Tl),(r,r+Br+Tr))))
    return var
def hudshee(T,var):
    c=lambda q:min([v for (l,s),v in T.items() if l>=q[0] and s>=q[1]] or [9]); m={q:c(q) for x in var for y in x for q in y}
    return max((min(m[x[0]],m[x[1]])+min(m[y[0]],m[y[1]]),x,y) for x,y in var)
if __name__=='__main__':
    V=situacii(); print('разных распределений',len(V)); lim=1-47/40000
    for imya,T in (('razbor.cpp',{(0,4):.40,(1,4):.462,(3,4):.536,(4,4):.598,(0,6):.462,(2,5):.53,(2,4):.4985,(1,5):.468,(2,2):.468}),
                   ('razbor2.cpp',{(0,4):.395,(1,4):.44,(3,4):.558,(4,4):.603,(0,6):.44,(2,5):.4985})):
        h=hudshee(T,V); print(imya,'наибольшая сумма',round(h[0],6),'допустимо',lim,'проходит' if h[0]<=lim else 'НЕ ПРОХОДИТ')

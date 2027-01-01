"""Явные крайние строки для b = 6 и 7, случай (2,4): проверка по определению, k = 587. python3 stroka.py stroka_b6.txt stroka_b7.txt
D разность, P сумма в свободном столбце, d и p в занятом, точка: столбец занят, диагоналей нет. Левее столбца 0 и правее W диагонали ставим только там, где без них свободный столбец не накрыт на строке 1 или b."""
import sys
k=587
for f in sys.argv[1:]:
    b=int(f[f.index('_b')+2:f.index('.txt')]); u=open(f).read().split('\n')[1].strip(); W=len(u)-1; e=[c in 'DP' for c in u]
    q={x:c in 'Dd' for x,c in enumerate(u)}; r={x:c in 'Pp' for x,c in enumerate(u)}
    for x in range(W+1):
        for y in (1,b):
            if e[x] and not q.get(x-y) and not r.get(x+y): # не накрыт: годится только место за краем
                assert x-y<0 or x+y>W,(x,y); (q if x-y<0 else r)[x-y if x-y<0 else x+y]=True
    Q=lambda z:int(q.get(z,False)); R=lambda z:int(r.get(z,False))
    for y in (0,1,b): assert all(Q(x-y)+R(x+y)>=e[x] for x in range(W+1))
    l=sum(Q(x)+R(x)-e[x] for x in range(W+1)); s=0
    for y in range(1,b+1):
        for t in (Q(-y)+R(y),Q(W-y)+R(W+y)): t-=y in (1,b); assert t>=0; s+=t
    A=[x for x in range(W+1) if e[x]]; kl=all(max(sum(x%m==i for x in A) for i in range(m))<=(2*k+2*m+2)//m for m in range(2,92))
    kr=[h for h in range(9) for v in (e,e[::-1]) if sum(not z for z in v[:21+11*h])<=h]
    print(f'b = {b}: столбцов {W+1} (можно {4*k+1}), свободных {len(A)} (нужно {2*k}), l = {l}, l+s = {l+s}; размеры классов по модулям 2-91 в норме: {"да" if kl else "нет"}; края не сплошные при всех h: {"да" if not kr else "нет, h = "+str(sorted(set(kr)))}')
    print('   разностей в чётных и нечётных столбцах',[sum(Q(x) for x in range(i,W+1,2)) for i in (0,1)],', сумм',[sum(R(x) for x in range(i,W+1,2)) for i in (0,1)],f', а нужно не меньше {k/2-16}'); print('   '+u[:34]+' ... '+u[-34:])

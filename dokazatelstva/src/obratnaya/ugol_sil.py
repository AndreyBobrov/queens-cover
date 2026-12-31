"""ugol.md, усиленная теорема: угол без потерь накрыт разностью, плюсы разрешены. D свободные отступы вне P. Каждый шаг доказательства на всех рисунках. python3 ugol_sil.py H"""
import os,sys
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'ugol_shagi.py')).read(); h=int(sys.argv[1]); st={}; kol=0; splus=0
exec(src[src.index('def go('):src.index('def ris(')])
def ch(n,ok): s=st.setdefault(n,[0,0]); s[0]+=1; s[1]+=not ok
def ris(p,w,S,T):
    global kol,splus
    if not w[0]: return
    kol+=1; s={i for i in range(h+1) if S[i]}; t={i for i in range(h+1) if T[i]}; P={i for i in range(2*h+1) if p[i]}; D=s-P
    splus+=any(i+d in P for i in P if i<=h for d in s if d)
    ch('S=T',s==t); ch('D накрыты разностями с обеих сторон',all(w[i]==1 and w[-i]==1 for i in D))
    ch('1: D+T внутри S',all(x+y in s for x in D for y in t if x+y<=h)); ch('2: P-T внутри S',all(i-y in s for i in P if i<=h for y in t if y<=i))
    ch('3: i из P, y из T, i+y свободно => i+2y из P',all(i+2*y in P for i in P if i<=h for y in t if y and i+y in s and i+2*y<=2*h))
    ch('сумм двух чисел из D в P нет',not any(x+y in P for x in D for y in D if x+y<=h)); H=h//2; d=sorted(i for i in D if i<=H)
    if len(d)>1:
        ch('дополнение: все кратные d до 2h лежат в D',all(i in D for i in range(0,2*H+1,d[1]))); ch('дополнение: между 0 и d не больше одной свободной линии',sum(1 for i in s if 0<i<d[1])<=1)
        ch('X между 0 и d ни одной',not any(0<i<d[1] for i in s))
    else: ch('дополнение: если D только 0, то свободных до h не больше двух',sum(1 for i in s if i<=H)<=2)
    if len(d)>1: ch('ТЕОРЕМА: D на половине глубины решётка',d==list(range(0,d[-1]+1,d[1])))
go(0,{},{},{},{}); print('H =',h,'рисунков',kol,'из них с плюсами',splus); [print(f'  {n}: случаев {a}, нарушений {b}') for n,(a,b) in st.items()]

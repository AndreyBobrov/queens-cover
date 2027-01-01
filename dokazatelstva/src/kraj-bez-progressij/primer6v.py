# К kraj-bez-progressij.md, теорема 6в: почему мало l+2 строк подряд. Запуск: python3 primer6v.py
# Свободны строки 0..l+1 (их l+2), столбцы 0 и от l+2 до w. Потерь строк 0 и 1 ровно l, а внутренний кусок разностей на строке 0 доходит до края.
for l in (2,4,6,10,18,22,38):   # l = 18+4i чётно; при нечётном l на одну потерю больше
    for w in (100,101,300):
        E={0}|set(range(l+2,w+1)); F=set(range(l+2)); V={-2*i for i in range(1,w//2+1)}|set(range(1,l+2)); U={0}
        for x in E:
            for y in F:
                if y-x not in V and x+y not in U: U.add(x+y)
        r=lambda y:[(x+y in U)+(y-x in V)-(x in E) for x in range(w+1)]; L=r(0)+r(1); assert min(L)>=0
        assert 0 not in V; N=0
        while 2+2*N<=w and -(2+2*N) in V: N+=1
        print('l',l,'w',w,'потерь строк 0 и 1:',sum(L),'кусок мест:',N,'кончается у столбца',2*N)
        assert sum(L)==l and N==w//2

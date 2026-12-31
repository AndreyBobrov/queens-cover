"""Решётка с шагом d у края (reshetka.md): проверка промежуточных неравенств на списках накрытий. python3 reshetka.py секунд файл...
Нижняя строка c, v(x)=1[c-x в V]; D={i>=1: c+id свободна}; L, L' потери строк c и c+d. Кусок разностей с шагом 2d внутренний, если его левый конец z>=a+2d.
1: для внутреннего куска из N мест |D на [2,N+1]| <= потери строки c на его местах + потери строки c+d на местах x+d + e, e=1 если последнее место > b-d.
2: разностей на строке c не меньше наименьшего из (|V|+2-3g)/2 и (2|E|-|U|-g-1)/2.
3: разностей класса a mod d на строке c не больше max((|V'|+g'+1)/2, (|V'|+|E'|-|F'|+2g')/2) (лемма 5 для пары классов).
4: место хвостового куска, где столбец занят, это потеря."""
import os,sys,time
from collections import Counter
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','stroenie'))
ar=sys.argv; sys.argv=['x']
from stroenie import nabory,mnozh
st={}
def ch(n,l,r):
    s=st.setdefault(n,[0,0,-10**9]); s[0]+=1; s[2]=max(s[2],l-r)
    if l>r: s[1]+=1; (print('НАРУШЕНИЕ',n,l,r) if n[0]!='X' and s[1]<3 else None)
def otr(E,F,U,V,sx,sy):
    if sx: E={-x for x in E}; U,V=V,U
    if sy: F={-y for y in F}; U,V={-v for v in V},{-u for u in U}
    return E,F,U,V
sod=Counter(); t0=time.time(); srok=float(ar[1])/len(ar[2:])
for f in ar[2:]:
    t1=time.time(); L_=list(nabory(f))
    for q in L_[::max(1,len(L_)//4000)]:
        if time.time()-t1>srok: break
        if '?' in q[0]+q[1]: continue
        E0,F0,U0,V0=mnozh(q)
        for sx in (0,1):
            for sy in (0,1):
                E,F,U,V=otr(E0,F0,U0,V0,sx,sy); a,b,c=min(E),max(E),min(F); g=len(U)+len(V)+2-len(E)-len(F)
                Q=[x for x in range(a,b+1) if c-x in V]; r=lambda y,x:(x+y in U)+(y-x in V)-(x in E)
                n2=min(len(V)+2-3*g,2*len(E)-len(U)-g-1); ch('2 разностей на строке не меньше',n2,2*len(Q)); ch('X 2 на 1 больше',n2+2,2*len(Q))
                for d in range(1,8):
                    if c+d not in F: continue
                    D={i for i in range(1,99) if c+i*d in F}; Qs=set(Q)
                    E1={x for x in E if (x-a)%d==0};F1={y for y in F if (y-c)%d==0};V1={v for v in V if (v-c+a)%d==0};U1={u for u in U if (u-a-c)%d==0}; g1=len(U1)+len(V1)+2-len(E1)-len(F1)
                    ch('3 класс a',2*sum(1 for v in V1 if v<=c-a),max(len(V1)+g1+1,len(V1)+len(E1)-len(F1)+2*g1)); ch('X 3 на 2 меньше',2*sum(1 for v in V1 if v<=c-a),max(len(V1)+g1+1,len(V1)+len(E1)-len(F1)+2*g1)-2)
                    for z in Q:
                        if z-2*d in Qs: continue
                        kus=[z]
                        while kus[-1]+2*d in Qs: kus.append(kus[-1]+2*d)
                        N=len(kus)
                        if z-2*d>=a:
                            zar=sum(r(c,x) for x in kus)+sum(r(c+d,x+d) for x in kus if x+d<=b); e=kus[-1]>b-d; DD=sum(1 for i in range(2,N+2) if i in D)
                            ch('1 внутренний кусок',DD,zar+e); ch('X 1 без потерь строки c+d',DD,sum(r(c,x) for x in kus)+e); sod['внутренних кусков, d>1' if d>1 else 'внутренних кусков, d=1']+=1; sod['наибольший N']=max(sod['наибольший N'],N)
                        else:
                            ch('4 хвост',sum(1 for x in kus if x not in E),sum(r(c,x) for x in kus)); sod['хвостов']+=1
for n,(z,b_,d) in sorted(st.items()): print(f'{n}: случаев {z}, нарушений {b_}, ближе всего {d}')
print(dict(sod))

"""Строки ровно 0, a, b с общим делителем g > 1 (recenzent5/ITOG8.md, раздел 2), своей программой: python3 pary_delitel.py программа_pary_moy bmax [K [bmin [amin]]]
Класс столбцов по модулю g закрыт при потерях не больше c, если свободных столбцов в нём не хватает. c00: в классе оба крайних столбца, c10: один, c11: ни одного. Запрет, если (c00+1)+(g-1)(c11+1) > sigma и 2(c10+1)+(g-2)(c11+1) > sigma."""
import subprocess,sys,re,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import pary_doli
from math import gcd
P=sys.argv[1]; bm=int(sys.argv[2]); K=int(sys.argv[3]) if len(sys.argv)>3 else 587; b0=int(sys.argv[4]) if len(sys.argv)>4 else 2; a0=int(sys.argv[5]) if len(sys.argv)>5 else 2
pam={}; doli=set()
def zak(g,t,lm,c,ml,mr):
    l=min(lm,c); x=(g,t,l,c,ml,mr)
    if x not in pam:
        o=subprocess.run([P,'k',str(l),str(c),t],capture_output=True,text=True,env=dict(os.environ,GG=str(g),ML=str(ml),MR=str(mr),PRED='20000000')).stdout; m=re.search(r'закрыт при k >= (\d+)',o); pam[x]=int(m[1]) if m else None
        if pam[x] is None or pam[x]>K: # счёт классов не помог: правило долей
            f='/tmp/pary_d.tmp'; o=subprocess.run([P,'d',str(l),str(c),t],capture_output=True,text=True,env=dict(os.environ,GG=str(g),ML=str(ml),MR=str(mr),PRED='20000000')).stdout; open(f,'w').write(o)
            try: v=pary_doli.reshit(f,False)
            except Exception as e: v=None
            pam[x]=int(v)+1 if v is not None and 0<=v<10**6 else 1 if v is not None and v<0 else None; doli.add((g,t))
    return pam[x] is not None and pam[x]<=K
for b in range(b0,bm+1):
    for a in range(a0,b):
        g=gcd(a,b)
        if g<2: continue
        t=f'{a//g},{b//g}'; r=[]
        for lm,sm in ((2,4),(3,3)):
            c={}
            def dost(): # хватает ли найденных запасов
                return len(c)==3 and (c[0,0]+1)+(g-1)*(c[1,1]+1)>sm and 2*(c[1,0]+1)+(g-2)*(c[1,1]+1)>sm
            for md,nach in (((0,0),1),((1,0),2),((1,1),2)):
                q=-1
                if zak(g,t,lm,nach,*md): q=nach
                else:
                    for w in range(nach):
                        if zak(g,t,lm,w,*md): q=w
                        else: break
                c[md]=q
            if not dost(): # пробуем увеличить
                for md in ((1,1),(1,0),(0,0)):
                    while not dost() and c[md]<sm and c[md]>=(1 if md==(0,0) else 2) and zak(g,t,lm,c[md]+1,*md): c[md]+=1
            r.append((dost(),c))
        mx=max([v for (gg,tt,*_),v in pam.items() if gg==g and tt==t and v] or [0])
        print(f'0,{a},{b} g={g}: '+'; '.join(f"{n} {'ДА' if x[0] else 'НЕТ'} c00={x[1][0,0]} c10={x[1][1,0]} c11={x[1][1,1]}" for n,x in zip(('(2,4)','(3,3)'),r))+f'; наибольший порог k {mx}'+(' (доли)' if (g,t) in doli else ''),flush=True)

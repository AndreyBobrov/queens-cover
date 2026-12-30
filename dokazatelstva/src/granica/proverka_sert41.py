"""proverka_sert41.py файл.jsonl[.gz] [...] : независимая проверка сертификатов, только целые числа. Код возврата 0, если верны все.
Строка файла: {"n":2785,"p":0,"rows":[[номер,кратность],...],"cols":...,"diff":...,"sum":...,"w":{"rows":[...],"cols":[...],"diff":[...],"sum":[...]},"abs":true}
 Координаты настоящие, от -2k до 2k, n=4k+1: rows это y, cols это x, diff это y-x, sum это x+y. Кратность: сколько ферзей стоит на линии. Веса w целые, в том же порядке, что номера.
 "abs":true : номера это модули, кратность общая на +-, вес у обеих линий один. Тогда сертификат годится для любой расстановки знаков.
Противоречие: каждый ферзь стоит в клетке, все четыре линии которой есть в списках, поэтому сумма (кратность*вес) по линиям равна сумме весов занятых клеток и не больше суммы max(0, вес клетки) по всем
 допустимым клеткам. Если она строго больше, такой расстановки нет."""
import sys,json,gzip,numpy as np
KEY=('rows','cols','diff','sum')

def check(c):
    n=c['n']; k,r=divmod(n-1,4); m=2*k+1; ab=bool(c.get('abs'))
    if r: return 'n не вида 4k+1'
    for q in KEY:
        L=c[q]; W=c['w'][q]
        if len(L)!=len(W): return q+': разное число номеров и весов'
        if any(type(x) is not int for z in L for x in z) or any(type(x) is not int for x in W): return q+': не целые'
        if len({z for z,_ in L})!=len(L) or any(t<=0 for _,t in L): return q+': повтор номера или кратность не больше нуля'
        if sum(t for _,t in L)!=m: return q+f': кратности дают {sum(t for _,t in L)}, а ферзей {m}'
        top=2*k if q in('rows','cols') else 4*k
        if any(abs(z)>top or (ab and z<0) for z,_ in L): return q+': номер вне доски'
    big=max((abs(x) for q in KEY for x in c['w'][q]),default=0)
    if big*4*n*n>=2**62: return 'веса слишком велики для точного счёта в int64'
    left=sum(t*w for q in KEY for (_,t),w in zip(c[q],c['w'][q])); T={}
    for q in KEY:
        top=2*k if q in('rows','cols') else 4*k; v=np.zeros(2*top+1,np.int64); on=np.zeros(2*top+1,bool)
        for (z,_),w in zip(c[q],c['w'][q]):
            for s in ({z,-z} if ab else {z}): v[s+top]=w; on[s+top]=True
        T[q]=(v,on)
    a=np.arange(-2*k,2*k+1); right=0; xs=a[T['cols'][1]]
    for y in a[T['rows'][1]]:
        d=y-xs+4*k; s=y+xs+4*k; ok=T['diff'][1][d]&T['sum'][1][s]; w=T['rows'][0][y+2*k]+T['cols'][0][xs+2*k]+T['diff'][0][d]+T['sum'][0][s]; right+=int(w[ok&(w>0)].sum())
    if left<=right: return f'противоречия нет: {left} не больше {right}'
    return None
if __name__=='__main__':
    good=bad=0; B={}
    for f in sys.argv[1:]:
        for i,l in enumerate(gzip.open(f,'rt') if f.endswith('.gz') else open(f)):
            if not l.strip(): continue
            c=json.loads(l); e=check(c)
            if e: bad+=1; print(f'{f}:{i+1} n={c.get("n")}: НЕВЕРЕН: {e}')
            else: good+=1; B[c['n']]=B.get(c['n'],0)+1
    print(f'верных {good}, неверных {bad}, досок {len(B)}'+(f' ({min(B)}..{max(B)})' if B else '')); sys.exit(bad>0 or not good)

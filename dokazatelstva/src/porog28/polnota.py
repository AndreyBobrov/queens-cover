#!/usr/bin/env python3
# polnota.py K HO "m A m A ..." ПАПКА [ПАПКА ...] : полон ли счёт. Читает журналы vk.py (sk_24_3.txt, os_24_7.txt) и lestnica.py (24_7.txt), сколько угодно папок вместе.
# Разбор, оба случая: число задач во всех журналах одно, части есть все от 0 до последней, взятых задач столько, сколько всего, у каждой часть закрыта, настройки (k, l, sigma, потолок) и таблица скоплений те, что заявлены, порчи нет.
# Скопления: для каждой строки таблицы в обоих случаях проходы закрыты и вместе идут от заявленной высоты до бесконечности без пропуска; проход с sigma края не берёт строк выше k-1.
# Ответ 0, если всё полно. Дыру, чужую настройку и незакрытое печатает.
import sys,os,re
K,HO=int(sys.argv[1]),int(sys.argv[2]); T=sys.argv[3].split(); tab={int(T[i]):int(T[i+1]) for i in range(0,len(T),2)}; plokho=[]; f=[]
for d in sys.argv[4:]:
    for n in sorted(os.listdir(d)):
        if re.fullmatch(r'(sk_|os_)?\d\d_\d+\.txt',n): f.append((n[:-4],open(os.path.join(d,n),'rb').read().replace(b'\0',b'').decode('utf8','replace')))
def bad(*a): plokho.append(' '.join(map(str,a)))
osn={(2,4):[],(3,3):[]}; sk={}; prov=0
for n,r in f:
    if 'ОШИБКА' in r: bad(n,'в журнале ОШИБКА'); continue
    if 'закрытий правилом KRAJ пересчитано' in r: prov+=1
    nastr=re.findall(r'НАСТРОЙКИ: k=(\d+), l=(\d+), sigma=(\d+), .*?H=(\d+), .*?часть (\d+) из (\d+), порча (\d+)',r)
    if not nastr: bad(n,'нет строки настроек (прогон оборван?)'); continue
    for w in nastr:
        if int(w[0])!=K: bad(n,'k =',w[0])
        if w[6]!='0': bad(n,'порча',w[6])
    if n.startswith('sk_'):
        pr=re.findall(r'\((\d),(\d)\) скопление m=(\d+) \[(\d+),(\d+|inf)[\])][^:\n]*: ([^;]*); вершин',r); W=int(nastr[0][3])
        if len(pr)!=len(nastr): bad(n,'проходов',len(pr),'а строк настроек',len(nastr))
        for (l,s,m,a,b,ot),w in zip(pr,nastr):
            if ot!='ЗАКРЫТО': bad(n,f'проход [{a},{b}]:',ot)
            else: sk.setdefault((int(l),int(s),int(m)),[]).append((int(a),10**15 if b=='inf' else int(b)))
            if b!='inf' and int(b)+W>K-1: bad(n,f'проход [{a},{b}] с sigma края берёт строки до {int(b)+W}, выше k-1')
            if b=='inf' and int(w[2])!=8: bad(n,'проход до бесконечности с sigma',w[2])
    else:
        m=re.search(r'задач (\d+), взято (\d+), первая неоконченная (-?\d+)',r); o=re.search(r'основной: ([^;]*); вершин (\d+)',r); u=re.search(r'УСЛОВИЕ: считаются закрытыми скопления \(m, A, B\):(.*)',r); w=nastr[0]
        if not m or not o: bad(n,'нет итога'); continue
        t={int(a):int(b) for a,b in re.findall(r'\((\d+), (\d+), inf\)',u[1])} if u else {}
        if t!=tab or (u and len(re.findall(r'\(',u[1]))!=len(t)): bad(n,'таблица скоплений не та:',t)
        if int(w[3])!=HO: bad(n,'потолок',w[3])
        if not o[1].startswith('ЗАКРЫТ') or ': НЕТ' in r: bad(n,'не закрыто:',o[1],' '.join(re.findall(r'(\{[^}]*\}): НЕТ',r)))
        key=(int(w[1]),int(w[2]))
        if key not in osn: bad(n,'случай',key); continue
        osn[key].append((int(w[4]),int(w[5]),int(m[1]),int(m[2]),int(o[2]),n))
if HO>K-1: bad('потолок больше k-1')
for key,v in osn.items():
    if not v: bad('случай',key,'журналов разбора нет'); continue
    P={x[1] for x in v}; N={x[2] for x in v}
    if len(P)>1 or len(N)>1: bad('случай',key,'в журналах разное число частей или задач:',P,N); continue
    P,N=P.pop(),N.pop(); c=[x[0] for x in v]; net=sorted(set(range(P))-set(c)); dv=sorted({x for x in c if c.count(x)>1}) if len(c)!=len(set(c)) else []
    if net: bad('случай',key,f'нет частей: {len(net)} из {P}:',*net[:20])
    if dv: bad('случай',key,'часть посчитана дважды:',*dv[:10])
    vz=sum(x[3] for x in v if x[0] not in dv)+sum(next(x[3] for x in v if x[0]==q) for q in dv)
    if vz!=N: bad('случай',key,f'взято задач {vz} из {N}')
    print(f'разбор {key}: частей {len(set(c))} из {P}, задач взято {vz} из {N}, вершин {sum(x[4] for x in v)}')
for l,s in osn:
    for m,A in tab.items():
        v=sorted(sk.get((l,s,m),[])); d=A-1
        for a,b in v:
            if a<=d+1: d=max(d,b)
        if d<10**15: bad(f'скопление ({l},{s}) m={m} с {A}:','журнала нет' if not v else f'покрыто только до {d}')
print(f'журналов {len(f)}, из них с пересчётом {prov}; скоплений закрыто проходами: {len(sk)}, нужно {2*len(tab)}')
print('ПОЛНО' if not plokho else f'НЕ ПОЛНО, замечаний {len(plokho)}:'); [print('  ',x) for x in plokho[:60]]; sys.exit(bool(plokho))

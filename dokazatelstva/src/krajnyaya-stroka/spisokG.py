# К krajnyaya-stroka.md, теорема Г: четвёрки 0,a,b,c с c от C1 до C2 при двух потерях, модули 2, 4, 6. python3 spisokG.py C1 C2   (c=10: около шести минут и 1,5 ГБ)
# Без чисел: python3 spisokG.py : только последний шаг, какие наборы складываются из незапрещённых четвёрок.
import itertools,subprocess,sys,re
ZHIV=[(1,2,3),(2,3,5),(1,5,6),(2,4,6),(2,5,7),(3,4,7),(1,7,8),(2,6,8),(3,5,8),(1,8,9),(2,7,9),(3,6,9),(4,5,9),(1,5,10),(1,6,10),(1,9,10),(2,5,10),(2,7,10),(2,8,10),(3,5,10),(3,7,10),(3,8,10),(4,5,10),(4,6,10),(4,9,10),(5,6,10),(5,7,10),(5,8,10),(5,9,10)]
if len(sys.argv)<3:
    for nm,zh in (('теорема Г',ZHIV),('вместе с теоремой 20 (d=3,4,5)',[t for t in ZHIV if not any({d,2*d}<=set(t) for d in (3,4,5))])):
        print(nm,': четвёрок не запрещено',len(zh),*[f'; наборов из {r+1} линий: '+str([(0,)+s for s in itertools.combinations(range(1,11),r) if all(t in zh for t in itertools.combinations(s,3))]) for r in (4,5)])
    sys.exit()
zh=[]; B={2:0,4:0,6:0}
for c in range(int(sys.argv[1]),int(sys.argv[2])+1):
    for a,b in itertools.combinations(range(1,c),2):
        for m in (2,4,6):
            o=subprocess.run(['./cenam','2',str(m),str(a),str(b),str(c)],capture_output=True,text=True).stdout
            if 'НЕЛЬЗЯ' in o: B[m]=max(B[m],int(re.search(r'B=(\d+)',o)[1])); break
        else: zh.append((a,b,c))
print('не запрещены',zh,'; B по модулям',B); print('со списком ZHIV','совпало' if zh==[t for t in ZHIV if int(sys.argv[1])<=t[2]<=int(sys.argv[2])] else 'НЕ СОВПАЛО')

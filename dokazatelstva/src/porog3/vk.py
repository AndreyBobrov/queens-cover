#!/usr/bin/env python3
# python3 vk.py K HO "m A m A ..." сек_скопления сек_разбора [процессов] [частей]: оба случая (2,4) и (3,3). Журналы zh_K/. Переменные среды: UL, GR (поля), XC, XO (клетки цепочек), VV, HC (80), NP2 (0), BMAX, NAB (приписка к папке), BIN (razbor_b), PROV2=1 (пересчёт)
import sys,os,subprocess,re,time
from concurrent.futures import ThreadPoolExecutor
K,HO,T,ss,so=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3].split(),sys.argv[4],sys.argv[5]; np=int(sys.argv[6]) if len(sys.argv)>6 else 1; ch=int(sys.argv[7]) if len(sys.argv)>7 else 1
here=os.path.dirname(os.path.abspath(__file__)); D=f'{here}/zh_{K}{os.environ.get("NAB","")}'; os.makedirs(D,exist_ok=True); E=os.environ
e0=dict(E,K=str(K),DIJ='0',KRAJ='7',NP2=E.get('NP2','0')); HC,XC,XO,VV=[int(E.get(a,b)) for a,b in (('HC',80),('XC',75),('XO',250),('VV',400))]
par=[(int(T[i]),int(T[i+1])) for i in range(0,len(T),2)]; tab=[z for m,a in par for z in (str(m),str(a),'-1')]; z=[]
for l,s in ((2,4),(3,3)):
    for m,a in par: z.append((f'sk_{l}{s}_{m}',dict(e0,MARG=str(XC+20),XM=str(XC),VV=str(2*HC),ZAP1='65536',SROK=ss),['skop',str(l),str(s),'0.6',str(m),str(a),'-1',str(HC)],float(ss)))
    for c in range(ch): z.append((f'os_{l}{s}_{c}',dict(e0,MARG=str(XO+20),XM=str(XO),VV=str(VV),HO=str(HO),ZAP1='4096',SROK=so,ZAD='1000000000'),['osn',str(l),str(s),'0.6','3',str(c),str(ch),'0']+tab,float(so)))
def odin(x):
    n,env,a,t=x; t0=time.time(); r=subprocess.run([here+'/'+os.environ.get('BIN','razbor_b')]+a,env=env,capture_output=True,timeout=3*t+60).stdout.replace(b'\0',b'').decode('utf8','replace'); open(f'{D}/{n}.txt','w').write(r)
    sk=re.findall(r'(?:скопление m=\d+ \[[^:]*|основной): ([^;]*); вершин (\d+)',r); ok=len(sk)==(2 if n[0]=='s' else 1) and all(q[0] in('ЗАКРЫТО','ЗАКРЫТА ТОЛЬКО ВЗЯТАЯ ЧАСТЬ ЗАДАЧ') for q in sk) and 'ОШИБКА' not in r
    nz=re.findall(r'задача \d+ (\{[^}]*\}): НЕТ',r); return n,ok,sum(int(q[1]) for q in sk),time.time()-t0,nz
t0=time.time(); pl=[]
with ThreadPoolExecutor(np) as P:
    for n,ok,v,t,nz in P.map(odin,z):
        if not ok: pl.append(n)
        if not ok or t>5 or E.get('VSE'): print(f'{n}: {"закрыто" if ok else "НЕ ЗАКРЫТО"}, вершин {v}, {t:.1f} с',' '.join(nz[:14]),len(nz) if len(nz)>14 else '',flush=True)
print(f'k={K}: '+('ВСЁ ЗАКРЫТО' if not pl else f'не закрыто кусков {len(pl)} из {len(z)}')+f', {time.time()-t0:.0f} с')

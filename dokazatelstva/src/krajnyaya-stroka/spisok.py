# К krajnyaya-stroka.md, теоремы Б и В: все четвёрки 0,a,b,c с c от C1 до C2 при L потерях, модуль 2. python3 spisok.py L C1 C2
import itertools,subprocess,sys,re
L,C1,C2=map(int,sys.argv[1:4]); zap=[]; B=Z=0; rash=0
def obsh(s): return not any(len({y%m for y in s})<=2 for m in range(3,2*max(s)+1))
def cena(s): ne=[y for y in s if y%2]; return max(max(y for y in s if y%2==0),max(ne)-min(ne) if ne else 0)
for c in range(C1,C2+1):
    for a,b in itertools.combinations(range(1,c),2):
        s=(0,a,b,c); o=subprocess.run(['./cena',str(L),str(a),str(b),str(c)],capture_output=True,text=True).stdout; n='НЕЛЬЗЯ' in o
        rash+=obsh(s) and n!=(cena(s)>L)
        if n: zap.append(s[1:]+(() if obsh(s) else ('необщая',))); B=max(B,int(re.search(r'B=(\d+)',o)[1])); Z=max(Z,int(re.search(r'NZ=(\d+)',o)[1]))
print(f'L={L}, c от {C1} до {C2}: запрещено {len(zap)}, B={B}, NZ={Z}, расхождений с формулой леммы 17: {rash}'); print(*zap,sep=' ')

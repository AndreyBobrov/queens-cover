# К krajnyaya-stroka.md, теоремы Б и В третьей программой (нужна собранная model5). python3 spisok5.py L C1 C2 B  (64 четвёрки теоремы Б) или ... V (18 четвёрок теоремы В)
import subprocess,sys,itertools,re
def obsh(a,b,c):
    S=[0,a,b,c]
    for m in range(3,c+1):
        if len({x%m for x in S})<=2: return False
    return True
NE=[(1,4,8),(1,5,8),(3,4,8),(3,7,8),(4,5,8),(4,7,8),(1,5,9),(4,8,9),(3,4,11),(3,7,11),(4,8,11),(7,8,11)]
def cena(a,b,c):
    s=(a,b,c); ch=[x for x in s if x%2==0]; ne=[x for x in s if x%2]
    return max(max(ch,default=0), (max(ne)-min(ne)) if ne else 0)
def run(L,m,t,env=None):
    o=subprocess.run(['./model5',str(L),str(m)]+[str(x) for x in t],capture_output=True,text=True).stdout
    B=[int(x) for x in re.search(r'B razn (\d+) summ (\d+)',o).groups()]; NZ=int(re.search(r'NZ (-?\d+)',o).group(1)); ce=re.search(r'vidov (>?\d+)',o).group(1); return max(B),NZ,ce,o
if __name__=='__main__':
    L=int(sys.argv[1]); c0,c1=int(sys.argv[2]),int(sys.argv[3]); mode=sys.argv[4]
    G=[t for t in itertools.combinations(range(1,12),3) if obsh(*t)]
    if mode=='B':
        H=[t for t in G if t!=(1,2,3)]; print('obshih s c<=11 krome 1,2,3:',len(H),'vsego s neobshimi',len(H)+len(NE)); W=H+NE
        print('tsena po lemme 17 <=2 sredi obshih:',[t for t in G if cena(*t)<=2])
    else: W=[t for t in G if cena(*t)>8]; print('tsena>8:',W,len(W))
    MB=MN=0
    for t in sorted(W,key=lambda t:t[2]):
        if not c0<=t[2]<=c1: continue
        B,NZ,ce,o=run(L,2,t); MB=max(MB,B); MN=max(MN,NZ)
        print(t,'obsh' if t in G else 'NEOB','B',B,'NZ',NZ,'cena',ce,'lemma17',cena(*t) if t in G else '-', '' if ce.startswith('>') else 'NE ZAPRESHCHEN !!!',flush=True)
    print('max B',MB,'max NZ',MN)

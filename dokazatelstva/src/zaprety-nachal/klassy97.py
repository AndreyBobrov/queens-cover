# Рецензент 8. Раздел 5 с наименьшими нужными запасами: g=2: c2=1,c1=2,c0=2; g=3: c1=0,c0=2; g=4: c0=2; g>=5: c0=1 (остальные -1, оба неравенства леммы 37 верны при sigma=4).
# python3 klassy97.py z8   своя программа zapret8 (собрать: zapret8 в текущей папке)
# python3 klassy97.py sv   svob10 рецензента 5 с правкой «проверить все k из списка, а не первое» (собирает сам, файлы кладёт в текущую папку)
import subprocess,os,sys
from math import gcd
S=os.path.dirname(os.path.abspath(__file__)); R=sys.argv[1]
if R=='sv':
    s=open(S+'/svob10.cpp').read(); n=len(s)
    s=s.replace('if(!sem) xs+=" (nuzhna lemma 7+)"; break; }','} else printf("NE ZAKRYT k=%d ",k);').replace('if(zap){ por=k;','if(zap){ if(por<0) por=k;').replace('700,750,800','700,750,800,588,590,595,610,620'); assert len(s)!=n
    open('sv10k.cpp','w').write(s); subprocess.run(['g++','-O3','-march=native','-std=c++17','-w','-I'+S,'-o','sv10k','sv10k.cpp'],check=True)
def z(g,ml,mr,c,t):
    try: o=subprocess.run(['./zapret8' if R=='z8' else './sv10k',str(c),str(c),t],capture_output=True,text=True,timeout=55,env=dict(os.environ,GG=str(g),ML=str(ml),MR=str(mr),BEZ35='7')).stdout
    except subprocess.TimeoutExpired: return 'долго'
    if R=='z8': return 'да' if ' ЗАПРЕЩЕНО' in o else 'сложный узор' if '!!' in o else 'нет'
    return 'да' if 'k >= 587' in o and 'NE ZAKRYT' not in o else 'нет'
ok=0;ost=[]
for b in range(4,25):
    for a in range(2,b):
        g=gcd(a,b)
        if g<2: continue
        nado=[(1,1,1)] if g>=5 else [(1,1,2)] if g==4 else [(1,1,2),(1,0,0)] if g==3 else [(1,1,2),(1,0,2),(0,0,1)]
        r=[z(g,*x,f'{a//g},{b//g}') for x in nado]
        if all(x=='да' for x in r): ok+=1
        else: ost.append((a,b,r))
print('закрыто',ok,'из 97, остались:',*ost,sep='\n  ')

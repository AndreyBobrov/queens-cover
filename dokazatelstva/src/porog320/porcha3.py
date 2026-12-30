# испорченные копии дерева порога 320 001: python3 porcha3.py [зерно] [сколько]
import random,subprocess,sys
seed=int(sys.argv[1]) if len(sys.argv)>1 else 320001; N=int(sys.argv[2]) if len(sys.argv)>2 else 20
random.seed(seed); src=[open(f'derevo_{L}.txt').read().split('\n') for L in range(5)]; rej=0
kinds=['D0+','M3','SH+','D1','DB+','D0-','M3','SH-','D1','DB-']
for it in range(N):
    kd=kinds[it%10]; L=random.choice([1,2,3,4]) if kd=='M3' else (it+it//5)%5; ls=list(src[L])
    if kd=='M3': c=[i for i,x in enumerate(ls) if x.startswith('D0 ') and not x.endswith(' -1')]
    elif kd=='D1': c=[i for i,x in enumerate(ls) if x.startswith('STAGE ')]
    else: c=[i for i,x in enumerate(ls) if kd[:2] in x.split()]
    i=random.choice(c); w=ls[i].split(' '); o=ls[i]
    if kd=='M3': w[-1]=str(int(w[-1])+3); m='M+3'
    elif kd=='D1': dl=random.choice([-3,-2,-1,1,2,3]); dl=dl if int(w[3])+dl>=1 else abs(dl); w[3]=str(int(w[3])+dl); m='D1%+d'%dl
    else:
        p=w.index(kd[:2])+(2 if kd[:2]=='DB' else 1); e=1 if kd[2]=='+' else -1; m='сдвиг%+d'%e
        w[p]=str(int(w[p])+e)
        if int(w[p+1])>=0: w[p+1]=str(int(w[p+1])+e)
    ls[i]=' '.join(w); fn=f'isp_{it}.txt'; open(fn,'w').write('\n'.join(ls))
    r=subprocess.run(['./prov3','80000']+[fn if j==L else f'derevo_{j}.txt' for j in range(5)],capture_output=True,text=True); rej+=r.returncode!=0
    out=r.stdout.split('\n'); why=next((x.split(': ',1)[1] for x in out if 'ОШИБКА' in x),'')
    print(it,'L=%d'%L,'строка',i+1,o.strip()[:34],m,'->','отвергнута' if r.returncode else 'ПРИНЯТА',why or next((x[:28] for x in out if x.startswith(f'L={L} ')),''))
print('отвергнуто',rej,'из',N)

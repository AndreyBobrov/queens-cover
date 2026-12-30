import random,subprocess
random.seed(20261230); src=[open(f'derevo_{L}.txt').read().split('\n') for L in range(5)]; rej=0
for it in range(20):
    L=it%5; ls=list(src[L]); c=[i for i,x in enumerate(ls) if x.split()[:1] in (['D0'],['SH'],['DB'])]; kinds={'D0':[], 'SH':[], 'DB':[]}
    for i in c: kinds[ls[i].split()[0]].append(i)
    kd=['D0','SH','DB'][it%3]; i=random.choice(kinds[kd]); w=ls[i].split(' '); o=ls[i]; p=next(j for j,z in enumerate(w) if z==kd)+(2 if kd=='DB' else 1)
    m=random.choice(['lo+1','hi-1','сдвиг+1','сдвиг-1'])
    if int(w[p+1])<0: m='lo+1'
    if m in('lo+1','сдвиг+1'): w[p]=str(int(w[p])+1)
    if m=='сдвиг-1': w[p]=str(int(w[p])-1)
    if m in('hi-1','сдвиг-1'): w[p+1]=str(int(w[p+1])-1)
    if m=='сдвиг+1': w[p+1]=str(int(w[p+1])+1)
    ls[i]=' '.join(w); fn=f'isp_{it}.txt'; open(fn,'w').write('\n'.join(ls))
    r=subprocess.run(['./prov','100000',fn],capture_output=True,text=True); rej+=r.returncode!=0
    print(it,L,'строка',i+1,o.strip()[:40],m,'->','отвергнута' if r.returncode else 'ПРИНЯТА', next((x.split(': ',1)[1] for x in r.stdout.split('\n') if 'ОШИБКА' in x),''))
print('отвергнуто',rej,'из 20')

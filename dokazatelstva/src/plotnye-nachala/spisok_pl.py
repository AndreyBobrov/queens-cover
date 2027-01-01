# весь список правила краёв из текста: модуль из zapret.py, своя программа moy_pl
import re,subprocess,sys,time
s=open('zapret.py').read(); N=eval(re.search(r"^N=(\{.*?\})\nDOLI",s,re.S|re.M)[1]); t0=time.time(); ploho=[]; vsego=0
for x,v in N.items():
    c=int(x.split(',')[-1]); m=v[0] if isinstance(v,tuple) else v
    if not int(sys.argv[1])<=c<=int(sys.argv[2]): continue
    for l in ((2,3) if isinstance(v,tuple) else (3,)):
        o=subprocess.run(['nice','-n','19','./moy_pl','24',str(m),str(l)]+x.split(','),capture_output=True,text=True).stdout; r=re.search(r'h=(\d): наименьшая цена всех видов >\d -> запрещено с k = (\d+)',o); B=re.search(r'B=(\d+)',o)[1]; vsego+=1
        nado=587 if not isinstance(v,tuple) else v[l-1]; ok=bool(r) and int(r[2])<=nado; 
        if not ok: ploho.append((x,l,o[-120:]))
        print(f'0,{x} l={l} m={m} h={r and r[1]} B={B} k={r and r[2]}{"" if ok else "  НЕТ"}',end=' | ',flush=True)
print(f'\nпроверено {vsego}, не сошлось {len(ploho)} {ploho}, {time.time()-t0:.0f} с')

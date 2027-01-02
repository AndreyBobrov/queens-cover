# Строки 0,a,b с НОД(a,b)=g>1. Столбцы распадаются на g классов; потери l+бока делятся между ними.
# c[режим] наибольший запас потерь, при котором класс закрыт при k=K. Режимы: 00 класс содержит оба крайних столбца, 10 только один, 11 ни одного.
# Запрещено, если при каждом положении a2 сумма (c+1) по классам больше sigma.   python3 obshij_shag.py a b [K]
import subprocess,sys,math,os,re
def zakryt(g,t,lm,sm,ml,mr,K):
    o=subprocess.run(['./svob10',str(lm),str(sm),t],capture_output=True,text=True,env=dict(os.environ,GG=str(g),ML=str(ml),MR=str(mr)),timeout=600).stdout
    m=re.search(r'k >= (-?\d+)',o); return bool(m) and 0<int(m[1])<=K
def reshi(a,b,K=587):
    g=math.gcd(a,b); t=f'{a//g},{b//g}'; r=[]
    for lm,sm in ((2,4),(3,3)):
        c={}
        for md in ((0,0),(1,0),(1,1)):
            q=-1
            while q<sm and zakryt(g,t,min(lm,q+1),q+1,*md,K): q+=1
            c[md]=q
        A=(c[0,0]+1)+(g-1)*(c[1,1]+1); B=2*(c[1,0]+1)+(g-2)*(c[1,1]+1); r.append((A>sm and B>sm,c,A,B))
    return g,t,r
if __name__=='__main__':
    K=int(sys.argv[2]) if len(sys.argv)>2 else 587
    for p in sys.argv[1].split():
        a,b=map(int,p.split(',')); g,t,r=reshi(a,b,K); print(f'0,{a},{b} g={g} k={K}:',' '.join(f"{n}: {'ZAPRESHCHEN' if x[0] else 'net'} c00={x[1][0,0]} c10={x[1][1,0]} c11={x[1][1,1]}" for n,x in zip(('(2,4)','(3,3)'),r)),flush=True)

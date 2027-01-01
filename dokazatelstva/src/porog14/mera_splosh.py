"""Наборы строк НАСТОЯЩИХ накрытий: A и B это 2k+2 числа подряд без любых двух, S и D по 2k+1 числу подряд. Размеры классов у них хорошие, все числа линий законны, а ферзями их не построить только из-за закона параллелограмма.
Значит, без лемм КР и теорем 6, 7 ни один такой набор (и ни одна его часть с настоящими номерами) закрываться НЕ ДОЛЖЕН. python3 mera_splosh.py сколько зерно [дыр] -> строки VID для ./razbor14 nabory. Третье число: сколько пропущенных строк может быть видно в наборе (по умолчанию 2). Две дают sigma = 4, поэтому для случая (3,3) надо брать 1."""
import random,sys
r=random.Random(int(sys.argv[2])); K=9000
for it in range(int(sys.argv[1])):
    vid=r.randrange(5); H=r.choice([30,80,250,1480])
    dy=set(r.sample(range(1,r.choice([4,8,30,H])+1),r.choice([0,1,2,2,2]))); T=[y for y in range(H+1) if y not in dy]; nom={y:i for i,y in enumerate(T)}
    m=r.choice([4,6,8,10,14,20,35]); 
    if vid==0: S=T[:m]                                         # подряд
    elif vid==1: S=[0]+sorted(r.sample(T[1:],min(m,len(T)-1)))    # случайные
    elif vid==2: q=r.choice([1,2,3,4,5,6,7,8,10,12]); b=r.randrange(q); S=[0]+[y for y in T[1:] if y%q==b][:m]   # решётка
    elif vid==3: q=r.choice([2,3,4,6,8]); R_=set(r.sample(range(q),2)); S=[0]+[y for y in T[1:] if y%q in R_][:m]
    else: S=sorted({0}|{y for c in r.sample(T,min(len(T),4)) for y in range(c,c+r.choice([2,4,7])) if y in nom})[:m]
    N=[nom[y] for y in S]
    if r.random()<.3: S,N=S,[n if i==0 else n for i,n in enumerate(N)]
    if len(S)<4 or N[-1]>43: 
        k=[i for i,n in enumerate(N) if n<=43]; S=[S[i] for i in k]; N=[N[i] for i in k]
    if len(S)>=4 and S[-1]-N[-1]<=(int(sys.argv[3]) if len(sys.argv)>3 else 2): print('VID {'+','.join(map(str,S))+'} nom '+' '.join(map(str,N)))

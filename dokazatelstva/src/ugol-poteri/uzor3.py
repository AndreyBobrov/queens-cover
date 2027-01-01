# К ugol-poteri.md, раздел 8: углы наборов линий, где есть решётка с шагом 3, но накрыта она диагоналями поперёк угла. Запуск: python3 uzor3.py N файлы (N первых линий, в тексте 11, то есть N = 10)
import sys, collections
N=int(sys.argv[1]); kol=collections.Counter(); primer={}
for fn in sys.argv[2:]:
    for l in open(fn):
        if '?' in l: continue                              # наборы с неопределёнными линиями пропускаем
        _,A,B,Ds,Ss=l.split()[:5]; n=len(A); E=[i for i in range(n) if A[i]=='.']; F=[i for i in range(n) if B[i]=='.']
        U={i for i,z in enumerate(Ss) if z=='#'}; V={n-1-i for i,z in enumerate(Ds) if z=='#'}
        for fx in (1,-1):
            for fy in (1,-1):                              # отражениями делаем нужный угол левым нижним
                E1=sorted(fx*x for x in E); F1=sorted(fy*y for y in F); a,c=E1[0],F1[0]
                U1,V1=({fx*u for u in U},{fx*v for v in V}) if fx==fy else ({fy*v for v in V},{fy*u for u in U})
                X=[x-a for x in E1]; Y=[y-c for y in F1]; P={u-a-c for u in U1}; W={v-c+a for v in V1}
                assert all(i+j in P or j-i in W for i in X for j in Y)
                M=max(X[N-1],Y[N-1]); S=[i for i in X if i<=M]; T=[j for j in Y if j<=M]; kol[n,'всех']+=1
                if 2*(M+1)-len(S)-len(T)<=6: kol[n,'почти сплошной']+=1; continue
                r=sum((3*j in W)+(-3*j in W) for j in range(1,M//3+1))
                if r>=2*(M//3)-3: kol[n,'кратные 3 накрыты разностями']+=1; continue
                z=(n,'кратные 3 накрыты суммами, сам угол '+('разностью' if 0 in W else 'суммой')); kol[z]+=1
                primer.setdefault(z,(S,T,sorted(i for i in P if 0<=i<2*M),sorted(w for w in W if -M<=w<=M)))
for z in sorted(kol): print(*z,kol[z])
for z,(S,T,P,W) in primer.items(): print('пример',*z,'\n  S',S,'\n  T',T,'\n  P',P,'\n  W',W)

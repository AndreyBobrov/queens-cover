import sys
for fn in sys.argv[1:]:
    L=open(fn).read().split('\n'); 
    for h,s in zip(L,L[1:]):
        p=s.split()
        if len(p)!=4 or not h.startswith('k='): continue
        k=int(h.split()[0][2:]); n=4*k+1
        A,B=[{i-2*k for i,c in enumerate(z) if c=='#'} for z in p[:2]]; U,V=[{i-4*k for i,c in enumerate(z) if c=='#'} for z in p[2:]]
        ok=all(x+y in U or y-x in V for x in A for y in B)
        d=sum(min(len(T-set(range(i,i+2*k)))+len(set(range(i,i+2*k))-T) for i in range(-4*k,2*k+2)) for T in (U,V))
        raz=[max(c)-min(c) for T in (A,B,U,V) for m in (2,3) for c in [[sum(1 for t in T if t%m==r) for r in range(m)]]]
        kus=[sum(1 for t in T if t-1 not in T) for T in (A,B,U,V)]
        print(fn,'k',k,'накрыто',ok,'размеры',len(A),len(B),len(U),len(V),'запас',len(U)+len(V)+2-len(A)-len(B),'отличие',d,'разброс (мод 2, мод 3 по видам)',raz,'сплошных кусков',kus)

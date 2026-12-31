"""ugol.md: теорема и промежуточные утверждения доказательства на всех рисунках угла без потерь и плюсов. python3 ugol_shagi.py глубина"""
import sys
h=int(sys.argv[1]); kol=0; st={}
def ch(n,ok): s=st.setdefault(n,[0,0]); s[0]+=1; s[1]+=not ok
def go(m,p,w,S,T):
    global kol
    if m>h: return konec(p,w,S,T)
    for x in (0,1):
        for a in (0,1):
            for b in (0,1):
                if x and (a or b) or m==0 and a!=b or m==0 and x+a!=1: continue
                p[m]=x; w[m]=a; w[-m]=b; S[m]=x+b; T[m]=x+a
                if all((not T[j] or p[i+j]+w[j-i]==S[i]) and (not S[i] or p[i+j]+w[j-i]==T[j]) for i in range(m+1) for j in range(m+1-i)): go(m+1,p,w,S,T)
def konec(p,w,S,T,s=None):
    s=h+1 if s is None else s
    if s>2*h: return ris(p,w,S,T)
    for x in (0,1):
        p[s]=x
        if all((not T[s-i] or x+w[s-2*i]==S[i]) and (not S[i] or x+w[s-2*i]==T[s-i]) for i in range(max(0,s-h),min(h,s)+1)): konec(p,w,S,T,s+1)
def ris(p,w,S,T):
    global kol
    s1={i for i in range(h+1) if S[i]}; t1={i for i in range(h+1) if T[i]}; P={i for i in range(2*h+1) if p[i]}
    if any(i+d in P for i in P if i<=h for d in (s1|t1) if d): return
    kol+=1
    # h здесь это H=2h из текста: первый шаг верен, когда x+y не больше H
    if len(s1)>1 and len(t1)>1: ch('угол накрыт разностью' if min(s1-{0})+min(t1-{0})<=h else 'X он же, если x+y > H',w[0]==1)
    if all(len([i for i in q if i<=h//2])>=3 for q in (s1,t1)):
        a={i for i in s1 if i<=h//2}; b={i for i in t1 if i<=h//2}; d=min(a-{0}); ch('ТЕОРЕМА',a==b=={d*i for i in range(max(a)//d+1)})
    if not w[0]: return
    ch('S = T',s1==t1); Ph={i for i in P if i<=h}
    if Ph:
        s=min(Ph); ch('s из T',s in t1); ch('(1)',all(w[y-s]==1 for y in t1 if y)); T_={y for y in t1 if 0<y<s}; ch("T' = s-T'",T_=={s-y for y in T_}); ch("T' пусто",not T_); ch('T = {0,s}',t1=={0,s})
    elif len(t1)>1: d=min(t1-{0}); ch('решётка',t1=={d*i for i in range(max(t1)//d+1)})
go(0,{},{},{},{})
print('глубина',h,'рисунков',kol); [print(f'  {n}: случаев {a}, нарушений {b}') for n,(a,b) in st.items()]

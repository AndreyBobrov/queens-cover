"""Why does the four-queen knot fail? For each board: usable quadruples (estimate + lattice test) split by whether a
four-queen knot can realise them. A quadruple s1+s2=2P, s3+s4=-2P gives al=(s1-s2)/2, be=(s4-s3)/2; the knot needs
al,be required differences and P+al+be even. usage: razbor.py n,n,..."""
import os, sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
from nabory import req
from chetverki2 import good
def splits(q):
    a,b,c,d=q
    for s,t in (((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))):
        if (s[0]-s[1])%2==0 and (t[0]-t[1])%2==0:
            P=(s[0]+s[1])//2; yield P,abs(s[0]-s[1])//2,abs(t[0]-t[1])//2
def why(o,q):
    U=set(req(o[0],o[1])); out=[]
    for P,al,be in splits(q):
        r=[]
        if (P+al+be)%2: r.append('parity')
        if al not in U or be not in U or al==be: r.append('diff')
        out.append('+'.join(r) or 'KNOT')
    return 'KNOT' if 'KNOT' in out else (min(out,key=len) if out else 'nosplit')
if __name__=='__main__':
    for n in map(int,sys.argv[1].split(',')):
        tot,F,V=good(n,4,400); c={}
        for (e,o,q),v in zip(F,V):
            if v=='ok': c.setdefault(why(o,q),[]).append((round(e,1),q))
        blocked=sum(v!='ok' for v in V)
        print(n,'k mod 8 =',(n-1)//4%8,'| all',tot,'estimate ok',len(F),'lattice-blocked',blocked,'|',{w:len(x) for w,x in c.items()},'best',{w:x[0] for w,x in c.items()},flush=True)

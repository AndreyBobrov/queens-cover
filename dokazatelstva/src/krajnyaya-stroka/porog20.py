# К krajnyaya-stroka.md, теорема 20: наименьшее k, при котором проходят оба случая и в чистом классе хватает разностей. python3 porog20.py d1 d2
import subprocess,sys
def mm(k,q): return (k-14)/q+6.5*q+7 if q%2==0 else (k-6.5)/q+9*q+2
Q=lambda k,d: k-4.5-(d-1)*mm(k,d)-2
def ok(k,d):
    if 3*(2*d)**2+19>k: return False
    for h,i in ((1,2),(0,3*d+1)):
        nach=3 if h==0 else 0                       # база не раньше места 3 чистого класса
        if Q(k,d)-2<34+8*i+2*h+nach: return False
        if subprocess.run(['./hv20',str(k),str(d),str(h),str(i),str(d-1),str(127 if h else 127+3*d),'40'],capture_output=True).returncode: return False   # 125 и отступ базы: 2 или 3d+2
    return True
for d in range(int(sys.argv[1]),int(sys.argv[2])+1):
    a=587; b=1000
    while not ok(b,d): a=b; b=int(b*1.5)
    while b-a>1:
        c=(a+b)//2
        if ok(c,d): b=c
        else: a=c
    print('d',d,': k >=',b,', n >=',4*b+1,'; Q = %.1f, нужно не меньше %d'%(Q(b,d),34+8*(3*d+1)+5),flush=True)

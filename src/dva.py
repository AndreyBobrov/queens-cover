"""Boards n = 4k+2 from the solved boards 4k+1: one more queen in the new corner covers the new row and column, n/2+1 queens in all, the least possible above 238 (Davies, 2026).
usage: dva.py          checks every such board with proverka2 and prints the list"""
import glob, json, os, re, subprocess
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__))+'/../'
def one(f):
    d=json.load(open(f)); n=d['n']+1; q=[tuple(x) for x in d['queens']]+[(n-1,n-1)]
    o=subprocess.run([H+'build/proverka2',str(n)],input='\n'.join(f'{x} {y}' for x,y in q),capture_output=True,text=True).stdout.strip()
    return n,o.endswith('OK') and o.startswith(f'n={n} ')
if __name__=='__main__':
    F=[f for f in glob.glob(H+'rezultaty/q*.json') if int(re.search(r'q(\d+)_',f)[1])%4==1]
    with ThreadPoolExecutor(4) as ex: R=sorted(ex.map(one,F))
    print('boards 4k+2 checked',len(R),'correct',sum(ok for _,ok in R),'from',R[0][0],'to',R[-1][0]); bad=[n for n,ok in R if not ok]; print('wrong',bad) if bad else None

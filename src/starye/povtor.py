"""Rerun saved finds from their stored seed and parameters; compare queen by queen. usage: povtor.py n..."""
import json, os, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[H,H+'/..']
import poisk, reshatel
os.environ['PROG']='otzhig2'; os.environ['TEMP']='0.6 0.02'
def one(n):
    j=json.load(open(f'{H}/../../rezultaty/q{n}_{(n+1)//2}.json')); k=(n-1)//4; m=j.get('method','symmetric')
    if m.startswith('knot'):
        Q=[tuple(p) for p in j['knot']]; q4=j.get('excess') or [x+y for x,y in Q]
        q,r,_=reshatel.attempt(n,(j['option'],q4,Q,*reshatel.build_instance(k,j['option'],q4,Q)),j['seed'],50)
    elif m=='symmetric':
        L=poisk.job(k,j['labels'],j['seed'],50)[2].split('\n'); r=L[0]
        q=poisk.build(k,[tuple(map(int,l.split())) for l in L[1:] if l.strip()]) if r.startswith('FOUND') else None
    else: return n,m,'found by a random core, not repeated here'
    return n,m,('NOT REPEATED '+r) if q is None else 'same placement' if [list(p) for p in sorted(q)]==j['queens'] else 'DIFFERENT'
if __name__=='__main__':
    with ThreadPoolExecutor(8) as ex: print(*ex.map(one,map(int,sys.argv[1:])),sep='\n')

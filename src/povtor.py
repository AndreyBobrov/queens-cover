"""Rerun saved finds from their stored seed and parameters; compare queen by queen. usage: povtor.py n..."""
import json, os, sys
from concurrent.futures import ThreadPoolExecutor
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H)
from poisk import build, job
os.environ['PROG']='otzhig2'; os.environ['TEMP']='0.6 0.02'
def one(n):
    j=json.load(open(f'{H}/../rezultaty/q{n}_{(n+1)//2}.json')); k=(n-1)//4
    L=job(k,j['labels'],j['seed'],55)[2].split('\n')
    if not L[0].startswith('FOUND'): return n,'NOT REPEATED '+L[0]
    q=sorted(build(k,[tuple(map(int,l.split())) for l in L[1:] if l.strip()]))
    return n,'same placement' if [list(p) for p in q]==j['queens'] else 'DIFFERENT'
with ThreadPoolExecutor(8) as ex: print(*ex.map(one,map(int,sys.argv[1:])),sep='\n')

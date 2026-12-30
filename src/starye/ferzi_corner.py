"""Remove a corner queen with its row and column from even placements; check the odd board directly."""
import json, os, sys
sys.path[:0]=[os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)),"..")]
def dominated(n, qs):
    R={r for _,r in qs}; C={c for c,_ in qs}; D={r-c for c,r in qs}; S={r+c for c,r in qs}
    return all(r in R or c in C or r-c in D or r+c in S for r in range(n) for c in range(n))
root=sys.argv[1]; best={}
for f in sorted(os.listdir(root)):
    p=os.path.join(root,f)
    if not f.endswith('.json') or os.path.getsize(p)>200000: continue
    try: j=json.load(open(p))
    except Exception: continue
    if not isinstance(j,dict) or not j.get('n') or j['n']%2: continue
    pts=next((v for v in j.values() if isinstance(v,list) and v and isinstance(v[0],list) and len(v[0])==2),None)
    if not pts: continue
    n=j['n']; q=[tuple(x) for x in pts]
    for cx,cy in ((0,0),(0,n-1),(n-1,0),(n-1,n-1)):
        if (cx,cy) in q:
            r=[(c-(cx==0),w-(cy==0)) for c,w in q if (c,w)!=(cx,cy)]
            if all(0<=c<n-1 and 0<=w<n-1 for c,w in r) and dominated(n-1,r):
                k=len(set(r)); best[n-1]=min(k,best.get(n-1,9**9))
print({n:(k,k-(n+1)//2) for n,k in sorted(best.items())})

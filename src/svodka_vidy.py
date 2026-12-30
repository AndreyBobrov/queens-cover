"""Writes docs/OTHER_BOARDS.md: which boards besides n = 4k+1 are covered by the least possible number of queens. Counts files, so check them first (src/dve_proverki.sh chetnye/*.json, src/dva.py)."""
import glob, os, re
H=os.path.dirname(os.path.abspath(__file__))+'/../'
num=lambda d:sorted(int(re.search(r'q(\d+)_',f)[1]) for f in glob.glob(H+d+'/q*.json'))
def runs(L,step=4):
    out=[]; i=0
    while i<len(L):
        j=i
        while j+1<len(L) and L[j+1]==L[j]+step: j+=1
        out.append(str(L[i]) if i==j else f'{L[i]}, {L[j]}' if j==i+1 else f'{L[i]}-{L[j]}'); i=j+1
    return ', '.join(out)
if __name__=='__main__':
    R=num('rezultaty'); a=[n for n in R if n%4==1]; c=[n for n in R if n%4==3]; e=[n for n in num('chetnye') if n%4==0]; new=[n for n in c if n>200]; b=[n+1 for n in a]
    t=f"""# Other boards

The search was made for boards n = 4k+1. This page collects what the same programs give for the other three kinds (since 27 December 2026).

| n | Queens | Least possible? | Boards here | Largest |
|---|---|---|---:|---:|
| 4k+1 | (n+1)/2 | yes, Weakley | {len(a)} | {a[-1]} |
| 4k+2 | n/2+1 | yes above 238 | {len(b)} | {b[-1]} |
| 4k | n/2+1 | yes above 238 | {len(e)} | {e[-1]} |
| 4k+3 | (n+1)/2 | yes above 11, Finozhenok and Weakley | {len(c)} | {c[-1]} |

**Half the side is almost never enough.** An even board can be covered by n/2 queens only for n = 2, 4, 6, 10, 12, 18, 30, 130 and 238; this is a theorem of [J. Davies](https://github.com/jasondavies/queen-domination) (2026), who built on [Weakley](https://doi.org/10.37236/10617) and found the placement for 238. We did not check his proof. Our own test of fractional solutions (`src/chetnye.cpp`) agrees for the one-coloured placements: of Weakley's candidates 6, 10, 18, 30, 130 and 238 are possible, 38, 54, 142, 234, 530, 726, 870 and 938 are not. So on the even boards above 238 the numbers here are the exact domination numbers. Davies has the exact values for all even boards up to 240.

**n = 4k+2.** Take a solved board 4k+1 and put one more queen into the new corner: it covers the new row and the new column. Every such board was checked square by square (`src/dva.py`): {runs(b)}.

**n = 4k.** Two constructions, both used by Davies for boards up to 236: reflected pairs with a queen in the centre and two on the edges (`src/chetyre.py`), or reflected pairs and a queen in the corner (`src/ugol.py`). In the first one all paths of pairs are closed, so every solution of the pairs gives queens. Placements in [chetnye](../chetnye), each checked by both programs: {runs(e)}.

**n = 4k+3.** The rarest kind. A placement symmetric about the centre leaves only one diagonal label free, and it exists only if a certain number is a perfect square: up to 1800 this happens for 24 boards, and most of those have no fractional solution (`src/tri.py`). Found here so far (some with less symmetric cores): {runs(new)}.
"""
    open(H+'docs/OTHER_BOARDS.md','w').write(t); print(len(a),len(b),len(e),len(c),new)

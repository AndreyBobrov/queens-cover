"""Symmetric 0-covers and 1-covers of Q_{4k+1}: centre queen plus k half-turn pairs.
0-cover, halved coordinates: u=|d|, v=|s|, u=v (mod 2), magnitudes (u+v)/2, |u-v|/2 hit 1..k twice each.
Uncovered odd-odd squares need d+s odd and |d|+|s|<=2k-1, so with first missing magnitudes
d0,s0 (even), d1,s1 (odd): d0+s1>=2k+1 and d1+s0>=2k+1.
1-cover: u'+v' odd, magnitudes u+v, |u-v| hit 1,3..2k-1 twice; need d0+s0>=2k+2, d1+s1>=2k+2."""
import sys
def req(e0, o1): return [i for i in range(1, max(e0, o1)) if (i % 2 == 0 and i < e0) or (i % 2 and i < o1)]
def sets(k, p):
    N = 2*k+1 if p == 0 else 2*k+2
    target = 4*k*(k+1)*(2*k+1)//6 if p == 0 else k*(4*k*k-1)//3
    top = 2*k if p == 0 else 2*k-1
    out = []
    for d0 in range(2, N, 2):
        for d1 in range(1, N, 2):
            if p == 0: s1, s0 = N-d0, N-d1
            else: s0, s1 = N-d0, N-d1
            if s0 < 2 or s1 < 1: continue
            U, V = req(d0, d1), req(s0, s1)
            a, b = k-len(U), k-len(V)
            if a < 0 or b < 0: continue
            if a < b: continue                      # mirror image swaps the two diagonal families
            R = target-sum(i*i for i in U)-sum(i*i for i in V)
            if R < 0: continue
            m = a+b
            def parity_ok(U2, V2):
                eu = sum(i % 2 == 0 for i in U2); ev = sum(i % 2 == 0 for i in V2)
                return eu == ev if p == 0 else eu == len(V2)-ev
            if m == 1:
                r = int(R**.5+.5)
                if r*r == R and r <= top and parity_ok(U+[r]*a, V+[r]*b): out.append((d0,d1,s0,s1,[r]*a,[r]*b))
            elif m == 2:
                for x in range(0, top+1):
                    y2 = R-x*x
                    if y2 < 0: break
                    y = int(y2**.5+.5)
                    if y*y != y2 or y > top: continue
                    if a != 1 and y < x: continue
                    ex = ([x,y],[]) if a == 2 else ([x],[y])
                    if parity_ok(U+ex[0], V+ex[1]): out.append((d0,d1,s0,s1,*ex))
    return out
if __name__ == '__main__':
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for k in range(lo, hi+1):
        A, B = sets(k, 0), sets(k, 1)
        print(4*k+1, 'type0:', len(A), 'type1:', len(B), A[:3], B[:2])

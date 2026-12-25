"""Check placements on every square of the board. usage: python3 check.py rezultaty/q281_141.json ...
Format: {"n": 281, "queens": [[column, row], ...]}, zero-based."""
import json, sys
bad = 0
for path in sys.argv[1:]:
    j = json.load(open(path)); n = j['n']; q = {tuple(p) for p in j['queens']}
    inside = all(0 <= x < n and 0 <= y < n for x, y in q)
    R = {y for _, y in q}; C = {x for x, _ in q}; D = {y - x for x, y in q}; S = {y + x for x, y in q}
    missed = sum(not (y in R or x in C or y - x in D or y + x in S) for x in range(n) for y in range(n))
    ok = inside and missed == 0 and len(q) == len(j['queens']) == (n + 1) // 2
    bad += not ok
    print(f'n={n} queens={len(q)} target={(n + 1) // 2} uncovered={missed}', 'OK' if ok else 'FAIL')
sys.exit(bool(bad))

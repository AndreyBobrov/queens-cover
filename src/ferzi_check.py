"""Independent check of published queen placements. Reads data only; paths come as arguments."""
import json, os, re, sys

def dominated(n, qs):
    rows = {r for _, r in qs}; cols = {c for c, _ in qs}
    d = {r - c for c, r in qs}; s = {r + c for c, r in qs}
    return all(r in rows or c in cols or r - c in d or r + c in s
               for r in range(n) for c in range(n))

def report(src, n, qs):
    qs = [tuple(q) for q in qs]
    ok = len(set(qs)) == len(qs) and all(0 <= c < n and 0 <= r < n for c, r in qs) and dominated(n, qs)
    return (n, len(qs), ok, src)

out = []
for root in sys.argv[1:]:
    for d, _, fs in os.walk(root):
        for f in fs:
            p = os.path.join(d, f)
            if f.endswith('.json') and os.path.getsize(p) < 200000:
                try: j = json.load(open(p))
                except Exception: continue
                if not isinstance(j, dict): continue
                n = j.get('n') or j.get('board_size') or j.get('order')
                pts = next((v for k, v in j.items() if isinstance(v, list) and v and isinstance(v[0], list)
                            and len(v[0]) == 2 and all(isinstance(t, int) for t in v[0])), None)
                if n and pts: out.append(report(os.path.relpath(p, root), n, pts))
            m = re.match(r'appendix_\d+_q(\d+)_.*\.txt$', f)
            if m:
                n = int(m.group(1)); t = open(p, encoding='utf-8').read()
                g = re.search(r'\$\(r_i\) = ([^$]*)\$ and \$\(c_i\) = (.*)', t, re.S)
                if not g: print('unparsed', f); continue
                a = [int(x) for x in re.findall(r'-?\d+', g.group(1))]
                step = a[1] - a[0]; rows = list(range(a[0], a[-1] + 1, step))
                tail = g.group(2).split('\n\n')[0]
                cols = [int(x) for x in re.findall(r'\$(-?\d+)\$', '$' + tail)]
                h = (n - 1) // 2
                if len(cols) != len(rows): print('length mismatch', f, len(rows), len(cols)); continue
                out.append(report(f, n, [(c + h, r + h) for c, r in zip(cols, rows)]))
out.sort()
odd = {}
bad = [x for x in out if not x[2]]
for n, k, ok, src in out:
    if ok and n % 2: odd[n] = min(k, odd.get(n, 10**9))
print('placements read', len(out), 'failed', len(bad)); [print('  FAIL', b) for b in bad[:15]]
print('odd boards, best verified size minus (n+1)/2:', {n: k - (n + 1) // 2 for n, k in sorted(odd.items())})

#!/usr/bin/env python3
"""Checks the seven deletion patterns (upper bounds) and runs a small brute-force control. Standard library only."""
from itertools import combinations
import re, sys

def order(kind, n):
    return [(r, c) for r in range(n) for c in range(n)] if kind == "Q" else \
           [(r, c) for r in range(n - 1, -1, -1) for c in range(r + 1)]

def pieces(kind, keep):
    d = [(0, 1), (0, -1), (1, 0), (-1, 0)] + ([] if kind == "Q" else [(1, 1), (-1, -1)])
    keep, out = set(keep), []
    while keep:
        st, k = [keep.pop()], 1
        while st:
            r, c = st.pop()
            for a, b in d:
                q = (r + a, c + b)
                if q in keep:
                    keep.remove(q); st.append(q); k += 1
        out.append(k)
    return sorted(out, reverse=True)

def total(kind, n, pattern):
    o = order(kind, n)
    if len(pattern) != len(o) or set(pattern) - set("X-"): sys.exit("bad pattern")
    p = pieces(kind, [q for q, x in zip(o, pattern) if x == "-"])
    return pattern.count("X"), p, pattern.count("X") + (p[0] if p else 0)

def brute(kind, n):
    o, best = order(kind, n), None
    for k in range(len(o) + 1):
        if best is not None and k >= best: break
        for s in combinations(o, k):
            s = set(s); p = pieces(kind, [q for q in o if q not in s])
            t = k + (p[0] if p else 0)
            best = t if best is None or t < best else best
    return best

ok = True
for line in open(__file__.replace("verify.py", "patterns.txt")):
    if line.startswith("#"): continue
    name, claim, pat = line.split()
    d, p, t = total(name[0], int(name[1:]), pat)
    good = t == int(claim); ok &= good
    print(f"{name}: {d} deleted, pieces {p}, total {t}", "ok" if good else "WRONG")
for kind, n, want in [("Q", 2, 3), ("Q", 3, 5), ("Q", 4, 9), ("T", 2, 3), ("T", 3, 4), ("T", 4, 6), ("T", 5, 9)]:
    v = brute(kind, n); ok &= v == want
    print(f"brute force {kind}{n}: {v}", "ok" if v == want else "WRONG")
sys.exit(0 if ok else 1)

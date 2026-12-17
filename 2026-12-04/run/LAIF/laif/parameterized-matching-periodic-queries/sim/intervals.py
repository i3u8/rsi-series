"""Check of the interval formulation: rho = least p-period of P. In residue class s (starts j = s + u*rho),
pattern row r = k mod rho is fresh for columns 0..t_r and has one value d_r from column t_r+1 on.
A text position y fails alignment u in at most two intervals of u, built from
row constants only (no other pattern data). With G(u) = max right end over intervals with left end <= u:
P occurs at s + u*rho  <=>  G(u) < u.   usage: intervals.py trials seed"""
import sys, random
from closure import prev, pper, gen
trials, seed = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); cases = occ = 0
for _ in range(trials):
    T = gen(rng); n = len(T); m = rng.randint(4, min(24, n)); s0 = rng.randrange(n - m + 1)
    P = T[s0:s0 + m] if rng.random() < 0.7 else [rng.randint(0, 2) for _ in range(m)]
    pp, pt = prev(P), prev(T); rho = next((q for q in range(1, m) if pper(P, q)), m); F = {k for k in range(m) if pp[k] == 0}; rows = {}
    for r in range(rho):
        ks = list(range(r, m, rho)); t = max([c for c, k in enumerate(ks) if k in F], default=-1)
        assert all((k in F) == (c <= t) for c, k in enumerate(ks))                     # fresh chains are prefixes
        d = pp[ks[t + 1]] if t + 1 < len(ks) else None
        assert all(pp[k] == d for k in ks[t + 1:])                                      # one value after the chain
        rows[r] = (t, d, len(ks))
    for s in range(rho):
        us = range(0, (n - m - s) // rho + 1) if n - m - s >= 0 else range(0)
        ivs = []
        for y in range(n):
            r = (y - s) % rho; U = (y - s - r) // rho; t, d, C = rows[r]; b = y - pt[y] if pt[y] else -1
            # fresh role: columns 0..t  <=> u in [U-t, U]; fails iff b >= s + u*rho
            if t >= 0: ivs.append((U - t, min(U, (b - s) // rho if b >= s else -1)))
            # value role: columns t+1..C-1 <=> u in [U-C+1, U-t-1]; fails iff prev_T(y) != d
            if t + 1 < C and pt[y] != d: ivs.append((U - C + 1, U - t - 1))
        for u in us:
            j = s + u * rho; G = max([R for L, R in ivs if L <= u and R >= L], default=-10**9)
            match = prev(T[j:j + m]) == pp
            assert match == (G < u), (P, T, s, u, rho); cases += 1; occ += match
print("trials", trials, "alignments checked", cases, "occurrences", occ, "all asserts passed")

"""d = 3, m = 1: exact certificate that removal from row 1 beats removal from row 2 in the sectors
s = (A, B, 0), A > B > 0, A + B <= NMAX (Theorem 3 of the README). Shift invariance: s + (1, 1, 1) leaves
every sector utility unchanged (alpha depends on differences only, and numerator and Schur polynomial both
gain the factor t x1 x2), so these sectors cover every s with s_1 + s_2 - 2 s_3 <= NMAX.
usage: cert_d3_row12.py NMAX   (NMAX = 100 takes about 7 minutes on one core)"""
import sys
from cert_all import numerator, to_cone

NMAX = int(sys.argv[1])
tot = bad = 0
for n in range(3, NMAX + 1):
    for B in range(1, n):
        A = n - B
        if A <= B:
            continue
        s = (A, B, 0); tot += 1
        N1 = numerator(s, (A - 1, B, 0)); N2 = numerator(s, (A, B - 1, 0))
        D = {e: N1.get(e, 0) - N2.get(e, 0) for e in set(N1) | set(N2)}
        C = to_cone(D, 3)
        if min(C.values()) < 0:
            bad += 1; print("negative coefficient", s, flush=True)
        assert C.get((0, n, 0), 0) == 0  # equality at the spectrum (1/2, 1/2, 0)
assert bad == 0
print("sectors", tot, "all certified (A + B <=", NMAX, ")")

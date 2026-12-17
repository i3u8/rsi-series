"""Lower-bound reduction (NOTES.md, Thm Q2): M1 = free on C u A (|A|<=1, A in D), loops D\\A; M2 = free.
Checks: M1 is a matroid (exchange axiom), r = |C| + |A|, and every independence query of M1 is
a constant or a single bit x_e of the hidden indicator (so T queries give a T-query OR algorithm)."""
import itertools
def check(c, m):
    C = list(range(c)); D = list(range(c, c + m)); n = c + m
    for a in [None] + D:
        A = set() if a is None else {a}
        ind = lambda S: set(S) <= set(C) | A
        fam = [frozenset(S) for k in range(n + 1) for S in itertools.combinations(range(n), k) if ind(S)]
        fs = set(fam)
        for X in fam:          # exchange axiom
            for Y in fam:
                if len(Y) > len(X):
                    assert any((X | {y}) in fs for y in Y - X)
        assert max(len(X) for X in fam) == c + len(A)
        x = {e: int(e in A) for e in D}
        for k in range(n + 1):
            for S in itertools.combinations(range(n), k):
                SD = [e for e in S if e in D]
                pred = 1 if not SD else (x[SD[0]] if len(SD) == 1 else 0)
                assert int(ind(S)) == pred
for c in range(0, 3):
    for m in range(1, 5):
        check(c, m)
print("LB reduction OK")

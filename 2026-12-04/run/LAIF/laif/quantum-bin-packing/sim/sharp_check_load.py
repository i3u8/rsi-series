"""Brute-force check of the coloured four-piece identity (Theorem 5 of README.md, writable QRAM) for the
load-assignment model without side dimensions (heterogeneous bins, item sizes per bin, forbidden pairs).
For a colouring R and allowed (red, blue) count pairs D, with F_R = {S : (|S & R|, |S \\ R|) in D}:
  sigma_X = min over A subset X (|A| = a, |A & R| = rA, A in F_R) of Ext_{X\\A}(dp_F(A))      forward
  tau_Y   = min over C subset Y (|C| = c) of Ext'_C(dp'(Y\\C))                                  backward (bins reversed)
  V(R)    = [some X (|X| = a+b, |X & R| = rX) has merge_ok(sigma_X, tau_Y)]
Asserts: V(R) implies that all items fit (soundness), and V(R) holds whenever R satisfies the colouring conditions
for the bin-by-bin order of a fixed feasible assignment (completeness)."""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_load import Inst, reach, mins, seg_union, merge_ok, assign_states

def ext(I, st, i):                                     # deterministic next fit with skips; None = +infinity
    j, l, _ = st
    if j > 0 and I.s[i][j] is not None and l + I.s[i][j] <= I.C[j]: return (j, l + I.s[i][j], ())
    nxt = [j2 for j2 in range(j + 1, I.K + 1) if I.alone(i, j2)]
    return (nxt[0], I.s[i][nxt[0]], ()) if nxt else None

def restricted_dp(I, fam_ok, n):
    d = {(): I.start()}
    for r in range(1, n + 1):
        for X in itertools.combinations(range(n), r):
            if not fam_ok(X): continue
            c = [ext(I, d[P], i) for i in X for P in [tuple(x for x in X if x != i)] if d.get(P) is not None]
            c = [v for v in c if v is not None]
            d[X] = min(c) if c else None
    return d

def one(S): return min(S) if S else None               # e = 0: frontiers are single points

def V(I, Ir, R, D, a, b, c, rX, rA):
    n = I.n; red = lambda S: sum(1 for i in S if i in R)
    fam_ok = lambda S: (red(S), len(S) - red(S)) in D
    dF = restricted_dp(I, fam_ok, n)
    tab = lambda J: (lambda Z, j: mins(reach(J, Z, J.full(j))))
    for X in itertools.combinations(range(n), a + b):
        if red(X) != rX: continue
        sig = None
        for A in itertools.combinations(X, a):
            if red(A) != rA or dF.get(A) is None: continue
            v = one(mins(seg_union(I, [i for i in X if i not in A], dF[A], tab(I))))
            if v is not None and (sig is None or v < sig): sig = v
        if sig is None: continue
        Y = [i for i in range(n) if i not in X]; tau = None
        for Cs in itertools.combinations(Y, c):
            base = one(mins(reach(Ir, [i for i in Y if i not in Cs], Ir.start())))
            if base is None: continue
            v = one(mins(seg_union(Ir, list(Cs), base, tab(Ir))))
            if v is not None and (tau is None or v < tau): tau = v
        if tau is not None and merge_ok(I, sig, tau): return True
    return False

def feasible_assignment(I, rng):
    sols = []
    for sig in itertools.product(range(1, I.K + 1), repeat=I.n):
        ok = all(I.s[i][j] is not None for i, j in enumerate(sig))
        if ok and all(sum(I.s[i][j] for i in range(I.n) if sig[i] == j) <= I.C[j] for j in range(1, I.K + 1)):
            sols.append(sig)
    return rng.choice(sols) if sols else None

def instance(rng):
    n = rng.randint(4, 7); K = rng.randint(1, 4)
    if rng.random() < .5:                              # uniform machines
        v = [rng.randint(1, 3) for _ in range(K)]; T = rng.randint(3, 12); C = [0] + [T * x for x in v]
        base = [rng.randint(1, 8) for _ in range(n)]; s = [[None] + [base[i]] * K for i in range(n)]
    else:                                              # unrelated machines with forbidden pairs
        C = [0] + [rng.randint(3, 14) for _ in range(K)]
        s = [[None] + [rng.randint(1, 9) if rng.random() < .85 else None for _ in range(K)] for _ in range(n)]
    return Inst(n, K, C, [()] * (K + 1), s, [[()] * (K + 1) for _ in range(n)])

def run(trials, seed):
    rng = random.Random(seed); tot = hits = 0
    while tot < trials:
        I = instance(rng); Ir = I.reversed(); n = I.n
        sig = feasible_assignment(I, rng); feas = sig is not None
        a = rng.randint(1, n - 2); b = rng.randint(0, n - a - 1); c = rng.randint(0, n - a - b - 1)
        if feas:
            order = [i for j in range(1, I.K + 1) for i in rng.sample([i for i in range(n) if sig[i] == j],
                                                                       sum(1 for x in sig if x == j))]
            A_star, X_star = order[:a], order[:a + b]
        for _ in range(5):
            R = set(rng.sample(range(n), rng.randint(0, n)))
            D = {(i, j) for i in range(n + 1) for j in range(n + 1) if rng.random() < .7}
            if rng.random() < .3: D = {(i, j) for i in range(n + 1) for j in range(n + 1)}
            if feas and rng.random() < .8:
                rX = sum(1 for i in X_star if i in R); rA = sum(1 for i in A_star if i in R)
            else: rX = rng.randint(0, a + b); rA = rng.randint(0, a)
            v = V(I, Ir, R, D, a, b, c, rX, rA)
            assert not v or feas, "soundness"
            if feas:
                pre = [(sum(1 for i in A_star[:t] if i in R), t - sum(1 for i in A_star[:t] if i in R)) for t in range(1, a + 1)]
                good = (sum(1 for i in X_star if i in R) == rX and sum(1 for i in A_star if i in R) == rA
                        and all(q in D for q in pre))
                if good: assert v, "completeness"; hits += 1
            tot += 1
    return tot, hits

if __name__ == "__main__":
    t, h = run(int(sys.argv[1]) if len(sys.argv) > 1 else 400, 7)
    print(f"ok: {t} (instance, colouring) pairs, uniform and unrelated machines: soundness on all, "
          f"completeness on {h} good colourings")

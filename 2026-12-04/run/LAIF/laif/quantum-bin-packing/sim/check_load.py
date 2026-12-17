"""Brute-force checks of Lemmas 7 to 11 of README.md (section "Related problems") on small random instances.

Model (README.md, "The load model"): bins 1..K in a fixed order, bin j has main capacity C_j and side capacities
cs_j (a vector, e side dimensions, e = 0 allowed); item i has main size s[i][j] >= 1 or None (not allowed in bin j)
and side sizes t[i][j] >= 0 in bin j. A state is (j, l, u): highest opened bin j, its main load l and side load u.
Bin 0 has capacity 0 (start state (0, 0, 0)). One step with item i: join bin j if it fits, or open any later bin
j' > j that holds i alone. p <= q (domination) iff j_p < j_q, or j_p = j_q and l_p <= l_q and u_p <= u_q.

Checked:
  7(b)  Reach(X) = {(max bin, its main load, its side load) over feasible assignments of X}
  8(a,b) the minimal elements of Reach(X) all have the same bin; for e = 0 there is one, equal to the lexicographic
        minimum over the orders of X of next fit with skips
  8(c)  min Reach(X from st) = min of the union over |Y| = p and q in min Reach(Y from st) of Reach(X \\ Y from q)
  9     Reach(W from (j,l,u)) = union over F fitting bin j of Reach(W \\ F from (j, C_j, cs_j)), or the joined
        state when F = W (exact sets and frontiers)
  10    all items fit  <=>  some S of size k has forward and backward frontier points that merge (every k)
  ALG   the whole level chain of Theorems 4 and 7 with exhaustive minima and the threshold representation of
        Lemma 11
"""
import itertools, random, sys

class Inst:
    def __init__(s_, n, K, C, cs, s, t):
        s_.n, s_.K, s_.C, s_.cs, s_.s, s_.t = n, K, C, cs, s, t       # C[0] = 0, cs[0] = zeros
        s_.e = len(cs[0])
    def start(s_): return (0, 0, (0,) * s_.e)
    def full(s_, j): return (j, s_.C[j], s_.cs[j])
    def alone(s_, i, j):
        z = s_.s[i][j]
        return z is not None and z <= s_.C[j] and all(a <= b for a, b in zip(s_.t[i][j], s_.cs[j]))
    def step(s_, st, i):
        j, l, u = st; out = set()
        if j > 0 and s_.s[i][j] is not None:
            u2 = tuple(a + b for a, b in zip(u, s_.t[i][j]))
            if l + s_.s[i][j] <= s_.C[j] and all(a <= b for a, b in zip(u2, s_.cs[j])): out.add((j, l + s_.s[i][j], u2))
        for j2 in range(j + 1, s_.K + 1):
            if s_.alone(i, j2): out.add((j2, s_.s[i][j2], s_.t[i][j2]))
        return out
    def reversed(s_):
        K = s_.K; perm = [0] + list(range(K, 0, -1))                    # new bin r = old bin K + 1 - r
        return Inst(s_.n, K, [s_.C[p] for p in perm], [s_.cs[p] for p in perm],
                    [[row[p] for p in perm] for row in s_.s], [[row[p] for p in perm] for row in s_.t])

def reach(I, W, st):
    W = list(W); k = len(W); R = [None] * (1 << k); R[0] = {st}
    for m in range(1, 1 << k):
        acc = set()
        for b in range(k):
            if m >> b & 1:
                for q in R[m & ~(1 << b)]: acc |= I.step(q, W[b])
        R[m] = acc
    return R[-1]

def assign_states(I, X):
    X = list(X)
    if not X: return {I.start()}
    out = set()
    for sig in itertools.product(range(1, I.K + 1), repeat=len(X)):
        load = [0] * (I.K + 1); side = [[0] * I.e for _ in range(I.K + 1)]; ok = True
        for i, j in zip(X, sig):
            if I.s[i][j] is None: ok = False; break
            load[j] += I.s[i][j]; side[j] = [a + b for a, b in zip(side[j], I.t[i][j])]
        if not ok: continue
        if any(load[j] > I.C[j] or any(a > b for a, b in zip(side[j], I.cs[j])) for j in range(1, I.K + 1)): continue
        m = max(sig); out.add((m, load[m], tuple(side[m])))
    return out

def dom(p, q): return p[0] < q[0] or (p[0] == q[0] and p[1] <= q[1] and all(a <= b for a, b in zip(p[2], q[2])))
def mins(S): return {p for p in S if not any(q != p and dom(q, p) for q in S)}

def nf_lexmin(I, X):
    """e = 0: lexmin over orders of X of deterministic next fit with skips (join if it fits, else the first later
    bin that holds the item alone; None if there is none)."""
    best = None
    for order in itertools.permutations(X):
        j, l = 0, 0; ok = True
        for i in order:
            if j > 0 and I.s[i][j] is not None and l + I.s[i][j] <= I.C[j]: l += I.s[i][j]; continue
            nxt = [j2 for j2 in range(j + 1, I.K + 1) if I.alone(i, j2)]
            if not nxt: ok = False; break
            j, l = nxt[0], I.s[i][nxt[0]]
        if ok and (best is None or (j, l) < best): best = (j, l)
    return best

def seg_union(I, W, p, Zfront):
    """Lemma 9 right-hand side; Zfront(Z, j) gives (the minimal elements of) Reach(Z from (j, C_j, cs_j))."""
    j, l, u = p; W = list(W); out = set()
    for r in range(len(W) + 1):
        for F in itertools.combinations(W, r):
            if F:
                if j == 0 or any(I.s[i][j] is None for i in F): continue
                lf = l + sum(I.s[i][j] for i in F)
                uf = tuple(a + sum(I.t[i][j][d] for i in F) for d, a in enumerate(u))
                if lf > I.C[j] or any(a > b for a, b in zip(uf, I.cs[j])): continue
            else: lf, uf = l, u
            Z = [i for i in W if i not in F]
            if Z: out |= Zfront(tuple(Z), j)
            else: out.add((j, lf, uf))
    return out

def merge_ok(I, p, q):
    jq = I.K + 1 - q[0]                                                 # forward index of the backward point
    if p[0] < jq: return True
    if p[0] > jq: return False
    j = p[0]
    return p[1] + q[1] <= I.C[j] and all(a + b <= c for a, b, c in zip(p[2], q[2], I.cs[j]))

def thresholds(I):
    return list(itertools.product(*[range(I.cs_max[d] + 1) for d in range(I.e)])) if I.e else [()]

def rep(I, Fset):
    """threshold representation used by the quantum algorithm: for each side threshold c the least main load among
    the frontier points with side load <= c, as the pseudo-state (j, l, c)."""
    out = set()
    for c in thresholds(I):
        cand = [p for p in Fset if all(a <= b for a, b in zip(p[2], c))]
        if cand: m = min(cand, key=lambda p: (p[0], p[1])); out.add((m[0], m[1], c))
    return out

def algorithm(I, Ir, levels):
    """Level chain with exhaustive minima. Table: frontiers of all |Z| <= levels[0] from every start bin, forward and
    backward. Returns True iff the merge at floor(n/2) finds a pair (decision: do all items fit)."""
    n = I.n; a = levels[0]; memo = {}
    def table(J, Z, j): return rep(J, mins(reach(J, Z, J.full(j) if j else J.start())))
    def seg(J, W, p):                                                   # L4 with table lookups, then rep
        return rep(J, mins(seg_union(J, W, p, lambda Z, j: table(J, Z, j))))
    def front(J, X):
        key = (id(J), X)
        if key in memo: return memo[key]
        if len(X) <= a: v = table(J, X, 0)
        else:
            kp = max(L for L in levels if L < len(X)); assert len(X) - kp <= a
            acc = set()
            for Y in itertools.combinations(X, kp):
                W = tuple(i for i in X if i not in Y)
                for q in front(J, Y): acc |= seg(J, W, q)
            v = rep(J, mins(acc))
        memo[key] = v; return v
    U = tuple(range(n)); h = n // 2
    for S in itertools.combinations(U, h):
        T = tuple(i for i in U if i not in S)
        if any(merge_ok(I, p, q) for p in front(I, S) for q in front(Ir, T)): return True
    return False

def instance(rng):
    n = rng.randint(1, 6); K = rng.randint(1, 4); e = rng.choice([0, 0, 1, 1, 2]) if n <= 5 else rng.choice([0, 1])
    mode = rng.random()
    C = [0] + [rng.choice([0, 1, 2, 3, 5, 8, 12, rng.randint(1, 20)]) for _ in range(K)]
    base = [rng.randint(1, 8) for _ in range(n)]
    if mode < .25: C = [0] + [C[1]] * K; s = [[None] + [base[i]] * K for i in range(n)]        # identical bins
    elif mode < .45:                                                                              # uniform machines
        v = [rng.randint(1, 3) for _ in range(K)]; T = rng.randint(2, 12); C = [0] + [T * x for x in v]
        s = [[None] + [base[i]] * K for i in range(n)]
    elif mode < .55: s = [[None] + [base[i] if rng.random() < .7 else None for _ in range(K)] for i in range(n)]
    else: s = [[None] + [rng.randint(1, 9) if rng.random() < .85 else None for _ in range(K)] for i in range(n)]
    cs = [(0,) * e] + [tuple(rng.randint(0, 3) for _ in range(e)) for _ in range(K)]
    card = rng.random() < .4
    t = [[(0,) * e] + [tuple(1 if card else rng.randint(0, 2) for _ in range(e)) for _ in range(K)] for _ in range(n)]
    I = Inst(n, K, C, cs, s, t); I.cs_max = [max(c[d] for c in cs) for d in range(e)]
    return I

def run(trials, seed):
    rng = random.Random(seed); nalg = 0; nfeas = 0
    for _ in range(trials):
        I = instance(rng); Ir = I.reversed(); Ir.cs_max = I.cs_max; n = I.n; U = list(range(n))
        R = {}
        for r in range(n + 1):
            for X in itertools.combinations(U, r):
                R[X] = reach(I, X, I.start())
                assert R[X] == assign_states(I, X), "Lemma 7(b)"
                M = mins(R[X])
                assert len({p[0] for p in M}) <= 1, "Lemma 8(a)"
                if I.e == 0:
                    v = nf_lexmin(I, X) if X else (0, 0)
                    assert (v is None and not M) or (M == {(v[0], v[1], ())}), ("Lemma 8(b)", v, M)
        feas = bool(R[tuple(U)]); nfeas += feas
        for _ in range(3):                                                   # L3 and L4 from random start states
            X = [i for i in U if rng.random() < .8]
            pool = [st for Xs in R.values() for st in Xs] or [I.start()]
            st = rng.choice(pool + [I.start()])
            lhs = mins(reach(I, X, st)); pY = rng.randint(0, len(X))
            rhs = set()
            for Y in itertools.combinations(X, pY):
                W = [i for i in X if i not in Y]
                for q in mins(reach(I, Y, st)): rhs |= reach(I, W, q)
            assert lhs == mins(rhs), "Lemma 8(c)"
            full = reach(I, X, st)
            assert full == seg_union(I, X, st, lambda Z, j: reach(I, Z, I.full(j))), "Lemma 9 exact"
            assert lhs == mins(seg_union(I, X, st, lambda Z, j: mins(reach(I, Z, I.full(j))))), "Lemma 9 frontier"
        for k in range(n + 1):                                               # L5 at every split size
            got = False
            for S in itertools.combinations(U, k):
                T = [i for i in U if i not in S]
                FS = mins(R[S]); FT = mins(reach(Ir, T, Ir.start()))
                if any(merge_ok(I, p, q) for p in FS for q in FT): got = True; break
            assert got == feas, ("Lemma 10", k)
        if n >= 4:                                                           # whole algorithm, random schedule
            h = n // 2; a = rng.randint(max(1, (h + 1) // 2), h)
            levels = sorted(set([a, h, n - h] + [L for L in range(a + 1, h) if rng.random() < .5]))
            if all(levels[i + 1] - levels[i] <= a for i in range(len(levels) - 1)):
                assert algorithm(I, Ir, levels) == feas, "ALG"; nalg += 1
    return nalg, nfeas

if __name__ == "__main__":
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    na, nf = run(trials, int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    print(f"ok: {trials} instances (n <= 6, K <= 4, 0..2 side dimensions; identical, uniform, restricted and "
          f"unrelated bins; {nf} feasible): Lemmas 7 to 10 hold; whole level chain on {na} instances")

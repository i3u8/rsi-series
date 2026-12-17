"""Theorem 3: ted <= 1 in the pointer model (labelled Euler string plus matching-bracket
pointers). Classical simulation of the quantum algorithm: every step is an lcp/lcs, a run
extension, an interval-agreement check (each O~(sqrt n) quantum by Grover with exponential
search) or a binary search over a bracket run (O(log n) pointer queries). Asserted against
the brute-force deletion and relabel criterion."""
import random, sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from euler_lb import partners

# brackets are tuples (kind, label), kind in '()'
def euler(tree):            # tree = (label, [children])
    out = []
    def rec(t):
        out.append(('(', t[0])); [rec(c) for c in t[1]]; out.append((')', t[0]))
    for t in tree: rec(t)
    return out

def lcp(A, B, sa=0, sb=0):  # quantum: exponential search + Grover
    r = 0
    while sa + r < len(A) and sb + r < len(B) and A[sa + r] == B[sb + r]: r += 1
    return r

def match(X):
    return partners(''.join(c[0] for c in X))

def ted_le1(X, Y):
    """returns 0, 1 or None (ted >= 2)"""
    if len(X) == len(Y):
        mis = [r for r in range(len(X)) if X[r] != Y[r]][:3]      # Grover, up to 3 marked
        if not mis: return 0
        if len(mis) != 2: return None
        o, c = mis; M = match(X)
        ok = X[o][0] == '(' and M[o] == c and Y[o][0] == '(' and Y[c][0] == ')' \
             and Y[o][1] == Y[c][1]
        return 1 if ok else None
    if len(X) < len(Y): X, Y = Y, X
    if len(X) != len(Y) + 2: return None
    N = len(X); M = match(X)
    i = lcp(X, Y); s = lcp(X[::-1], Y[::-1]); cL = N - 1 - s      # o <= i, c >= cL
    g = lambda r: r + 1 < N and r < len(Y) and X[r + 1] == Y[r]   # shift-1 agreement
    # (1) a deleted leaf o, o+1 with o in [cL-1, i]: Grover search for '()' with equal labels
    for o in range(max(0, cL - 1), min(i, N - 2) + 1):
        if X[o][0] == '(' and M[o] == o + 1: return 1
    # (2) c >= o+2: [o, c-1) lies in one maximal g-run R = [r1, r2) with r1 <= i, r2 >= cL-1;
    #     at most two such runs, each through i-1, i, cL-2 or cL-1 (found by exponential search)
    runs = set()
    for r in (i - 1, i, cL - 2, cL - 1):
        if 0 <= r and g(r):
            a = r
            while a - 1 >= 0 and g(a - 1): a -= 1
            b = r
            while g(b): b += 1
            runs.add((a, b))
    for r1, r2 in runs:
        lo, hi = r1, min(i, r2 - 1)
        if lo > hi or X[lo][0] != '(': continue
        # X is constant on [lo, hi]: partners strictly decrease, so the feasible o form an interval
        ok = lambda o: max(cL, o + 2) <= M[o] <= r2 + 1
        A, B = lo, hi                       # first o with M[o] <= r2+1
        while A < B:
            mid = (A + B) // 2
            if M[mid] <= r2 + 1: B = mid
            else: A = mid + 1
        if ok(A): return 1
    return None

def brute(X, Y):
    if X == Y: return 0
    if len(X) < len(Y): X, Y = Y, X
    M = match(X)
    if len(X) == len(Y) + 2:
        return 1 if any(X[:o] + X[o+1:M[o]] + X[M[o]+1:] == Y for o in range(len(X)) if X[o][0] == '(') else None
    if len(X) == len(Y):
        for o in range(len(X)):
            if X[o][0] == '(':
                c = M[o]
                for l in 'ab':
                    Z = list(X); Z[o] = ('(', l); Z[c] = (')', l)
                    if Z == Y: return 1
    return None

def rand_forest(n, labels):
    nodes = [(random.choice(labels), []) for _ in range(n)]
    roots = []
    for v in range(n):
        p = random.randrange(-1, v) if random.random() < 0.85 else -1
        (roots if p < 0 else nodes[p][1]).append(nodes[v])
    return roots

def random_edit(X):
    X = list(X); M = match(X); kind = random.random()
    opens = [o for o in range(len(X)) if X[o][0] == '(']
    if kind < 0.33 and opens:
        o = random.choice(opens); c = M[o]; return X[:o] + X[o+1:c] + X[c+1:]
    if kind < 0.66 and opens:
        o = random.choice(opens); c = M[o]; l = random.choice('ab')
        X[o] = ('(', l); X[c] = (')', l); return X
    # insertion of a node over a balanced run of siblings
    P = match(X); pos = random.randrange(len(X) + 1); l = random.choice('ab')
    end = pos
    while end < len(X) and X[end][0] == '(' and random.random() < 0.6: end = P[end] + 1
    return X[:pos] + [('(', l)] + X[pos:end] + [(')', l)] + X[end:]

random.seed(3); stats = {}
for it in range(20000):
    n = random.randint(1, 12); labels = random.choice(['a', 'ab'])
    X = euler(rand_forest(n, labels)); Y = X
    for _ in range(random.choice([0, 1, 1, 2])): Y = random_edit(Y)
    if random.random() < 0.3: X, Y = Y, X
    got, ref = ted_le1(X, Y), brute(X, Y)
    assert got == ref, (X, Y, got, ref)
    stats[ref] = stats.get(ref, 0) + 1
# stress: long runs and period-2 regions
def special(m):
    kind = random.randrange(4)
    if kind == 0: return [('a', [])] * m                       # leaves ()()()
    if kind == 1:
        t = ('a', [])
        for _ in range(m): t = ('a', [t])
        return [t]                                             # path ((( )))
    if kind == 2: return [('a', [('a', [])] * m)] * 2
    t = ('a', [('a', [])]);  
    for _ in range(m): t = ('a', [t, ('a', [])])
    return [t]
for it in range(6000):
    X = euler(special(random.randint(1, 9))); Y = X
    for _ in range(random.choice([1, 1, 2])): Y = random_edit(Y)
    if random.random() < 0.5: X, Y = Y, X
    got, ref = ted_le1(X, Y), brute(X, Y)
    assert got == ref, (X, Y, got, ref)
    stats[ref] = stats.get(ref, 0) + 1
print('ok', stats)

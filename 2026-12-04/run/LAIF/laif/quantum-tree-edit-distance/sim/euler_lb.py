"""Theorem 1 instances: in the bracket-string query model, deciding ted(F,G) <= 1 encodes
the promise problem |b| = t versus |b| = t+1 (Omega(m) quantum queries).
Checks: validity, ted = 1 versus ted >= 2 (by the deletion criterion and by
Zhang-Shasha for small m), and that every position of X, Y depends on <= 1 bit."""
import itertools, random, sys
sys.setrecursionlimit(10000)

def partners(X):
    st, P = [], {}
    for i, c in enumerate(X):
        if c == '(':
            st.append(i)
        else:
            if not st: return None
            j = st.pop(); P[j] = i; P[i] = j
    return P if not st else None

U, V = '(()', '())'
def mirror(S): return ''.join({'(': ')', ')': '('}[c] for c in reversed(S))
def build(bits):
    m = len(bits); t = m // 2
    S = ''.join('((' if b else '()' for b in bits) + ')' * (2 * t)
    pre = '(' + U * m + S + V * m
    X = pre + ')' + U * m + mirror(S) + V * m
    q = len(pre)
    Y = X[1:q] + X[q + 1:]
    return X, Y, q

def is_one_deletion(X, Y):      # ted <= 1 when |X| = |Y| + 2 iff G = F - u for a node u
    P = partners(X)
    return any(X[:o] + X[o + 1:P[o]] + X[P[o] + 1:] == Y for o in range(len(X)) if X[o] == '(')

# Zhang-Shasha, unit costs, single label (unlabelled trees); forests under a common virtual root
def zs(X, Y):
    def tree(s):
        s = '(' + s + ')'; P = partners(s)
        post, lml, idx = [], [], {}
        def rec(o):
            first = None; c = o + 1
            while c < P[o]:
                f = rec(c); first = f if first is None else first; c = P[c] + 1
            me = len(post); post.append(o); idx[o] = me
            lml.append(first if first is not None else me)
            return lml[me]
        rec(0); return lml
    l1, l2 = tree(X), tree(Y); n1, n2 = len(l1), len(l2)
    kr = lambda l: sorted({max(i for i in range(len(l)) if l[i] == v) for v in set(l)})
    TD = [[0] * n2 for _ in range(n1)]
    for i in kr(l1):
        for j in kr(l2):
            a, b = l1[i], l2[j]
            FD = [[0] * (j - b + 2) for _ in range(i - a + 2)]
            for x in range(1, i - a + 2): FD[x][0] = x
            for y in range(1, j - b + 2): FD[0][y] = y
            for x in range(1, i - a + 2):
                for y in range(1, j - b + 2):
                    ii, jj = a + x - 1, b + y - 1
                    if l1[ii] == a and l2[jj] == b:
                        FD[x][y] = min(FD[x-1][y] + 1, FD[x][y-1] + 1, FD[x-1][y-1])
                        TD[ii][jj] = FD[x][y]
                    else:
                        FD[x][y] = min(FD[x-1][y] + 1, FD[x][y-1] + 1,
                                       FD[l1[ii]-a][l2[jj]-b] + TD[ii][jj])
    return TD[n1 - 1][n2 - 1]

def check(bits, use_zs):
    m = len(bits); t = m // 2; w = sum(bits)
    X, Y, q = build(bits)
    assert partners(X) is not None and partners(Y) is not None
    one = is_one_deletion(X, Y)
    assert one == (w == t), (bits, one)
    if use_zs:
        d = zs(X, Y)
        assert (d == 1) if w == t else (d >= 2), (bits, d)
        return d
    return None

if __name__ == '__main__':
    # exhaustive for small m, Zhang-Shasha up to m = 4
    dvals = {}
    for m in range(2, 11):
        t = m // 2
        for bits in itertools.product([0, 1], repeat=m):
            if sum(bits) in (t, t + 1):
                d = check(list(bits), m <= 4)
                if d is not None: dvals.setdefault(sum(bits) - t, set()).add(d)
    # random larger m
    random.seed(7)
    for _ in range(200):
        m = random.randint(11, 60); t = m // 2; w = random.choice([t, t + 1])
        bits = [1] * w + [0] * (m - w); random.shuffle(bits); check(bits, False)
    # each position of X and Y depends on at most one bit (lengths are fixed)
    for m in range(2, 9):
        t = m // 2; base = [1] * t + [0] * (m - t)
        X0, Y0, _ = build(base)
        for i in range(m):
            b = base[:]; b[i] ^= 1
            X1, Y1, _ = build(b)
            assert len(X1) == len(X0) and len(Y1) == len(Y0)
            assert sum(x != y for x, y in zip(X0, X1)) <= 4 and sum(x != y for x, y in zip(Y0, Y1)) <= 4
    print('ok; Zhang-Shasha ted values by w - t:', dvals)

    # single-tree version: wrap both forests in a common root
    for m in range(2, 9):
        t = m // 2
        for bits in itertools.product([0, 1], repeat=m):
            if sum(bits) in (t, t + 1):
                X, Y, _ = build(list(bits)); X, Y = '(' + X + ')', '(' + Y + ')'
                assert is_one_deletion(X, Y) == (sum(bits) == t)
                if m <= 3: assert (zs(X, Y) == 1) == (sum(bits) == t)
    print('ok; single-tree version')

    # every threshold k >= 1: k-1 extra root leaves in F, then ted = k versus ted >= k+1
    for m in range(2, 4):
        t = m // 2
        for k in range(1, 4):
            for bits in itertools.product([0, 1], repeat=m):
                if sum(bits) in (t, t + 1):
                    X, Y, _ = build(list(bits)); d = zs(X + '()' * (k - 1), Y)
                    assert d == k if sum(bits) == t else d >= k + 1, (bits, k, d)
    print('ok; thresholds k = 1..3')

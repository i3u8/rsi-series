# Computer-assisted certificate: phi_k := sup over k units u_1>=...>=u_k>=0, sum 1, of
#   Phi(u) = min over grouping trees T (leaves = single units) of cost_T(u),
#   cost_T(node) = 1/2 * sum_i s_i log2(s/s_i) + max_i cost_T(child_i),  s = sum_i s_i,
# satisfies phi_k <= LOG2C for k = 2..7.
# Method: branch and bound over boxes in (u_1..u_{k-1}); u_k = 1 - sum. cost_T is coordinatewise
# nondecreasing on [0,inf)^k (each term x log2((x+r)/x) is nondecreasing in x and in r, sums and max keep
# this), so for any box, cost_T(hi) bounds cost_T on the box, with hi a valid coordinatewise upper bound of
# every feasible point. A box is accepted when one tree gives cost_T(hi) <= LOG2C - MARGIN, else it is split.
# Floating point: a tree with <= 7 leaves needs < 60 operations, each with relative error <= 2^-52 and logs
# within a few ulp, so the evaluation error is far below MARGIN = 1e-9. Boxes with slack below 1e-5 are
# re-checked in mpmath interval arithmetic.
import math, sys, time
from mpmath import iv
MAIN = __name__ == "__main__"
LOG2C = math.log2(float(sys.argv[1])) if MAIN and len(sys.argv) > 1 else math.log2(1.95)
KMAX = int(sys.argv[2]) if MAIN and len(sys.argv) > 2 else 7
MARGIN = 1e-9
C0 = 0.5*(-(0.4*math.log2(0.4)+0.6*math.log2(0.6))) + 0.3*math.log2(3)

def setparts(items):
    if not items: yield []; return
    f, rest = items[0], items[1:]
    for p in setparts(rest):
        for i in range(len(p)): yield p[:i]+[[f]+p[i]]+p[i+1:]
        yield [[f]]+p

def xl(x, s):  # x*log2(s/x), 0 at x = 0
    return x*math.log2(s/x) if x > 0 else 0.0

def cost(tree, u):
    if isinstance(tree, int): return 0.0, u[tree]
    cs, ss = zip(*(cost(t, u) for t in tree)); s = sum(ss)
    return 0.5*sum(xl(x, s) for x in ss) + max(cs), s

def icost(tree, u):  # interval version, u = list of iv.mpf
    if isinstance(tree, int): return iv.mpf(0), u[tree]
    cs, ss = zip(*(icost(t, u) for t in tree)); s = sum(ss)
    h = sum((x*iv.log(s/x)/iv.log(2) if x.a > 0 else iv.mpf(0)) for x in ss)/2
    m = cs[0]
    for c in cs[1:]: m = iv.mpf([max(m.a, c.a), max(m.b, c.b)])
    return h + m, s

PARTS = {}
def opt_tree(u):
    """optimal tree at a point (heuristic choice of the tree; validity is checked separately)."""
    k = len(u); best = {}
    for mask in sorted(range(1, 1 << k), key=lambda m: bin(m).count('1')):
        idx = [i for i in range(k) if mask >> i & 1]
        if len(idx) == 1: best[mask] = (0.0, idx[0]); continue
        if len(idx) not in PARTS:
            PARTS[len(idx)] = [p for p in setparts(list(range(len(idx)))) if len(p) >= 2]
        s = sum(u[i] for i in idx); b = (1e18, None)
        for p in PARTS[len(idx)]:
            gs = [sum(1 << idx[j] for j in g) for g in p]
            sz = [sum(u[i] for i in range(k) if g >> i & 1) for g in gs]
            h = 0.5*sum(xl(x, s) for x in sz)
            if h >= b[0]: continue
            v = h + max(best[g][0] for g in gs)
            if v < b[0]: b = (v, [best[g][1] for g in gs])
        best[mask] = b
    return best[(1 << k)-1]

def tighten(lo, hi, k):
    """lo, hi for u_1..u_{k-1}; return full upper corner and lower corner over feasible points, or None."""
    lo = lo[:]; hi = hi[:]
    for _ in range(3):
        for j in range(1, k-1): hi[j] = min(hi[j], hi[j-1])
        for j in range(k-3, -1, -1): lo[j] = max(lo[j], lo[j+1])
        lk, hk = max(0.0, 1-sum(hi)), min(hi[-1], 1-sum(lo))
        if lk > hk + 1e-15 or any(l > h + 1e-15 for l, h in zip(lo, hi)): return None
        S = sum(lo)+lk
        for j in range(k-1):
            hi[j] = min(hi[j], 1/(j+1), 1-(S-lo[j]))
            lo[j] = max(lo[j], 1-(sum(hi)-hi[j])-hk)
        if any(l > h + 1e-15 for l, h in zip(lo, hi)): return None
    lk, hk = max(0.0, 1-sum(hi)), min(hi[-1], 1-sum(lo))
    if lk > hk + 1e-15: return None
    return lo+[lk], hi+[hk]

def certify(k):
    t0 = time.time()
    stack = [([1/k]+[0.0]*(k-2), [1.0]+[1/(j+1) for j in range(1, k-1)], None)]
    acc = 0; ivchk = 0; worst_slack = 1.0; minw = 1.0
    while stack:
        lo, hi, tree = stack.pop()
        r = tighten(lo, hi, k)
        if r is None: continue
        L, Hc = r
        ok = False; inherited = tree is not None
        for attempt in ((0, 1) if inherited else (1,)):
            if attempt == 1:
                mid = [(a+b)/2 for a, b in zip(L, Hc)]; s = sum(mid); mid = [x/s for x in mid]
                tree = opt_tree(mid)[1]
            v = cost(tree, Hc)[0]
            if v <= LOG2C - MARGIN:
                ok = True; break
        if ok:
            slack = LOG2C - v
            if slack < 1e-5:  # interval re-check
                iu = [iv.mpf(x) for x in Hc]; iv_v = icost(tree, iu)[0]
                assert iv_v.b <= LOG2C, (Hc, tree, iv_v); ivchk += 1
            worst_slack = min(worst_slack, slack); acc += 1; continue
        j = max(range(k-1), key=lambda i: hi[i]-lo[i]); w = hi[j]-lo[j]
        assert w > 1e-7, ("no certificate", k, L, Hc, v)
        minw = min(minw, w/2); m = (lo[j]+hi[j])/2
        a = hi[:]; a[j] = m; b = lo[:]; b[j] = m
        stack.append((lo, a, tree)); stack.append((b, hi, tree))
    print("k=%d: %d boxes accepted, %d interval re-checks, min slack %.2e, min width %.2e, %.0fs"
          % (k, acc, ivchk, worst_slack, minw, time.time()-t0), flush=True)
    return acc

if __name__ == "__main__":
    # sanity: the bound is tight at five equal units, and the tree minimum there equals C0
    assert abs(opt_tree([0.2]*5)[0] - C0) < 1e-12 and C0 < LOG2C
    assert abs(opt_tree([1/3]*3)[0] - 0.5*math.log2(3)) < 1e-12
    print("certifying phi_k <= %.6f (c = %.4f) for k = 2..%d; tight value %.6f (c* = %.6f)"
          % (LOG2C, 2**LOG2C, KMAX, C0, 2**C0), flush=True)
    tot = sum(certify(k) for k in range(2, KMAX+1))
    print("CERTIFIED: phi_k <= log2(%.4f) for all k <= %d (%d boxes)" % (2**LOG2C, KMAX, tot))

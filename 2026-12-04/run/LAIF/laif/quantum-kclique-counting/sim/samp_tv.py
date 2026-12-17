"""Exact amplitude model of the quantum k-clique sampler (Theorem 5): distribution of the accepted clique.

Main chain (README Lemma 6 with the amplifier of Lemma 7 at every node, modelled by its cap stage): at an ordered
t-clique T the base draws u uniformly from Gamma(least-degree vertex of T) and runs the child if (T, u) is a clique;
its success p_T is amplified exactly, g(T) = c sin^2(N asin sqrt(p_T)), N the least odd integer >= sqrt(A_T),
coin c = A_T / N^2, A_T = d(T) tau'_{t+1} / tau'_t, tau'_t = 8 k! tauU_t / eta. Amplification rescales the whole good
part uniformly, so a path to the ordered k-clique o is accepted with probability
(1/n) prod_T (g(T)/p_T)/d(T) * P_leaf(o).
Leaf test (Is-Assigned): o is accepted iff it is the first ordering of its clique whose prefixes are all active.
Activity of a prefix I under one threshold x (Lemma 11): g_c(I) in [lo, hi] from the chain from I (arb_ia_check.Chain),
active iff g_c(I) <= x, and sociable prefixes are inactive (N2, which Lemma 11(b) gives at the
thresholds of [2]; the script scales them down so that all classes occur); a fuzzy prefix (|g_c - x| <= eps' x) answers Active with probability 1/2, independently in each
leaf test; inside one leaf test each distinct prefix is queried once.
Checks, for every family, k in {3, 4}, scaled thresholds, and 40 thresholds x:
  - every clique: w_C := Pr[C] / unit <= 1 (unit = (1/n) tau'_k / tau'_1), so no clique is over-sampled;
  - good cliques (no fuzzy prefix, assigned): w_C >= 1 - eps1, asserted eps1 <= k * eta;
  - TV(accepted clique, uniform over all k-cliques) <= eps1 + (#cliques that are not good)/C;
  - the mean TV over x and its bound are printed.
Run: .conda/bin/python -I samp_tv.py   (1 core, about a minute)
"""
import itertools, math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arb_ia_check import Chain, costly_star
from arb_moments import hub_family, grid_diag, apollonian, sociable, rand_degenerate


def run(name, G, k, s, eta, epsp, rng, nx_draws=40):
    R = 16 * math.factorial(k)
    ch = Chain(G, k, s, R, eta, 10)
    if ch.C == 0: return None
    n = len(ch.adj)
    xlo = {i: 4 * (eta / 64) / R for i in range(1, k)}
    xhi = {i: (eta / 64) / (4 * math.factorial(k - i)) for i in range(1, k)}
    gI = {}
    for i in range(1, k):
        for c in ch.cl[i]:
            for I in itertools.permutations(c):
                hi, lo, _, _ = ch.node(I)
                gI[I] = lo + ((hash(I) % 1000) / 1000.0) * (hi - lo)
    tp = {t: 8 * math.factorial(k) * ch.tU[t] / eta for t in range(1, k)}
    tp[k] = 1.0
    unit = tp[k] / (n * tp[1])
    perms = {c: list(itertools.permutations(c)) for c in ch.cl[k]}
    tvs, bounds, worst_e1, worst_bad = [], [], 0.0, 0.0
    for _ in range(nx_draws):
        uu = rng.random()
        x = {i: xlo[i] * (xhi[i] / xlo[i]) ** uu for i in range(1, k)}
        def state(I):            # 1 active, 0 inactive, None fuzzy
            if ch.soc(I): return 0   # (N2): Lemma 11(b) at the thresholds of [2]; enforced here, where they are scaled down
            xv = x[len(I)]
            if abs(gI[I] - xv) <= epsp * xv: return None
            return 1 if gI[I] <= xv else 0
        Pleaf, good = {}, {}
        for c, ords in perms.items():
            prefs = {o[:t] for o in ords for t in range(1, k)}
            st = {I: state(I) for I in prefs}
            fz = [I for I in prefs if st[I] is None]
            assert len(fz) <= 16, (name, len(fz))
            dist = {o: 0.0 for o in ords}
            for bits in itertools.product((0, 1), repeat=len(fz)):
                act = dict(st); act.update(zip(fz, bits))
                for o in ords:
                    if all(act[o[:t]] for t in range(1, k)):
                        dist[o] += 0.5 ** len(fz); break
            Pleaf.update(dist)
            good[c] = (not fz) and any(v > 0.5 for v in dist.values())
        memo = {}
        def g(T):                # (success of the amplified node T, its base success p_T)
            if T in memo: return memo[T]
            t = len(T)
            if t == k:
                r = (Pleaf[T], Pleaf[T]); memo[T] = r; return r
            pv = min(T, key=lambda y: (ch.deg[y], y)); d = ch.deg[pv]
            p = sum(g(T + (u,))[0] for u in ch.adj[pv]
                    if u not in T and all(u in ch.adj[y] for y in T)) / d
            A = d * tp[t + 1] / tp[t]
            if A <= 1: out = A * p
            else:
                N = 1
                while N * N < A: N += 2
                out = (A / N ** 2) * math.sin(N * math.asin(math.sqrt(p))) ** 2
            assert out <= A * p * (1 + 1e-12) + 1e-300     # sin^2(N th) <= N^2 sin^2 th
            r = (out, p); memo[T] = r; return r
        PrC = {c: 0.0 for c in ch.cl[k]}
        def walk(T, wgt):        # wgt = (1/n) prod over proper prefixes of (scale/d)
            t = len(T)
            if t == k:
                PrC[tuple(sorted(T))] += wgt * Pleaf[T]; return
            out, p = g(T)
            if p == 0: return
            pv = min(T, key=lambda y: (ch.deg[y], y)); d = ch.deg[pv]
            for u in ch.adj[pv]:
                if u not in T and all(u in ch.adj[y] for y in T): walk(T + (u,), wgt * (out / p) / d)
        for v in range(n): walk((v,), 1.0 / n)
        w = {c: PrC[c] / unit for c in PrC}
        assert max(w.values()) <= 1 + 1e-9, (name, max(w.values()))
        e1 = max([1 - w[c] for c in w if good[c]], default=0.0)
        nbad = sum(1 for c in w if not good[c])
        W = sum(w.values())
        if W == 0: continue
        tv = 0.5 * sum(abs(w[c] / W - 1 / ch.C) for c in w)
        assert tv <= e1 + nbad / ch.C + 1e-9, (name, tv, e1, nbad / ch.C)
        tvs.append(tv); bounds.append(e1 + nbad / ch.C)
        worst_e1 = max(worst_e1, e1); worst_bad = max(worst_bad, nbad / ch.C)
    if not tvs: return None
    return sum(tvs) / len(tvs), sum(bounds) / len(bounds), worst_e1, worst_bad


def main():
    rng = random.Random(4)
    eta, epsp = 0.02, 0.02
    fams = [("grid+diag 9x9", lambda k: grid_diag(9)), ("apollonian 120", lambda k: apollonian(120, random.Random(1))),
            ("sociable L=10", lambda k: sociable(10, k - 1)), ("rand-degen 150", lambda k: rand_degenerate(150, 3, 0.7, random.Random(2))),
            ("hub a=4 c=4", lambda k: hub_family(4, 4, 3)), ("grid+costly star", lambda k: costly_star(k))]
    we1 = 0.0
    for k in (3, 4):
        for name, f in fams:
            for s in (2.0, 5.0, 50.0):
                r = run(name, f(k), k, s, eta, epsp, rng)
                if r is None: continue
                mtv, mb, e1, bad = r
                we1 = max(we1, e1)
                print(f"{name:18s} k={k} s={s:5}: mean TV {mtv:.4f}  mean bound {mb:.4f}  "
                      f"max eps1 {e1:.4f}  max non-good fraction {bad:.4f}")
    assert we1 <= 3 * eta, we1
    print(f"max eps1 over all runs = {we1:.4f} (<= k eta = {3 * eta} at k = 3, {4 * eta} at k = 4)")
    print("all samp_tv checks passed")


if __name__ == "__main__":
    main()

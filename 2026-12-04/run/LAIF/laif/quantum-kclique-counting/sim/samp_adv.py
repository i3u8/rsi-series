"""Theorem 5 (README): stress test of the sampling chain of sim/samp_tv.py.
Same exact amplitude model as samp_tv.py (graphs and chain from arb_ia_check.py and arb_moments.py), with:
  (1) fuzzy prefixes that answer Active with a chosen probability (mode 'lo' 1e-3, 'hi' 0.999, 'rand' U[0,1]);
  (2) a schedule mixture at every node: N in {N0, N0+2, N0+4} with probabilities (0.5, 0.3, 0.2) and coin A/N^2,
      so the node factor is E_sigma[c sin^2(N th)]/p (Lemma 7(a),(c) per schedule);
  (3) asserts, per threshold draw: w_K <= 1; TV <= e1 + nbad/C; and the lower bound
      W >= (1 - e1all) * #sure, where a clique is sure if one ordering has all prefixes deterministically Active.
Not tested here: the staged calibration of Lemma 7 (sim/amp_linvtaa.py), the top level, the count step and the cost.
Thresholds are scaled down, and sociable prefixes are forced inactive, as (N2) gives at the real thresholds.
Run: nice -n 15 perl -e 'alarm 600; exec @ARGV' python -I sim/samp_adv.py
"""
import itertools, math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from arb_ia_check import Chain, costly_star
from arb_moments import hub_family, grid_diag, apollonian, sociable, rand_degenerate


def run(name, G, k, s, eta, epsp, rng, mode, nx_draws=15):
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
    qI = {I: (1e-3 if mode == 'lo' else 0.999 if mode == 'hi' else rng.random()) for I in gI}
    out = []
    for _ in range(nx_draws):
        uu = rng.random()
        x = {i: xlo[i] * (xhi[i] / xlo[i]) ** uu for i in range(1, k)}
        def state(I):
            if ch.soc(I): return 0
            xv = x[len(I)]
            if abs(gI[I] - xv) <= epsp * xv: return None
            return 1 if gI[I] <= xv else 0
        Pleaf, good, sure = {}, {}, {}
        for c, ords in perms.items():
            prefs = {o[:t] for o in ords for t in range(1, k)}
            st = {I: state(I) for I in prefs}
            fz = [I for I in prefs if st[I] is None]
            if len(fz) > 14: return None
            dist = {o: 0.0 for o in ords}
            for bits in itertools.product((0, 1), repeat=len(fz)):
                pr = 1.0
                for I, b in zip(fz, bits): pr *= qI[I] if b else 1 - qI[I]
                act = dict(st); act.update(zip(fz, bits))
                for o in ords:
                    if all(act[o[:t]] for t in range(1, k)):
                        dist[o] += pr; break
            Pleaf.update(dist)
            good[c] = (not fz) and any(v > 0.5 for v in dist.values())
            sure[c] = any(all(st[o[:t]] == 1 for t in range(1, k)) for o in ords)
        memo = {}
        def g(T):
            if T in memo: return memo[T]
            t = len(T)
            if t == k:
                r = (Pleaf[T], Pleaf[T]); memo[T] = r; return r
            pv = min(T, key=lambda y: (ch.deg[y], y)); d = ch.deg[pv]
            p = sum(g(T + (u,))[0] for u in ch.adj[pv]
                    if u not in T and all(u in ch.adj[y] for y in T)) / d
            A = d * tp[t + 1] / tp[t]
            if A <= 1: o_ = A * p
            else:
                N0 = 1
                while N0 * N0 < A: N0 += 2
                o_ = sum(w * (A / N ** 2) * math.sin(N * math.asin(math.sqrt(p))) ** 2
                         for N, w in ((N0, .5), (N0 + 2, .3), (N0 + 4, .2)))
            assert o_ <= A * p * (1 + 1e-12) + 1e-300
            r = (o_, p); memo[T] = r; return r
        PrC = {c: 0.0 for c in ch.cl[k]}
        def walk(T, wgt):
            t = len(T)
            if t == k:
                PrC[tuple(sorted(T))] += wgt * Pleaf[T]; return
            o_, p = g(T)
            if p == 0: return
            pv = min(T, key=lambda y: (ch.deg[y], y)); d = ch.deg[pv]
            for u in ch.adj[pv]:
                if u not in T and all(u in ch.adj[y] for y in T): walk(T + (u,), wgt * (o_ / p) / d)
        for v in range(n): walk((v,), 1.0 / n)
        w = {c: PrC[c] / unit for c in PrC}
        assert max(w.values()) <= 1 + 1e-9, (name, max(w.values()))
        tot = {c: sum(Pleaf[o] for o in perms[c]) for c in perms}
        assert max(tot.values()) <= 1 + 1e-12
        e1 = max([1 - w[c] for c in w if good[c]], default=0.0)
        e1all = max([1 - w[c] / tot[c] for c in w if tot[c] > 0], default=0.0)
        nbad = sum(1 for c in w if not good[c])
        nsure = sum(1 for c in w if sure[c])
        W = sum(w.values())
        assert W >= (1 - e1all) * nsure * (1 - 1e-9), (name, W, nsure)
        if W == 0: continue
        tv = 0.5 * sum(abs(w[c] / W - 1 / ch.C) for c in w)
        assert tv <= e1 + nbad / ch.C + 1e-9, (name, tv, e1, nbad / ch.C)
        out.append((tv, e1, e1all, nbad / ch.C, 1 - nsure / ch.C))
    return out


def main():
    rng = random.Random(7)
    eta, epsp = 0.02, 0.02
    fams = [("grid+diag 9x9", lambda k: grid_diag(9)), ("apollonian 120", lambda k: apollonian(120, random.Random(1))),
            ("sociable L=10", lambda k: sociable(10, k - 1)), ("rand-degen 150", lambda k: rand_degenerate(150, 3, 0.7, random.Random(2))),
            ("hub a=4 c=4", lambda k: hub_family(4, 4, 3)), ("grid+costly star", lambda k: costly_star(k))]
    worst = [0.0] * 5
    for k in (3, 4):
        for name, f in fams:
            for s in (5.0, 50.0):
                for mode in ('lo', 'hi', 'rand'):
                    r = run(name, f(k), k, s, eta, epsp, rng, mode)
                    if not r: continue
                    mx = [max(z[i] for z in r) for i in range(5)]
                    worst = [max(a, b) for a, b in zip(worst, mx)]
                    print(f"{name:18s} k={k} s={s:4} {mode:4s}: max TV {mx[0]:.4f} e1 {mx[1]:.5f} e1all {mx[2]:.5f} "
                          f"nonGood {mx[3]:.3f} nonSure {mx[4]:.3f}")
    print("worst (TV, e1, e1all, nonGood, nonSure):", [round(v, 5) for v in worst])
    print("all samp_adv checks passed")


if __name__ == "__main__":
    main()

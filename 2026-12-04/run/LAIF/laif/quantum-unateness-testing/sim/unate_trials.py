"""Trial loop of the Õ(n^{3/4}) one-sided unateness tester (AE-Search with a fixed set S)
on the address-gadget family of Theorem 2, with extra monotone noise variables.

What this demonstrates, and what it does not: it runs the classical trial loop on one family and
shows (a) that the trial outputs are verified edges, so on unate instances no pair is ever a
violation (this holds by construction), (b) that the many noise edges never complete a pair,
(c) birthday behaviour of the first violating pair for a fixed S, and (d) the loss of persistence
when S is too large. It does not test the completeness analysis of the tester on worst-case
inputs, the walk of Lemma T, or the N^{2/3} scaling of the quantum algorithm.

Variables: u (a address bits), y (mc colour bits), z (k noise bits).
  f = 1 if |u| > a/2;  0 if |u| < a/2;
  for |u| = a/2:  1 if |z| > k/2 + w;  0 if |z| < k/2 - w;  else y[h(u)] xor o(u).
u- and z-variables are monotone by construction; y_c is unate iff all regions u with h(u) = c
carry the same orientation bit o(u).

YES: h is 2-to-1 and each colour has one orientation (unate, many same-orientation collisions).
NO : h is 2-to-1 and each colour has two opposite orientations (far from unate).

Checks (asserts):
  1. YES: no pair of trial outputs is ever an edge violation (one-sided error).
  2. NO : every reported pair is a verified violation, always along a y-variable; outputs on
     u/z variables (noise) never take part in a pair.
  3. NO : for each fixed S, the number of trials until the first violating pair is compared with
     the Poisson median sqrt(ln 2 / sum_c p_{c+} p_{c-}) (rates from a separate long run on the
     same S); the median ratio lies in [0.5, 2] for |S| <= 256. For |S| = 512 the set holds about
     2.4 address variables, persistence fails and AE-Search almost never returns a y-edge: the
     reason why the tester keeps |S| <= sqrt(n)/log n.
Run: nice -n 15 env OMP_NUM_THREADS=1 python -I unate_trials.py
"""
import math
import sys
from itertools import combinations

import numpy as np

SEED = 20261202


class Gadget:
    def __init__(self, a, mc, k, w, yes, rng):
        self.a, self.mc, self.k, self.w = a, mc, k, w
        self.n = a + mc + k
        mids = [c for c in combinations(range(a), a // 2)]
        self.m = len(mids)
        assert self.m == 2 * mc, "h is 2-to-1 onto the colours"
        self.rank = {}
        for r, c in enumerate(mids):
            self.rank[sum(1 << i for i in c)] = r
        perm = rng.permutation(self.m)
        self.h = np.empty(self.m, dtype=np.int64)
        self.o = np.empty(self.m, dtype=np.int64)
        for c in range(mc):
            r1, r2 = perm[2 * c], perm[2 * c + 1]
            self.h[r1] = self.h[r2] = c
            if yes:
                self.o[r1] = self.o[r2] = rng.integers(2)
            else:
                self.o[r1], self.o[r2] = 0, 1
        self.pow2 = (1 << np.arange(a)).astype(np.int64)
        self.queries = 0

    def f(self, X):
        """X: (B, n) uint8 array; returns (B,) uint8."""
        X = np.atleast_2d(X)
        self.queries += X.shape[0]
        a, mc, k, w = self.a, self.mc, self.k, self.w
        wu = X[:, :a].sum(1)
        out = (wu > a // 2).astype(np.uint8)
        mid = np.nonzero(wu == a // 2)[0]
        if len(mid):
            wz = X[mid, a + mc:].sum(1) if k else np.full(len(mid), 0)
            hi = wz > k / 2 + w
            lo = wz < k / 2 - w
            if k == 0:
                hi[:] = False
                lo[:] = False
            val = hi.astype(np.uint8)
            band = np.nonzero(~hi & ~lo)[0]
            for j in band:
                row = mid[j]
                r = self.rank[int(X[row, :a].astype(np.int64) @ self.pow2)]
                val[j] = X[row, a + self.h[r]] ^ self.o[r]
            out[mid] = val
        return out

    def block(self, i):
        return "u" if i < self.a else ("y" if i < self.a + self.mc else "z")


def ae_search(g, x, S, rng):
    """AE-Search(x, S) as in the O~(n^{3/4}) tester: returns (i, monotone) or None."""
    b = g.f(x)[0]
    if len(S) == 2:
        i = rng.choice(S)
        x2 = x.copy()
        x2[i] ^= 1
        return (i, bool(x[i] == b)) if g.f(x2)[0] != b else None
    L = int(math.ceil(4 * math.log2(g.n)))
    Ts = [rng.choice(S, len(S) // 2, replace=False) for _ in range(L)]
    X = np.repeat(x[None, :], L, 0)
    for l, T in enumerate(Ts):
        X[l, T] ^= 1
    diff = g.f(X) != b
    if not diff.any():
        return None
    C = None
    for l in np.nonzero(diff)[0]:
        C = set(Ts[l].tolist()) if C is None else C & set(Ts[l].tolist())
    if len(C) != 1:
        return None
    i = C.pop()
    x2 = x.copy()
    x2[i] ^= 1
    if g.f(x2)[0] == b:
        return None
    return (i, bool(x[i] == b))  # monotone iff x_i == f(x)


def verify_edge(g, x, i):
    x2 = x.copy()
    x2[i] ^= 1
    fx, fx2 = g.f(x)[0], g.f(x2)[0]
    assert fx != fx2, "output is not a bichromatic edge"
    return bool(x[i] == fx)


def run_loop(g, S, nmax, rng, record=None):
    """Independent trials AE-Search(x, S), x uniform. Returns index of the first trial that
    completes a violating pair (relation R: same variable, opposite orientation), or None."""
    seen = {}
    for t in range(nmax):
        x = rng.integers(0, 2, g.n, dtype=np.uint8)
        res = ae_search(g, x, S, rng)
        if res is None:
            continue
        i, mono = res
        assert verify_edge(g, x, i) == mono
        if record is not None:
            record.append((i, mono))
        if i in seen and (not mono) in seen[i]:
            xo = seen[i][not mono]
            assert verify_edge(g, xo, i) == (not mono)
            assert g.block(i) == "y", "violation along a monotone (noise) variable"
            return t + 1
        seen.setdefault(i, {})[mono] = x
    return None


def main():
    rng = np.random.default_rng(SEED)
    a, mc, k = 10, 126, 2000
    w = 0.5 * math.sqrt(k)
    runs, nmax = 16, 6000
    print(f"n = {a + mc + k}, regions m = {2 * mc}, colours = {mc}, noise k = {k}")
    for s in (128, 256, 512):
        # YES: one-sided error
        gy = Gadget(a, mc, k, w, True, rng)
        for _ in range(6):
            S = rng.choice(gy.n, s, replace=False)
            assert run_loop(gy, S, nmax, rng) is None, "false rejection on a unate function"
        # NO: estimate per-colour rates on fixed S from a long run, then measure the first-pair time
        gn = Gadget(a, mc, k, w, False, rng)
        ratios, ny, nnoise, ntr, kS = [], 0, 0, 0, []
        for _ in range(runs):
            S = rng.choice(gn.n, s, replace=False)
            rec = []
            run_loop_count(gn, S, 4 * nmax, rng, rec)
            ntr += 4 * nmax
            cnt = {}
            for i, mono in rec:
                cnt[(i, mono)] = cnt.get((i, mono), 0) + 1
                if gn.block(i) == "y":
                    ny += 1
                else:
                    nnoise += 1
                    assert not cnt.get((i, not mono), 0), "noise variable with both orientations"
            lam = sum(cnt.get((i, True), 0) * cnt.get((i, False), 0) for (i, mono) in cnt if mono)
            lam /= (4 * nmax) ** 2
            kS.append(sum(1 for i in S if gn.block(i) == "y"))
            if lam == 0:
                continue
            pred = math.sqrt(math.log(2) / lam)
            ft = run_loop(gn, S, nmax, rng)
            ratios.append((ft if ft is not None else float("inf")) / pred)
        med = float(np.median(ratios)) if ratios else float("nan")
        print(f"s={s:4d}  |S∩Y|~{np.mean(kS):5.1f}  u-vars in S~{s * a / gn.n:4.1f}  "
              f"y-edges/trial {ny / ntr:.5f}  noise edges/trial {nnoise / ntr:.5f}  "
              f"runs with a predicted pair {len(ratios)}/{runs}  median(first pair / Poisson "
              f"median) = {med:.2f}  queries/trial {2 + math.ceil(4 * math.log2(gn.n))}")
        if s <= 256:
            assert len(ratios) >= runs // 2
            assert 0.5 <= med <= 2.0, "first-pair time off the birthday prediction"
    print("all asserts passed")


def run_loop_count(g, S, nmax, rng, rec):
    """Long run that records all outputs without stopping (pairs on y-variables are allowed)."""
    for _ in range(nmax):
        x = rng.integers(0, 2, g.n, dtype=np.uint8)
        res = ae_search(g, x, S, rng)
        if res is not None:
            i, mono = res
            assert verify_edge(g, x, i) == mono
            rec.append(res)
    return rec


if __name__ == "__main__":
    sys.exit(main())

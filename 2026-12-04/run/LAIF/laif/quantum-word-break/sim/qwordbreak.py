"""Classical simulation of the quantum Word Break algorithm (NOTES.md, Theorem 1).

Structure of the 2017 jump-query algorithm (length classes [q, 2q), jump-queries at multiples of q),
with each per-position search over at most 2*lam marked trie ancestors done by Grover search.
Grover is simulated by exhaustive search and charged ceil(sqrt(domain)) oracle calls.
Sumsets S + S_B are charged 4q*ceil(log2 4q). Checks: correctness against a plain DP, the domain
bound < 2*lam, maximality of the lam-packing, and the cost against the bound of Theorem 1.
Run: .conda/bin/python -I qwordbreak.py
"""
import math, random


def plain_dp(s, D):
    W = set(D); L = sorted({len(w) for w in D}); n = len(s)
    T = [False] * (n + 1); T[0] = True
    for i in range(1, n + 1):
        T[i] = any(l <= i and T[i - l] and s[i - l:i] in W for l in L)
    return T


class ClassTrie:
    """Trie of the reversed words of D_q, with marks, depths and a maximal lam-packing."""

    def __init__(self, words, lam):
        self.ch, self.par, self.dep, self.mark = [{}], [-1], [0], [False]
        for w in words:
            v = 0
            for c in reversed(w):
                if c not in self.ch[v]:
                    self.ch.append({}); self.par.append(v); self.dep.append(self.dep[v] + 1); self.mark.append(False)
                    self.ch[v][c] = len(self.ch) - 1
                v = self.ch[v][c]
            self.mark[v] = True
        self.lam = lam
        self.inB = [-1] * len(self.ch)      # packing path id of each node
        self.B = []                          # list of (root r_B, nodes)
        self._pack()
        # firstB[v]: packing path met first when walking up from v (v included), or -1
        self.firstB = [-1] * len(self.ch)
        for v in range(len(self.ch)):        # parents have smaller ids
            self.firstB[v] = self.inB[v] if self.inB[v] >= 0 else (self.firstB[self.par[v]] if v else -1)
        # S_B: depths of marked nodes on the root path of r_B (r_B included)
        self.SB = [self.marked_anc(r) for r, _ in self.B]
        self.SB = [[self.dep[u] for u in lst] for lst in self.SB]

    def marked_anc(self, v, stop=-1):
        """Marked ancestors-or-self of v strictly below node `stop` (stop=-1: up to the root)."""
        out = []
        while v != -1 and v != stop:
            if self.mark[v]: out.append(v)
            v = self.par[v]
        return out

    def _pack(self):
        lam, work = self.lam, [0]
        while work:
            sub = work.pop()
            stack = [(sub, [sub], int(self.mark[sub]))]
            while stack:
                v, path, cnt = stack.pop()
                if cnt == lam:
                    k = 0
                    while not self.mark[path[k]]: k += 1
                    nodes = path[k:]
                    bid = len(self.B); self.B.append((nodes[0], nodes))
                    for u in nodes: self.inB[u] = bid
                    on = set(path)
                    for p in path:
                        for c in self.ch[p].values():
                            if c not in on: work.append(c)
                    break
                for c in self.ch[v].values():
                    stack.append((c, path + [c], cnt + int(self.mark[c])))
        # maximality check: no downward path outside all B with lam marked nodes (marked endpoints)
        best = [0] * len(self.ch)
        for v in range(len(self.ch) - 1, -1, -1):
            if self.inB[v] >= 0: continue
            sub = max([best[c] for c in self.ch[v].values() if self.inB[c] < 0] or [0])
            best[v] = int(self.mark[v]) + sub
            assert best[v] < lam or not self.mark[v] or lam == 0, "packing not maximal"
        for r, nodes in self.B:
            assert self.mark[r] and self.mark[nodes[-1]] and sum(self.mark[u] for u in nodes) == lam

    def locus(self, s, i):
        """v(q,i): node spelling the longest suffix of s[:i] that is a suffix of a word in D_q."""
        v, j = 0, i - 1
        while j >= 0 and s[j] in self.ch[v]:
            v = self.ch[v][s[j]]; j -= 1
        return v


def quantum_wordbreak(s, D):
    n, m = len(s), sum(len(w) for w in D)
    cost = {"grover": 0, "sumset": 0}
    bound = 0.0
    classes = {}
    q = 1
    while q <= n:
        Dq = [w for w in D if q <= len(w) < 2 * q]
        if Dq:
            mode = "pack" if math.sqrt(q) > (m / q) ** (1 / 3) else "chain"
            lam = max(1, round((m / q) ** (2 / 3))) if mode == "pack" else 10 ** 9
            tr = ClassTrie(Dq, lam)
            loci = [None] + [tr.locus(s, i) for i in range(1, n + 1)]
            classes[q] = (mode, tr, loci)
            nq = n // q + 1
            if mode == "chain":
                bound += nq * 2 * q * math.ceil(math.sqrt(2 * q))
            else:
                assert len(tr.B) <= len(Dq) / lam
                bound += nq * (2 * q * math.ceil(math.sqrt(2 * lam)) + (len(Dq) / lam) * 4 * q * math.ceil(math.log2(4 * q)))
        q *= 2
    T = [False] * (n + 1); T[0] = True
    for x in range(n):
        for q, (mode, tr, loci) in classes.items():
            if x % q: continue
            lo = x - 2 * q + 1
            inS = lambda j: lo <= j <= x and j >= 0 and T[j]
            sums = {}
            for i in range(x + 1, min(x + 2 * q, n) + 1):
                v = loci[i]
                b = tr.firstB[v] if mode == "pack" else -1
                dom = tr.marked_anc(v, tr.B[b][0] if b >= 0 else -1)
                if mode == "pack": assert len(dom) < 2 * tr.lam, "Grover domain too large"
                cost["grover"] += math.ceil(math.sqrt(len(dom))) if dom else 0
                hit = any(inS(i - tr.dep[u]) for u in dom)   # Grover search, simulated
                if not hit and b >= 0:
                    if b not in sums:                         # sumset S + S_B, by FFT in the algorithm
                        cost["sumset"] += 4 * q * math.ceil(math.log2(4 * q))
                        Sw = [j for j in range(max(lo, 0), x + 1) if T[j]]
                        sums[b] = {j + d for j in Sw for d in tr.SB[b]}
                    hit = i in sums[b]
                if hit: T[i] = True
    return T, cost, bound, m


def chains_instance(rng, r, q, n, sigma="ab"):
    """r chains of nested suffix words with lengths in [q, 2q); text = random concatenation of words."""
    D = []
    for _ in range(r):
        base = "".join(rng.choice(sigma) for _ in range(2 * q - 1))
        D += [base[-l:] for l in range(q, 2 * q)]
    D += list(sigma)  # single letters keep the text breakable at many points
    s = ""
    while len(s) < n:
        s += rng.choice(D[:-len(sigma)]) if rng.random() < 0.7 else rng.choice(sigma)
    s = s[:n]
    if rng.random() < 0.5: D = D[:-1]  # drop 'b' to make some instances unbreakable
    return s, sorted(set(D))


def main():
    rng = random.Random(1)
    trials = 0
    for _ in range(300):  # random small instances
        sig = rng.choice(["ab", "abc"])
        D = sorted({"".join(rng.choice(sig) for _ in range(rng.randint(1, 9))) for _ in range(rng.randint(1, 25))})
        s = "".join(rng.choice(sig) for _ in range(rng.randint(1, 60)))
        if rng.random() < 0.5:  # bias to yes-instances
            s = "".join(rng.choice(D) for _ in range(rng.randint(1, 12)))
        T, cost, bound, m = quantum_wordbreak(s, D)
        assert T == plain_dp(s, D), (s, D)
        assert sum(cost.values()) <= bound
        trials += 1
    for r, q, n in [(4, 8, 300), (8, 16, 600), (16, 16, 800), (3, 32, 800), (30, 8, 500)]:  # adversarial chains
        s, D = chains_instance(rng, r, q, n)
        T, cost, bound, m = quantum_wordbreak(s, D)
        assert T == plain_dp(s, D)
        assert sum(cost.values()) <= bound
        trials += 1
        print(f"chains r={r} q={q} n={n} m={m}: cost={cost} bound={bound:.0f} "
              f"n*m^(1/5)={n * m ** 0.2:.0f} n*m^(1/4)={n * m ** 0.25:.0f} answer={T[n]}")
    # Theorem 1 exponent: max over q of min(sqrt q, (m/q)^(1/3)) equals m^(1/5) at q = m^(2/5)
    for m in [10 ** 3, 10 ** 6, 10 ** 9, 10 ** 12]:
        worst = max(min(math.sqrt(q), (m / q) ** (1 / 3)) for q in [2 ** k for k in range(60)])
        assert worst <= m ** 0.2 * (1 + 1e-9) and worst >= m ** 0.2 / math.sqrt(2) - 1e-9
    print("all", trials, "instances agree with the plain DP; cost within the Theorem 1 bound")


if __name__ == "__main__":
    main()

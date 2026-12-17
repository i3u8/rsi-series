"""Checks for the quantum reachability and Buechi game algorithms (Theorems 1 and 2).
Player 0 = Buechi/reach player, player 1 = avoider. A player who cannot move loses.
Quantum costs are modelled: a Las Vegas Grover find among k marked of n costs sqrt(n/k),
a 'none' claim costs sqrt(n)*log2(n)."""
import math, random, sys

def attr(n, adj, own, p, target, alive):
    """Player-p attractor of target inside the subgame on 'alive' (edges leaving alive ignored)."""
    A = set(target) & alive
    ch = True
    while ch:
        ch = False
        for v in alive - A:
            nb = [w for w in alive if adj[v][w]]
            if (own[v] == p and any(w in A for w in nb)) or (own[v] != p and all(w in A for w in nb)):
                A.add(v); ch = True
    return A

def buchi_classical(n, adj, own, B):
    V = set(range(n))
    R = attr(n, adj, own, 1, set(), V)           # dead-end player-0 vertices lose
    while True:
        Vp = V - R
        S = Vp - attr(n, adj, own, 0, B & Vp, Vp)
        if not S: return Vp
        R |= attr(n, adj, own, 1, S | R, V)

# ---------- Theorem 1: layered witness attractor (reachability games) ----------
def reach_quantum(n, adj, own, T, rng):
    cost = 0.0; none = math.sqrt(n) * math.log2(max(n, 2))
    A = set(T); layer = sorted(T); wit = {}; refinds = 0
    for u in range(n):                               # initial witnesses for player-1 vertices
        if own[u] == 1 and u not in A:
            pool = [w for w in range(n) if adj[u][w] and w not in A]
            if pool: wit[u] = rng.choice(pool); cost += math.sqrt(n / len(pool))
            else: cost += none
    nxt0 = set()
    nxt1 = {u for u in range(n) if own[u] == 1 and u not in A and u not in wit}
    while True:
        Acur = A - set(layer)
        for w in layer:                               # singleton deletions in canonical order
            Acur.add(w)
            found = [u for u in range(n) if own[u] == 0 and u not in A and u not in nxt0 and adj[u][w]]
            k = len(found)
            cost += sum(math.sqrt(n / (k - j)) for j in range(k)) + none
            nxt0 |= set(found)
            for u in [u for u in sorted(wit) if wit[u] == w and u not in nxt1]:
                pool = [x for x in range(n) if adj[u][x] and x not in Acur]
                if pool: wit[u] = rng.choice(pool); cost += math.sqrt(n / len(pool)); refinds += 1
                else: nxt1.add(u); cost += none
        new = sorted((nxt0 | nxt1) - A)
        if not new: return A, cost, refinds
        A |= set(new); layer = new

# ---------- Theorem 2: threshold-s Buechi algorithm ----------
class WitSet:
    """Uniform random (s+1)-subset of a shrinking set; full set once size <= s."""
    def __init__(self, members, s, n, rng):
        self.cur = set(members); self.s = s; self.n = n; self.rng = rng; self.cost = 0.0
        k = min(s + 1, len(self.cur)); pool = list(self.cur); self.W = set()
        for j in range(k):
            x = rng.choice(sorted(set(pool) - self.W)); self.W.add(x)
            self.cost += math.sqrt(n / (len(pool) - j))
        if len(self.cur) <= s: self.cost += math.sqrt(n) * math.log2(n)
    def delete(self, x):
        if x not in self.cur: return
        was_light = self.light()
        self.cur.discard(x)
        if was_light: self.W.discard(x); return       # list already known: no queries
        if x in self.W:
            self.W.discard(x)
            pool = sorted(self.cur - self.W)
            if pool:
                self.W.add(self.rng.choice(pool)); self.cost += math.sqrt(self.n / len(pool))
            else:
                self.cost += math.sqrt(self.n) * math.log2(self.n)   # becomes light: list known
    def light(self): return len(self.cur) <= self.s
    def known(self):
        assert self.light() and self.W == self.cur   # the full list is known exactly
        return self.W

def buchi_quantum(n, adj, own, B, s, rng):
    V = set(range(n))
    out = {v: WitSet([w for w in V if adj[v][w]], s, n, rng) for v in V}
    p1 = {u for u in V if own[u] == 1 and u not in B}
    inn = {v: WitSet([u for u in p1 if adj[u][v]], s, n, rng) for v in V}
    R = set(); fallbacks = 0; iters = 0
    def remove(D):
        for x in sorted(D):                           # canonical deletion order
            for v in V:
                out[v].delete(x); inn[v].delete(x)
    D = attr(n, adj, own, 1, set(), V); R |= D; remove(D)
    while True:
        Vp = V - R
        # level-s trap X: greatest fixpoint on known data only
        X = {v for v in Vp - B if not (own[v] == 0 and not out[v].light())}
        def es_out(u):                                # E_s edges of u inside current graph
            if out[u].light(): return out[u].known()
            return {v for v in Vp if inn[v].light() and u in inn[v].known()} if u in p1 else set()
        ch = True
        while ch:
            ch = False
            for v in list(X):
                e = es_out(v)
                if (own[v] == 0 and not e <= X) or (own[v] == 1 and not (e & X)):
                    X.discard(v); ch = True
        if X:
            # X is a genuine trap of the current game avoiding B
            for v in X:
                nb = {w for w in Vp if adj[v][w]}
                assert v not in B
                assert (nb <= X) if own[v] == 0 else bool(nb & X)
            iters += 1
        else:
            S = Vp - attr(n, adj, own, 0, B & Vp, Vp)
            fallbacks += 1
            if not S: return Vp, fallbacks, iters, sum(o.cost for o in out.values()) + sum(i.cost for i in inn.values())
            assert len(S) > s, ("size lemma fails", len(S), s)
            X = S; iters += 1
        D = attr(n, adj, own, 1, X | R, V) - R
        R |= D; remove(D)

def rand_game(n, rng):
    own = [rng.randrange(2) for _ in range(n)]
    B = {v for v in range(n) if rng.random() < rng.choice([0.05, 0.15, 0.4])}
    mode = rng.randrange(3)
    adj = [[0] * n for _ in range(n)]
    for u in range(n):
        p = rng.choice([1.5 / n, 4 / n, 0.3, 0.8]) if mode == 0 else (rng.random() ** 3 if mode == 1 else 2.5 / n)
        for v in range(n):
            adj[u][v] = 1 if rng.random() < p else 0
    if mode == 2:                                     # planted chain of small traps behind B vertices
        for i in range(0, n - 2, 3):
            a, b, c = i, i + 1, i + 2
            own[a] = 1; B.discard(a); adj[a][a] = 1
            own[b] = 0; B.add(b); adj[b][a] = 1; adj[b][c] = 1
            if c + 1 < n: adj[c][c + 1] = 1
    return own, B, adj

if __name__ == "__main__":
    rng = random.Random(20261201)
    worst_fb = 0; worst_ratio = 0.0; worst_reach = 0.0
    for t in range(int(sys.argv[1]) if len(sys.argv) > 1 else 300):
        n = rng.randrange(4, 41)
        own, B, adj = rand_game(n, rng)
        V = set(range(n))
        A, c, _ = reach_quantum(n, adj, own, B, rng)
        assert A == attr(n, adj, own, 0, B, V), "reachability attractor mismatch"
        worst_reach = max(worst_reach, c / (n ** 1.5 * math.log2(max(n, 2))))
        W = buchi_classical(n, adj, own, B)
        for s in (1, 2, 4, 8):
            Wq, fb, it, mc = buchi_quantum(n, adj, own, B, s, rng)
            assert Wq == W, ("Buechi mismatch", n, s)
            assert fb <= n / (s + 1) + 1, ("fallback count", fb, n, s)   # each nonfinal fallback removes > s
            worst_ratio = max(worst_ratio, mc / (2 * n * (6 * math.sqrt(n * (s + 1)) + 2 * math.sqrt(n) * math.log2(n))))
    print("all asserts passed; max reach cost/(n^1.5 log n) = %.3f; max maint cost/bound = %.3f" % (worst_reach, worst_ratio))
    assert worst_ratio < 1.0

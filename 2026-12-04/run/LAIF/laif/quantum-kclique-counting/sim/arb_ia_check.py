"""Checks for README Lemmas 8 to 11: the quantum Is-Active (threshold test on the chain from I) and the costly/truncation loss.

Part A (amplifier, exact 2-dim model): the saturating amplifier of Lemma 8 (amp_linvtaa.linvtaa with sat=True) satisfies, for every p and
  factor-2 estimates, (1 - 2 n eta) min(A p, eta/64) <= g <= A p, and T2(U')^2 <= 64 (A/eta) n T2(U)^2.
Part B (graphs, families of arb_moments): the chain from an ordered i-clique I with Z_t = 64 (k-t)! tauU_t / eta,
  A_T = d(T) Z_{t+1}/Z_t:
  (B1) the ideal (upper) value hi(I) = (k-i)! c_k(I)/Z_i exactly;
  (B2) the clipped lower envelope lo(I) >= (1 - n eta)^{k-i} min(G*(I)/Z_i, eta/64), G*(I) = ordered extensions of I
       whose prefixes beyond I are all non-sociable;
  (B3) separation: non-sociable I (c_k <= tauL) have hi + truncation <= x_lo/2, sociable I (c_k > tauU) have
       lo >= 2 x_hi (reported as a ratio where the constants of Lemma 6.1 of [2] are scaled down);
  (B4) error profile of the random threshold, with the time cap modelled: each prefix gets an worst-case straggler
       profile within its budget (unbounded for costly prefixes). With the cap tau_c = 2 sqrt(B/x_lo) (independent of
       x): (N1), (N2) hold and E_x[fraction of k-cliques with a fuzzy prefix] <= prefixes * ln((1+e')/(1-e'))/L.
       With the x-dependent cap 2 sqrt(B/x) the same profiles violate that bound (asserted, so B4 detects it);
  (B5) non-sociable-or-middle (c_k <= tauU) and non-costly => W(I) <= Wmax_i (the truncation budget);
  (B6) Claim 6.2 of [2]: k-cliques containing a costly clique <= 2^k gamma C;  truncation loss <= that count.
Run: .conda/bin/python -I arb_ia_check.py   (1 core, under a minute)
"""
import itertools, math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from amp_linvtaa import instance, plain, linvtaa
from arb_moments import degeneracy, hub_family, grid_diag, apollonian, sociable, rand_degenerate


def part_a():
    rng = random.Random(5)
    worst_lo, worst_t2, cnt = 9.0, 0.0, 0
    for trial in range(3000):
        n = rng.randint(3, 14)
        st = instance(rng, n)
        p, _, T2 = plain(st)
        eta = rng.choice([0.04, 0.02, 0.01])
        A = (eta / p) * 10 ** rng.uniform(-3, 3)
        if A < 1: continue
        out = linvtaa(st, A, eta, rng, noise=1.0, sat=True)
        assert out is not None, "LinVTAA+ must end in cap or saturation"
        g, _, T2p, _ = out
        assert g <= A * p * (1 + 1e-9), (trial, g, A * p)
        lo = (1 - 2 * n * eta) * min(A * p, eta / 64)
        assert g >= lo, (trial, g, lo)
        assert T2p ** 2 <= 64 * (A / eta) * n * T2 ** 2, (trial, T2p, T2)
        worst_lo = min(worst_lo, g / min(A * p, eta / 64))
        worst_t2 = max(worst_t2, T2p ** 2 / ((A / eta) * n * T2 ** 2))
        cnt += 1
    print(f"A: {cnt} instances, A p over 6 decades: min g/min(Ap, eta/64) = {worst_lo:.3f}, "
          f"max T2'^2/((A/eta) n T2^2) = {worst_t2:.2f}")


class Chain:
    def __init__(self, G, k, s, R, eta, nst):
        G = nx.convert_node_labels_to_integers(G)
        self.k, self.eta, self.nst = k, eta, nst
        self.m = G.number_of_edges()
        self.deg = dict(G.degree()); self.adj = {v: set(G[v]) for v in G}
        self.al = max(1, degeneracy(G))
        allc = [tuple(sorted(c)) for c in nx.enumerate_all_cliques(G) if len(c) <= k]
        self.cl = {t: [c for c in allc if len(c) == t] for t in range(1, k + 1)}
        self.C = len(self.cl[k])
        self.ck = {}
        for c in self.cl[k]:
            for t in range(1, k):
                for sub in itertools.combinations(c, t): self.ck[sub] = self.ck.get(sub, 0) + 1
        self.tU = {t: s * self.al ** (k - t) for t in range(2, k)}
        self.tU[1] = s * min(self.al ** (k - 1), max(1, self.C) ** ((k - 1) / k))
        self.tL = {t: self.tU[t] / R for t in range(1, k)}
        self.Z = {t: 64 * math.factorial(k - t) * self.tU[t] / eta for t in range(1, k)}
        self.Z[k] = 1.0
        self.memo = {}

    def c(self, T): return self.ck.get(tuple(sorted(T)), 0)
    def nonsoc(self, T): return len(T) == self.k or self.c(T) <= self.tL[len(T)]
    def soc(self, T): return len(T) < self.k and self.c(T) > self.tU[len(T)]

    def node(self, T):
        """(hi, lo, W, G*) of the chain from ordered clique T."""
        if T in self.memo: return self.memo[T]
        t = len(T)
        if t == self.k:
            r = (1.0, 1.0, 0.0, 1); self.memo[T] = r; return r
        pv = min(T, key=lambda x: (self.deg[x], x)); d = self.deg[pv]
        A = d * self.Z[t + 1] / self.Z[t]
        sh = sl = sw = 0.0; gs = 0
        for u in self.adj[pv]:
            if u in T or not all(u in self.adj[x] for x in T): continue
            h, l, w, g = self.node(T + (u,))
            sh += h; sl += l; sw += w
            if self.nonsoc(T + (u,)): gs += g
        hi = A * sh / d
        lo = (1 - self.nst * self.eta) * min(A * sl / d, self.eta / 64)
        W = A * (1 + sw / d)
        r = (hi, lo, W, gs); self.memo[T] = r; return r

    def dC(self, I, j):
        return sum(min(self.deg[x] for x in J) for J in self.cl[j] if set(I) <= set(J))

    def costly(self, I, gamma):
        i = len(I); ck = self.c(I)
        for j in range(i, self.k):
            d = self.dC(I, j)
            if d > 0 and (ck == 0 or d / ck > 2 * self.m * self.al ** (j - 1) / (gamma * self.C)): return True
        return False

    def omega(self, active):
        tot = 0
        for c in self.cl[self.k]:
            for o in itertools.permutations(c):
                if all(active(o[:t]) for t in range(1, self.k)): tot += 1; break
        return tot


def gs_of(ch, I): return ch.node(I)[3]


def costly_star(k):
    """grid with diagonals plus a hub of degree 300 lying in one k-clique: the hub (and its prefixes) are costly."""
    G = grid_diag(9)
    for j in range(300): G.add_edge('hub', ('leaf', j))
    for x, y in itertools.combinations(['hub'] + [('leaf', j) for j in range(k - 1)], 2): G.add_edge(x, y)
    return G


def part_b():
    rng = random.Random(9)
    eta, nst, epsp, eps = 0.02, 10, 0.01, 0.5
    fams = [("grid+diag 9x9", lambda k: grid_diag(9)), ("apollonian 120", lambda k: apollonian(120, random.Random(1))),
            ("sociable L=10", lambda k: sociable(10, k - 1)), ("rand-degen 150", lambda k: rand_degenerate(150, 3, 0.7, random.Random(2))),
            ("hub a=4 c=4", lambda k: hub_family(4, 4, 3)), ("grid+costly star", lambda k: costly_star(k))]
    worst_soc, worst_soc6, min_gfrac, worst_fuzz, worst_old, worst_loss = 9e9, 9e9, 9e9, 0.0, 0.0, {}
    for k in (3, 4):
        R = 16 * math.factorial(k)
        for name, f in fams:
            G = f(k)
            for s in (0.05, 0.5, 5.0, 50.0):
                ch = Chain(G, k, s, R, eta, nst)
                if ch.C == 0: continue
                ords = {i: [o for c in ch.cl[i] for o in itertools.permutations(c)] for i in range(1, k)}
                xlo = {i: 4 * (eta / 64) / R for i in range(1, k)}
                xhi = {i: (eta / 64) / (4 * math.factorial(k - i)) for i in range(1, k)}
                g = {}
                for i in range(1, k):
                    for I in ords[i]:
                        hi, lo, W, gs = ch.node(I)
                        assert abs(hi - math.factorial(k - i) * ch.c(I) / ch.Z[i]) <= 1e-9 * max(1e-30, hi), (name, I)  # B1
                        assert lo >= (1 - nst * eta) ** (k - i) * min(gs / ch.Z[i], eta / 64) * (1 - 1e-9), (name, I)   # B2
                        assert lo <= hi * (1 + 1e-9)
                        if ch.nonsoc(I): assert hi + xlo[i] / 4 <= xlo[i] / 2, (name, I, hi, xlo[i])                 # B3
                        if ch.soc(I):
                            worst_soc = min(worst_soc, lo / (2 * xhi[i]))
                            min_gfrac = min(min_gfrac, gs / (math.factorial(k - i) * ch.c(I)))
                            if gs >= ch.c(I) / 2:          # the premise of Lemma 6.1 of [2] (with its constants: >= (1 - k gamma) c_k)
                                assert lo >= 2 * xhi[i], (name, I, lo, xhi[i])
                                worst_soc6 = min(worst_soc6, lo / (2 * xhi[i]))
                        # some deterministic value g0 in [lo, hi] (the untruncated acceptance probability)
                        h = (hash(I) % 1000) / 1000.0
                        g[I] = lo + h * (hi - lo)
                # B4: random threshold with the truncation modelled. Worst-case straggler profile per prefix:
                # rejecting mass R(tau) = clip(4B/tau^2 - g0, 0, cap) alive at tau, cap = g0 (e^{1/4} - 1) keeps
                # T2^2 <= B (non-costly), cap = inf for costly prefixes (T2 unbounded). With cap time tau_c the truncated
                # acceptance is g_c = g0 + R(tau_c), and 4B/tau_c^2 = x (old rule tau_c = 2 sqrt(B/x)) or x_lo (fix).
                wcap = math.exp(0.25) - 1
                cost3 = {c: ch.costly(c, 0.3) for i in range(1, k) for c in ch.cl[i]}
                capI = {I: (math.inf if cost3[tuple(sorted(I))] else g[I] * wcap) for I in g}
                gc_old = lambda I, xv: g[I] + min(max(xv - g[I], 0.0), capI[I])
                gc_fix = {I: g[I] + min(max(xlo[len(I)] - g[I], 0.0), capI[I]) for I in g}
                for I in g:                                                                          # (N1), (N2) under the fix
                    if ch.nonsoc(I) and not cost3[tuple(sorted(I))]: assert gc_fix[I] <= xlo[len(I)] / 2, (name, I)
                    if ch.soc(I) and gs_of(ch, I) >= ch.c(I) / 2: assert gc_fix[I] >= 2 * xhi[len(I)], (name, I)
                L = min(math.log(xhi[i] / xlo[i]) for i in range(1, k))
                bound_I = math.log((1 + epsp) / (1 - epsp)) / L
                npref = sum(math.factorial(k) // math.factorial(k - i) for i in range(1, k))
                fr_old, fr_fix = [], []
                for _ in range(300):
                    uu = rng.random()
                    x = {i: xlo[i] * (xhi[i] / xlo[i]) ** uu for i in range(1, k)}
                    fz_old = {I for I in g if abs(gc_old(I, x[len(I)]) - x[len(I)]) <= epsp * x[len(I)]}
                    fz_fix = {I for I in g if abs(gc_fix[I] - x[len(I)]) <= epsp * x[len(I)]}
                    for fz, fr in ((fz_old, fr_old), (fz_fix, fr_fix)):
                        bad = sum(1 for c in ch.cl[k] if any(o[:t] in fz for o in itertools.permutations(c) for t in range(1, k)))
                        fr.append(bad / ch.C)
                mfix, mold = sum(fr_fix) / len(fr_fix), sum(fr_old) / len(fr_old)
                assert mfix <= npref * bound_I * 1.15 + 0.01, (name, mfix, npref * bound_I)                       # B4 (fix)
                worst_fuzz = max(worst_fuzz, mfix / (npref * bound_I))
                # per prefix, exact: the fuzzy x-set is an interval, [g_c/(1+e'), g_c/(1-e')] for the fixed cap and
                # [g0/(1+e'), (g0+cap)/(1-e')] for the x-dependent cap; Pr_u = its log-length inside [x_lo, x_hi] / L
                def pr(I, a, b):
                    i = len(I); a, b = max(a, xlo[i]), min(b, xhi[i])
                    return max(0.0, math.log(b / a)) / math.log(xhi[i] / xlo[i]) if b > a else 0.0
                for I in g:
                    pf = pr(I, gc_fix[I] / (1 + epsp), gc_fix[I] / (1 - epsp))
                    po = pr(I, g[I] / (1 + epsp), (g[I] + capI[I]) / (1 - epsp))
                    bI = math.log((1 + epsp) / (1 - epsp)) / math.log(xhi[len(I)] / xlo[len(I)])
                    assert pf <= bI * (1 + 1e-9), (name, I, pf, bI)                                         # Lemma 11(c)
                    worst_old = max(worst_old, po / bI)
                # B5, B6
                for gamma in (eps / (16 * k * math.factorial(k)), 0.05, 0.3):
                    Wmax = {i: sum(ch.Z[t + 1] / ch.Z[i] * math.factorial(t - i) * ch.tU[i] * 2 * ch.m * ch.al ** (t - 1)
                                   / (gamma * ch.C) for t in range(i, k)) for i in range(1, k)}
                    costly = {}
                    for i in range(1, k):
                        for c in ch.cl[i]:
                            costly[c] = ch.costly(c, gamma)
                    trunc = set()
                    for i in range(1, k):
                        for I in ords[i]:
                            W = ch.node(I)[2]
                            if ch.c(I) <= ch.tU[i] and not costly[tuple(sorted(I))]:
                                assert W <= Wmax[i] * (1 + 1e-9), (name, I, W, Wmax[i])                       # B5
                            if W > Wmax[i]: trunc.add(I)
                    ncost = sum(1 for c in ch.cl[k] if any(costly[sub] for t in range(1, k) for sub in itertools.combinations(c, t)))
                    assert ncost <= 2 ** k * gamma * ch.C + 1e-9, (name, ncost, gamma, ch.C)                  # B6
                    xm = {i: math.sqrt(xlo[i] * xhi[i]) for i in range(1, k)}
                    Ax = lambda T: g[T] <= xm[len(T)]
                    w0 = ch.omega(Ax)
                    w1 = ch.omega(lambda T: Ax(T) and T not in trunc)
                    w2 = ch.omega(lambda T: (Ax(T) or T in trunc) and not ch.soc(T))
                    loss = max(abs(w0 - w1), abs(w0 - w2))
                    assert loss <= ncost, (name, loss, ncost)
                    worst_loss[round(gamma, 4)] = max(worst_loss.get(round(gamma, 4), 0.0), loss / ch.C, 0.0)
                    worst_loss[('cost', round(gamma, 4))] = max(worst_loss.get(('cost', round(gamma, 4)), 0.0), ncost / ch.C)
    print(f"B: sociable I: min lo/(2 x_hi) = {worst_soc:.2f} overall; = {worst_soc6:.2f} where G* >= c_k/2 "
          f"(asserted >= 1); min G*/((k-i)! c_k) = {min_gfrac:.3f} at these scaled constants")
    print(f"B4: cap 2 sqrt(B/x_lo): every prefix has Pr_u[fuzzy] <= ln((1+e')/(1-e'))/L exactly, and E_u[fuzzy-clique "
          f"fraction] <= {worst_fuzz:.2f} x the union bound; x-dependent cap 2 sqrt(B/x): max Pr_u[fuzzy]/bound = {worst_old:.1f}")
    assert worst_old >= 5, "the x-dependent cap should violate the bound on these profiles (detects the gap)"
    print("B: max truncation loss / C and max (cliques with a costly prefix) / C per gamma: " +
          ", ".join(f"{g}: {worst_loss[g]:.4f} / {worst_loss[('cost', g)]:.4f}" for g in worst_loss if not isinstance(g, tuple)))

if __name__ == "__main__":
    part_a()
    part_b()
    print("all arb_ia checks passed")

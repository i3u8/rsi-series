"""Lemma 5.1 of proof.md on skewed graph families (n = 48, all starts in V1, 4 seeds each):
E[G] per start (uniform in V1) against dbar, the per-vertex slot-query rate n*E[N_u]/deg_H(u)
(O~(1) by Lemma 5.1), and the segment inequality of Lemma E on every run.
Run: python -I per_start_G.py   (1 core, < 1 min)"""
import math, random, sys, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from matching_test import HOracle

def empty(n): return [[0]*n for _ in range(n)]
def add(A, a, b):
    if a != b: A[a][b] = A[b][a] = 1
def clique(n, c):
    A = empty(n); [add(A, a, b) for a in range(c) for b in range(a)]; return A
def star(n, leaves):
    A = empty(n); [add(A, 0, b) for b in range(1, leaves+1)]; return A
def bip(n, a):
    A = empty(n); [add(A, x, y) for x in range(a) for y in range(a, n)]; return A
def clique_pend(n, c):          # clique on c, each clique vertex with pendant leaves
    A = clique(n, c); [add(A, b % c, b) for b in range(c, n)]; return A
def matching(n):
    A = empty(n); [add(A, 2*i, 2*i+1) for i in range(n//2)]; return A

class Track(HOracle):
    def __init__(self, *a, **k):
        super().__init__(*a, **k); self.N = {}; self.bits = []
    def nbr(self, v, i):
        if self.count and v[0] != 3:
            self.N[v] = self.N.get(v, 0) + 1
            if i < self.n: self.bits.append(self.A[v[1]][i])
        return super().nbr(v, i)

def run(name, A, eps, reps):
    n = len(A); s = int(10*n/eps); m = sum(map(sum, A))//2; dbar = 2*m/n
    Ts = Gs = 0; perstart = []; Nu = {}; seg = 0.0; bound = 0.0; runs = 0
    for x in range(n):
        g = 0
        for r in range(reps):
            O = Track(A, s, seed=7919*x + r); O.VO((1, x)); runs += 1
            Ts += O.T; Gs += O.G; g += O.G
            for u, c in O.N.items(): Nu[u] = Nu.get(u, 0) + c
            c0, run_ = 0.0, 0
            for b in O.bits:
                run_ += 1
                if b: c0 += math.sqrt(run_); run_ = 0
            seg += c0 + math.sqrt(run_); bound += math.sqrt(O.T*(O.G+1))
            assert c0 + math.sqrt(run_) <= math.sqrt(max(O.T,1)*(O.G+1)) + 1e-9
        perstart.append(g/reps)
    mG, mT = Gs/runs, Ts/runs
    # per-vertex rate: E[N_u]/deg_H(u) * n   (Lemma 5.1 step (3) says O~(1))
    rate = max(c/runs/(n if u[0] == 1 else n+s)*n for u, c in Nu.items())
    print(f"{name:22s} n={n} eps={eps} dbar={dbar:6.2f} meanT={mT:8.1f} meanG={mG:7.2f} "
          f"G/(dbar+1)={mG/(dbar+1):5.2f} maxstartG/(dbar+1)={max(perstart)/(dbar+1):6.2f} "
          f"max n*E[N_u]/deg_H(u)={rate:5.2f} log2|V_H|={math.log2(2*n+n*s):.1f}")
    assert mG <= 4 * (dbar + 1) * math.log2(n), (name, mG)       # E[G] = O~(dbar + 1)
    assert rate <= 4 * math.log2(2*n + n*s), (name, rate)          # n E[N_u] / deg_H(u) = O~(1)
    return mG/(dbar+1), rate

if __name__ == "__main__":
    t = time.time(); worst = 0; wr = 0
    n = 48
    for eps in (0.5, 0.2):
        for name, A in [("empty", empty(n)), ("matching", matching(n)), ("clique7+isolated", clique(n, 7)),
                        ("clique16+isolated", clique(n, 16)), ("star47", star(n, n-1)), ("star10", star(n, 10)),
                        ("K_{3,45}", bip(n, 3)), ("K_{24,24}", bip(n, 24)), ("clique6+pendants", clique_pend(n, 6)),
                        ("complete", clique(n, n))]:
            a, b = run(name, A, eps, 4); worst = max(worst, a); wr = max(wr, b)
    print("worst G/(dbar+1) =", round(worst, 2), " worst n*E[N_u]/deg_H(u) =", round(wr, 2), " time", round(time.time()-t, 1))

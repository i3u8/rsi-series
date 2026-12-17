"""Brute-force checks of the block reduction for p-periodic patterns (prev encoding, 0 = first occurrence).
rho = least p-period of P, alpha = last first-occurrence index, L = m - alpha - 1, Q = prev_P[alpha+1:].
(C1) closure: P matches at j, s a p-period with alpha < m - s, prev_T[y] = prev_T[y-s] on [j+m, j+m+s)
     => P matches at j+s.
(C2) if rho <= L/2: for every block J of width max(1, L//2), J has a match iff the top window
     (j1 - rho, j1] has one, j1 = last start in J at which Q occurs in prev_T at j+alpha+1.
(C3) two matches differ by a p-period (so a window of rho consecutive starts holds at most one match).
usage: closure.py trials seed"""
import sys, random
def prev(X):
    last, out = {}, []
    for i, c in enumerate(X):
        out.append(i - last[c] if c in last else 0); last[c] = i
    return out
def pper(X, q): return prev(X[:len(X) - q]) == prev(X[q:])
def gen(rng):
    # text: pieces that are rho-periodic up to renaming, with occasional fresh symbols and breaks
    n, rho = rng.randint(30, 90), rng.randint(1, 5); fresh = [100]
    def new(): fresh[0] += 1; return fresh[0]
    base = [rng.choice([new(), rng.randint(0, 3)]) for _ in range(rho)]; T = []
    while len(T) < n:
        r = rng.random()
        if r < 0.08: base = [rng.choice([new(), rng.randint(0, 3)]) for _ in range(rho)]
        elif r < 0.16: base[rng.randrange(rho)] = new()
        elif r < 0.2: T.append(rng.choice([new(), rng.randint(0, 3)])); continue
        T.extend(base)
    return T[:n]
if __name__ == "__main__":
    trials, seed = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); c1 = c2 = c3 = 0; pos = multi = nonap = big = 0
    for _ in range(trials):
        T = gen(rng); n = len(T); m = rng.randint(4, min(24, n)); s0 = rng.randrange(n - m + 1)
        P = T[s0:s0 + m]; pp = prev(P); pt = prev(T)
        M = [j for j in range(n - m + 1) if prev(T[j:j + m]) == pp]
        per = [s for s in range(1, m) if pper(P, s)]
        if not per: continue
        rho = per[0]; alpha = max(i for i in range(m) if pp[i] == 0); L = m - alpha - 1; Q = pp[alpha + 1:]
        for a in M:
            for b in M:
                if a < b: assert b - a in per or b - a >= m; c3 += 1
        for j in M:
            for s in per:
                if alpha < m - s and j + s + m <= n and all(pt[y] == pt[y - s] for y in range(j + m, j + m + s)):
                    assert j + s in M, (P, T, j, s); c1 += 1
        if rho <= L / 2:
            w = max(1, L // 2)
            for b in range(0, n - m + 1, w):
                J = range(b, min(b + w, n - m + 1))
                qc = [j for j in J if pt[j + alpha + 1:j + m] == Q]
                has = any(j in M for j in J)
                top = bool(qc) and any(j in M for j in range(qc[-1] - rho + 1, qc[-1] + 1) if j in J)
                assert has == top, (P, T, b, w, rho, alpha); c2 += 1
                mj = [j for j in J if j in M]; pos += has; multi += len(mj) >= 2; big += len(mj) >= 2 and rho >= 2
                nonap += len({mj[i + 1] - mj[i] for i in range(len(mj) - 1)}) > 1
    print("blocks with match", pos, "with >=2 matches", multi, "rho>=2 and >=2", big, "non-AP", nonap); print("trials", trials, "closure cases", c1, "block cases", c2, "match pairs", c3, "all asserts passed")

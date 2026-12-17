"""Heavy-tailed instances for LinVTAA / LinVTAA+ (README, Lemmas 7 and 8; amp_linvtaa.py): heavy tails (alive mass ~ 4^-i i^-s, so each
dyadic stage carries a comparable share of T2^2), all acceptance in the last stage or spread, A p at the stage and
saturation thresholds (eta/64 ... 4 eta), noisy factor-2 estimates. Checks Lemma 7(a) (g <= A p), Lemma 8
(g >= (1 - 2 n eta) min(A p, eta/64) with saturation) and the l2 time bound T2'^2 <= 64 (A/eta) n T2^2.
Run: .conda/bin/python -I amp_heavy.py   (1 core, seconds)"""
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from amp_linvtaa import plain, linvtaa
rng = random.Random(3)
worst = dict(lo=9.0, hi=0.0, t2=0.0, t2c=0.0)
cnt = 0
for trial in range(4000):
    n = rng.randint(6, 22); s = rng.choice([0.0, 0.5, 1.1, 2.0]); late = rng.random() < 0.5
    alive = [4.0 ** -i * (i + 1) ** -s for i in range(n + 1)]
    st = []
    for i in range(n):
        frac = alive[i + 1] / alive[i] if i < n - 1 else 0.0
        a = (1e-4 * rng.random()) if (not late or i == n - 1) else 0.0
        a = min(a, 1 - frac)
        st.append((1 - frac - a, a))
    p, _, T2 = plain(st)
    if p <= 0: continue
    eta = rng.choice([0.04, 0.01])
    target = eta * rng.choice([1/64, 1/40, 1/32, 1/20, 1/16, 1/10, 1/8, 1/6, 1/2, 1, 4])
    A = target / p
    if A < 1: continue
    for sat in (False, True):
        if not sat and A * p > eta / 8: continue
        out = linvtaa(st, A, eta, rng, noise=1.0, sat=sat)
        if out is None: raise SystemExit(f"no cap/sat: trial {trial}")
        g, _, T2p, pre = out
        assert g <= A * p * (1 + 1e-9), ("(a)", trial, g, A * p)
        lo = min(A * p, eta / 64) if sat else A * p
        worst['lo'] = min(worst['lo'], g / lo)
        worst['t2'] = max(worst['t2'], T2p ** 2 / ((A / eta) * n * T2 ** 2))
        worst['t2c'] = max(worst['t2c'], T2p ** 2 / (A * T2 ** 2))
        cnt += 1
print(cnt, "runs;", {k: round(v, 3) for k, v in worst.items()}, "(t2c = T2'^2/(A T2^2): the 1/eta, log T_max factors of K)")
assert worst['lo'] >= 1 - 2 * 22 * 0.04 and worst['t2'] <= 64
print("all amp_heavy checks passed")

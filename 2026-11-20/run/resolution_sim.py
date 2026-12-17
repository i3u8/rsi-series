"""Toy model of noisy greedy selection in agent evolution (numbers in percentage points).

Each candidate artifact changes true success by delta ~ N(-0.5, 2.5).
One evaluation of an artifact returns true score + noise ~ N(0, sigma).
sigma = 4.5 is the median single-evaluation noise reported for Terminal-Bench in arXiv:2611.23068.
sigma = 50 is one pass/fail rollout of one task at a 50% success rate.
"""
import random, statistics as st
random.seed(20261120)
MU, SD = -0.5, 2.5

def pairwise_acc(sigma, reps, trials=40000):
    ok = 0
    for _ in range(trials):
        a, b = random.gauss(MU, SD), random.gauss(MU, SD)
        oa = a + st.fmean(random.gauss(0, sigma) for _ in range(reps))
        ob = b + st.fmean(random.gauss(0, sigma) for _ in range(reps))
        ok += (oa > ob) == (a > b)
    return ok / trials

print("1) pick the better of two candidates (50% = coin flip)")
print("   sigma(pp)   1 eval   4 evals   16 evals")
for sigma in (1.0, 4.5, 16.0, 50.0):
    row = [pairwise_acc(sigma, r) for r in (1, 4, 16)]
    print(f"   {sigma:8.1f}   " + "   ".join(f"{x:6.1%}" for x in row))

def greedy_run(sigma, rounds=10, reps=1):
    true = 0.0
    stored = true + st.fmean(random.gauss(0, sigma) for _ in range(reps))
    start = stored
    for _ in range(rounds):
        cand = true + random.gauss(MU, SD)
        obs = cand + st.fmean(random.gauss(0, sigma) for _ in range(reps))
        if obs > stored:              # accept if it beats the incumbent's recorded score
            true, stored = cand, obs
    return stored - start, true

print("\n2) 10 rounds of greedy accept, 4000 runs each")
print("   sigma  evals  in-loop gain   true gain   sd of true gain across runs")
for sigma, reps in ((4.5, 1), (4.5, 16), (1.0, 1)):
    res = [greedy_run(sigma, reps=reps) for _ in range(4000)]
    loop = st.fmean(r[0] for r in res); tru = [r[1] for r in res]
    print(f"   {sigma:5.1f}  {reps:5d}  {loop:+11.1f}   {st.fmean(tru):+9.1f}   {st.pstdev(tru):6.1f}")

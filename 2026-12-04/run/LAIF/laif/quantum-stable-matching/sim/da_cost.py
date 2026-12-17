"""Cost model of quantum deferred acceptance (README.md, Theorem 3) and acceptance counts (Proposition 5).

A search = one call of 'find first' for a free man: from his pointer to the first woman who accepts.
Cost model: sum over searches of sqrt(length); A = number of searches (= acceptances); P = proposals.
Asserts: same proposals and outcome for every schedule; cost <= sqrt(A P); master-list instances in
master order have A = n and cost <= sum_i sqrt(i); min_A over all schedules (exhaustive, small n).
"""
import functools, itertools, math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script dir
from lb_family import build, ranks


def da_trace(men, women, order):
    """order(free_list) -> index of the free man to run next. Returns (mu, A, P, segment lengths)."""
    n = len(men)
    rw = ranks(women)
    nxt, hold, free, segs = [0] * n, [None] * n, list(range(n)), []
    while free:
        m = free.pop(order(free))
        start = nxt[m]
        while True:
            w = men[m][nxt[m]]; nxt[m] += 1
            h = hold[w]
            if h is None or rw[w][m] < rw[w][h]:
                hold[w] = m
                if h is not None:
                    free.append(h)
                break
        segs.append(nxt[m] - start)
    mu = [None] * n
    for w, m in enumerate(hold):
        mu[m] = w
    return mu, len(segs), sum(segs), segs


def min_acceptances(men, women):
    """Minimum number of acceptances over all schedules (exhaustive with memo)."""
    n = len(men)
    rw = ranks(women)

    @functools.lru_cache(maxsize=None)
    def go(nxt, hold, free):
        if not free:
            return 0
        best = math.inf
        for m in free:
            nx, hd, fr = list(nxt), list(hold), set(free) - {m}
            while True:
                w = men[m][nx[m]]; nx[m] += 1
                h = hd[w]
                if h is None or rw[w][m] < rw[w][h]:
                    hd[w] = m
                    if h is not None:
                        fr.add(h)
                    break
            best = min(best, 1 + go(tuple(nx), tuple(hd), frozenset(fr)))
        return best
    return go(tuple([0] * n), tuple([None] * n), frozenset(range(n)))


SCHED = {"stack": lambda f: len(f) - 1, "queue": lambda f: 0,
         "lowest": lambda f: f.index(min(f)), "highest": lambda f: f.index(max(f))}


def run(name, men, women, expect_A=None):
    n = len(men)
    res = {k: da_trace(men, women, o) for k, o in SCHED.items()}
    mus = {tuple(r[0]) for r in res.values()}
    Ps = {r[2] for r in res.values()}
    assert len(mus) == 1 and len(Ps) == 1  # outcome and proposal set are schedule independent
    out = []
    for k, (mu, A, P, segs) in res.items():
        cost = sum(math.sqrt(l) for l in segs)
        assert cost <= math.sqrt(A * P) + 1e-9
        out.append(f"{k}:A={A},cost={cost:.0f}")
    print(f"{name:28s} n={n:3d} P={P:5d} n^1.5={n**1.5:7.0f} n^2={n*n:6d} | " + " ".join(out))
    return res


def rand_inst(n, rng):
    return ([rng.sample(range(n), n) for _ in range(n)], [rng.sample(range(n), n) for _ in range(n)])


def master_inst(n, rng):
    men = [rng.sample(range(n), n) for _ in range(n)]
    return men, [list(range(n)) for _ in range(n)]


def chain_inst(n):
    """Identical men lists, women prefer later men: lowest-index schedule gives A = Theta(n^2)."""
    return [list(range(n)) for _ in range(n)], [list(range(n - 1, -1, -1)) for _ in range(n)]


def sink_inst(n):
    """Cyclic family with a sink woman w_{n-1} (last on every man's list): man i lists
    w_{i mod (n-1)}, w_{i+1}, ... cyclically over the n-1 other women, then w_{n-1};
    woman j lists m_{j+1}, m_{j+2}, ... cyclically mod n. P = n^2 - n + 1 (classical worst case)."""
    k = n - 1
    men = [[(i + t) % k for t in range(k)] + [n - 1] for i in range(n)]
    women = [[(j + 1 + t) % n for t in range(n)] for j in range(n)]
    return men, women


def two_block(h):
    """n = 2h. Block 1 = sink_inst(h); block 2 = sink_inst(h) with the roles of men and women swapped.
    Every agent ranks its own block first, so cross pairs never block and the blocks run independently."""
    a, b = sink_inst(h)
    men = [L + [h + x for x in range(h)] for L in a] + [[h + x for x in L] + list(range(h)) for L in b]
    women = [L + [h + x for x in range(h)] for L in b] + [[h + x for x in L] + list(range(h)) for L in a]
    return men, women


if __name__ == "__main__":
    rng = random.Random(1)
    for n in (16, 64, 128):
        run(f"random", *rand_inst(n, rng))
        men, women = master_inst(n, rng)
        mu, A, P, segs = da_trace(men, women, SCHED["lowest"])
        assert A == n and P <= n * (n + 1) // 2
        assert sum(math.sqrt(l) for l in segs) <= sum(math.sqrt(i) for i in range(1, n + 1)) + 1e-9
        run("master list", men, women)
        run("chain (women reversed)", *chain_inst(n))
        run("sink cyclic", *sink_inst(n))
        K = n // 2
        sigma = rng.sample(range(K), K); p = [rng.randrange(K) for _ in range(K)]
        run("Theorem 1 family", *build(K, sigma, p))
    # min acceptances over all schedules, small n
    worst = 0
    for n in (3, 4, 5):
        for t in range(300 if n < 5 else 60):
            men, women = rand_inst(n, rng)
            a = min_acceptances(men, women)
            worst = max(worst, a - n)
        print(f"n={n}: max over sampled instances of (min_A - n) = {worst}")
    for n in (3, 4, 5, 6, 7):
        a, P = min_acceptances(*sink_inst(n)), da_trace(*sink_inst(n), SCHED["stack"])[2]
        assert a == (n - 1) ** 2 + 1 and P == n * n - n + 1  # every schedule needs Theta(n^2) acceptances
        print(f"sink cyclic n={n}: min_A over all schedules = {a} = (n-1)^2+1, P = {P}")
    for n in list(range(3, 40)) + [64, 128]:
        mu, A, P, segs = da_trace(*sink_inst(n), SCHED["stack"])
        assert P == n * n - n + 1 and mu == [n - 1] + list(range(n - 1))  # m_0 -> sink, m_i -> w_{i-1}
    for h in (3, 4):
        men, women = two_block(h)
        am, aw = min_acceptances(men, women), min_acceptances(women, men)
        assert am == aw == (h - 1) ** 2 + 1 + h  # both proposing sides need Theta(n^2) acceptances
        print(f"two-block n={2*h}: min_A man-proposing = {am}, woman-proposing = {aw} = (h-1)^2+1+h")
    print("da_cost: all asserts passed")

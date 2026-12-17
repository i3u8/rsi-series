"""Check of the rank lemma behind the sqrt(n) lower bound for indexing networks.

A recurrent network of m threshold neurons (auxiliary neurons and the output) receives a fixed
input X in {0,1}^n and an index Y in {0,1}^(log2 n) for t rounds. Neuron u fires in round tau iff
theta_u(X) >= c_u(tau, Y, previous firing pattern), where theta_u(X) is its fixed potential from X.
With all random thresholds fixed, this is the deterministic circuit drawn from a stochastic
spiking network.

For random networks the script computes, for every X, the outputs for all Y, and asserts
(a) inputs with the same rank vector have the same outputs for all Y,
(b) the number of distinct behaviours is at most prod_u (|T_u| + 1) <= (t n 2^m + 1)^k,
    with k the number of neurons that have an edge from X,
(c) the number of inputs on which the network indexes correctly for all Y is at most that number.
"""
import itertools, math, random


def run(n, m, t, k, rng):
    logn = n.bit_length() - 1
    wx = [[rng.choice([0, 1, 2, 4, 8, 16, 32, -3, 5]) if u < k else 0 for _ in range(n)] for u in range(m)]
    wy = [[rng.uniform(-8, 8) for _ in range(logn)] for _ in range(m)]
    ws = [[rng.uniform(-8, 8) for _ in range(m)] for _ in range(m)]
    noise = [[rng.gauss(0, 2) + rng.uniform(0, 30) for _ in range(m)] for _ in range(t)]   # bias + fixed randomness
    states = list(itertools.product([0, 1], repeat=m))
    ys = list(itertools.product([0, 1], repeat=logn))
    # thresholds c_u(tau, Y, s)
    c = {(u, tau, y, s): noise[tau][u] - sum(a * b for a, b in zip(wy[u], y)) - sum(a * b for a, b in zip(ws[u], s))
         for u in range(m) for tau in range(t) for y in ys for s in states}
    T = [sorted({c[(u, tau, y, s)] for tau in range(t) for y in ys for s in states}) for u in range(m)]
    behaviour, by_rank, correct = {}, {}, 0
    for X in itertools.product([0, 1], repeat=n):
        theta = [sum(a * b for a, b in zip(wx[u], X)) for u in range(m)]
        rank = tuple(sum(1 for v in T[u] if v <= theta[u]) for u in range(m))
        outs = []
        for y in ys:
            s = (0,) * m
            for tau in range(t):
                s = tuple(int(theta[u] >= c[(u, tau, y, s)]) for u in range(m))
            outs.append(s[-1])                      # the last neuron is the output
        outs = tuple(outs)
        assert by_rank.setdefault(rank, outs) == outs          # (a)
        behaviour[outs] = behaviour.get(outs, 0) + 1
        correct += all(outs[i] == X[sum(b << j for j, b in enumerate(y))] for i, y in enumerate(ys))
    bound = math.prod(len(T[u]) + 1 for u in range(k))
    assert len(behaviour) <= len(by_rank) <= bound <= (t * n * 2 ** m + 1) ** k   # (b)
    assert correct <= len(behaviour)                           # (c)
    return len(behaviour), bound, correct


def main():
    rng = random.Random(7)
    for n, m, t, k in [(4, 2, 3, 2), (4, 3, 4, 1), (8, 2, 4, 2), (8, 3, 5, 2), (8, 3, 6, 3), (8, 4, 4, 1)]:
        best = max(run(n, m, t, k, rng) for _ in range(20))
        print(f"n={n} neurons={m} rounds={t} reading={k}: behaviours {best[0]} of {2 ** n} inputs, bound {best[1]}")
    print("all checks passed")


if __name__ == "__main__":
    main()

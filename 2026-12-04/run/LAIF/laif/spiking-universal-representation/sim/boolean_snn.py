"""Feedforward spiking network for a Boolean function with r ones on n inputs,
with O(n log r + sqrt(r)) neurons and O(r + n sqrt(r) + n^2 log r) weights.

Model (arXiv:2512.16872, eq. (2.1)): a unit has real weights and no bias; at each input
time its potential is P = (carry + sum of weights of the inputs that spike)_+, where carry
is the decayed old potential if that was at most 1 and 0 after a spike; it spikes iff P > 1.
Layers are evaluated at the same time instant.

The script builds the network, runs it on every non-zero input vector in random order
(for n <= 12; on a sample for larger n), and asserts (a) the output equals F, (b) every potential is 0 or at least 2, so the carry
is always 0 and the memory coefficient h plays no role.
"""
import csv, math, os, random, sys


def next_prime(k):
    while any(k % q == 0 for q in range(2, int(k ** 0.5) + 1)):
        k += 1
    return k


def sizes(r):
    """Fixed table sizes (prime p_j, block B_j) for at most r ones, independent of F."""
    out, rj = [], r
    while rj > 0:
        p = next_prime(max(2, 2 * rj))
        out.append((rj, p, math.isqrt(p - 1) + 1))
        rj = (rj - 1) // 2
    return out


class Net:
    def __init__(self):
        self.layers = [[]]          # layers[l] = list of weight dicts {(l-1, idx): w}
        self.nw = 0

    def add(self, layer, weights):
        while len(self.layers) <= layer:
            self.layers.append([])
        w = {k: v for k, v in weights.items() if v != 0}
        self.nw += len(w)
        self.layers[layer].append(w)
        return (layer, len(self.layers[layer]) - 1)

    def gate(self, layer, form, theta, clock):
        """Unit that spikes iff sum(form) >= theta (integers), given a clock in layer-1."""
        w = {k: 2 * v for k, v in form.items()}
        w[clock] = w.get(clock, 0) - 2 * (theta - 1)
        return self.add(layer, w)

    def run(self, x):
        """One time instant with input bits x; returns spikes per layer, checks potentials."""
        spikes = [list(x)]
        for l in range(1, len(self.layers)):
            cur = []
            for w in self.layers[l]:
                pot = sum(v for (ll, i), v in w.items() if spikes[ll][i])
                assert pot <= 0 or pot >= 2, "potential in (0, 2): carry would matter"
                cur.append(pot > 1)
            spikes.append(cur)
        return spikes


def add_forms(*fs):
    out = {}
    for c, f in fs:
        for k, v in f.items():
            out[k] = out.get(k, 0) + c * v
    return out


def build(n, ones, r, rng):
    """Network for F with F(x) = 1 iff x in ones (n-bit integers, 0 not in ones, |ones| <= r)."""
    assert 0 not in ones and len(ones) <= r
    net = Net()
    net.layers[0] = [None] * n
    W = 2 ** (n + 1)
    relay = lambda layer, src: net.add(layer, {src: 2})
    clock, xs = {}, {}
    clock[1] = net.add(1, {(0, i): 2 for i in range(n)})
    xs[1] = [relay(1, (0, i)) for i in range(n)]
    for l in (2, 3, 4):
        clock[l] = relay(l, clock[l - 1])
        xs[l] = [relay(l, s) for s in xs[l - 1]]
    remaining, diffs = set(ones), {}
    for rj, p, B in sizes(r):
        assert len(remaining) <= rj
        while True:                                   # hash with at most (rj-1)//2 collided ones
            a = [rng.randrange(p) for _ in range(n)]
            h = lambda v: sum(a[i] for i in range(n) if v >> i & 1) % p
            cnt = {}
            for v in remaining:
                cnt[h(v)] = cnt.get(h(v), 0) + 1
            iso = {v for v in remaining if cnt[h(v)] == 1}
            if len(remaining) - len(iso) <= (rj - 1) // 2:
                break
        table = {h(v): v for v in iso}
        remaining -= iso
        N = lambda k, l: table.get(k * B + l, 2 ** n)  # 2^n marks an empty cell
        # layer 2: floors of g/p; layer 3 and 4: their relays
        g = {l: {xs[l][i]: a[i] for i in range(n)} for l in (1, 2, 3, 4)}
        fl = {2: [net.gate(2, g[1], k * p, clock[1]) for k in range(1, n)]}
        for l in (3, 4):
            fl[l] = [relay(l, s) for s in fl[l - 1]]
        z = {l: add_forms((1, g[l]), (-p, {s: 1 for s in fl[l]})) for l in (2, 3, 4)}
        K = -(-p // B)                                 # number of rows
        # layer 3: rows, layer 4: columns (rho = z - B q)
        rows = [net.gate(3, z[2], k * B, clock[2]) for k in range(1, K)]
        rho = add_forms((1, z[3]), (-B, {s: 1 for s in rows}))
        cols = [net.gate(4, rho, l, clock[3]) for l in range(1, B)]
        rho4 = {s: 1 for s in cols}
        X = {xs[4][i]: 2 ** i for i in range(n)}
        for k in range(K):
            Nk = {cols[l - 1]: N(k, l) - N(k, l - 1) for l in range(1, B)}
            form = add_forms((W, z[4]), (-W, rho4), (1, X), (-1, Nk))
            lo = net.gate(5, form, W * k * B + N(k, 0), clock[4])
            hi = net.gate(5, form, W * k * B + N(k, 0) + 1, clock[4])
            diffs[lo], diffs[hi] = 2, -2
    assert not remaining
    out = net.add(6, diffs)
    return net, out


def bounds(n, r):
    """Explicit size bounds proved in the note: (neurons, weights)."""
    sz = sizes(r)
    R, sumB = len(sz), sum(B for _, _, B in sz)
    neurons = 4 * (n + 1) + 3 * (n - 1) * R + 4 * sumB + 1
    weights = 5 * n + 3 + 2 * sumB + sum(n * n + 2 * n + 8 * n * B + 3 * B * B for _, _, B in sz)
    return neurons, weights


def main():
    rng = random.Random(1)
    rows = []
    cases = [(3, 1), (3, 7), (5, 4), (6, 20), (8, 16), (8, 100), (10, 64), (10, 400), (12, 1000),
             (16, 5000), (20, 50000), (24, 200000)]
    for n, r in cases:
        exhaustive = n <= 12
        for trial in range(3 if exhaustive else 1):
            ones = set(rng.sample(range(1, 2 ** n), r))
            net, out = build(n, ones, r, rng)
            if exhaustive:
                vecs = list(range(1, 2 ** n))
            else:                      # sampled: some ones, their one-bit neighbours, random vectors
                some = rng.sample(sorted(ones), 300)
                vecs = some + [v ^ (1 << rng.randrange(n)) for v in some]
                vecs += [rng.randrange(1, 2 ** n) for _ in range(300)]
                vecs = [v for v in vecs if v]
            rng.shuffle(vecs)
            for v in vecs:
                s = net.run([v >> i & 1 for i in range(n)])
                assert s[out[0]][out[1]] == (v in ones), (n, r, v)
            neurons = sum(len(l) for l in net.layers[1:])
            bn, bw = bounds(n, r)
            assert neurons <= bn and net.nw <= bw
            rows.append((n, r, trial, int(exhaustive), neurons, net.nw, n + r, n * r))
        print(f"n={n:2d} r={r:6d}: neurons {neurons:5d} (n+r = {n + r}), weights {net.nw:8d} (n r = {n * r})")
    os.makedirs(os.path.join(os.path.dirname(__file__), "results"), exist_ok=True)
    with open(os.path.join(os.path.dirname(__file__), "results", "boolean_snn.csv"), "w", newline="") as f:
        csv.writer(f).writerows([("n", "r", "trial", "exhaustive", "neurons", "weights", "n_plus_r", "n_times_r")] + rows)
    print("all checks passed")


if __name__ == "__main__":
    main()

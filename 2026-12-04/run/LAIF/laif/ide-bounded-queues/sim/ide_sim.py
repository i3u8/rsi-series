"""Exact (rational, event-driven) IDE simulator, single sink, constant inflow rates.

Vickrey model as in Graf-Harks-Sering: edge e=(v,w) has transit time tau_e>0, capacity nu_e>0,
queue q_e at its tail; c_e = tau_e + q_e/nu_e; labels l_v = min_e c_e + l_w, l_t = 0.
Each phase: node inflow rates are constant; nodes are processed in order of increasing label and
the inflow is split among active edges by water-filling (IDE thin flow / alpha-extension).
All IDE conditions are asserted in every phase.
"""
from fractions import Fraction as F
import heapq

INF = float("inf")


class Sim:
    def __init__(self, edges, t, inflow, tiebreak="first", q0=None):
        # edges: list of (v, w, tau, nu); inflow: dict node -> rate
        self.E = [(v, w, F(tau), F(nu)) for v, w, tau, nu in edges]
        assert all(tau > 0 and nu > 0 for _, _, tau, nu in self.E)
        self.t = t
        self.V = sorted({v for v, _, _, _ in self.E} | {w for _, w, _, _ in self.E}, key=str)
        self.out = {v: [] for v in self.V}
        self.inn = {v: [] for v in self.V}
        for i, (v, w, _, _) in enumerate(self.E):
            self.out[v].append(i)
            self.inn[w].append(i)
        self.u = {v: F(inflow.get(v, 0)) for v in self.V}
        # q0: optional initial queues (not reachable from the empty network in general; used only
        # to probe the large-scale behaviour behind the fluid-limit lemma)
        self.q = [F(x) for x in q0] if q0 else [F(0)] * len(self.E)
        self.vol0 = sum(self.q)
        self.hist = [[(F(-10**9), F(0))] for _ in self.E]  # (start, rate leaving the queue)
        self.theta = F(0)
        self.tiebreak = tiebreak
        self.log = []  # (theta, q tuple, x tuple) at phase starts
        self.arrived = F(0)  # volume that reached t

    def labels(self):
        d = {v: INF for v in self.V}
        d[self.t] = F(0)
        pq = [(F(0), str(self.t), self.t)]
        done = set()
        while pq:
            dv, _, v = heapq.heappop(pq)
            if v in done:
                continue
            done.add(v)
            for i in self.inn[v]:
                a, _, tau, nu = self.E[i]
                c = dv + tau + self.q[i] / nu
                if c < d[a]:
                    d[a] = c
                    heapq.heappush(pq, (c, str(a), a))
        return d

    def arr_rate(self, i):
        """rate arriving at head of edge i during the phase starting now, and next breakpoint."""
        tau = self.E[i][2]
        h = self.hist[i]
        s = self.theta - tau
        k = max(j for j in range(len(h)) if h[j][0] <= s)
        if k > 0:
            del h[:k]
        nxt = h[1][0] + tau if len(h) > 1 else None
        return h[0][1], nxt

    def split(self, b, act, dl):
        """water-filling at a node: returns (l'_v, {edge: x_e})."""
        # edge i: derivative of c_e + l_w as a function of inflow x:
        #   q>0: x/nu - 1 + dl_w ;  q=0: max(x/nu - 1, 0) + dl_w
        a = {i: dl[self.E[i][1]] - 1 for i in act}       # slope-line intercept
        lo = {i: (a[i] if self.q[i] > 0 else a[i] + 1) for i in act}  # level at x=0
        cap0 = {i: (F(0) if self.q[i] > 0 else self.E[i][3]) for i in act}  # free amount at level lo

        def below(lam):  # flow forced strictly: edges with lo < lam carry cap0 + nu*(lam-lo)
            return sum(cap0[i] + self.E[i][3] * (lam - lo[i]) for i in act if lo[i] < lam)

        levels = sorted(set(lo.values()))
        lam = None
        for k, L in enumerate(levels):
            free = sum(cap0[i] for i in act if lo[i] == L)
            if below(L) + free >= b:
                lam = L
                break
            nxt = levels[k + 1] if k + 1 < len(levels) else None
            S = [i for i in act if lo[i] <= L]
            # between L and nxt: flow = sum_{i in S} cap0 + nu (lam - lo)
            num = b - sum(cap0[i] - self.E[i][3] * lo[i] for i in S)
            cand = num / sum(self.E[i][3] for i in S)
            if nxt is None or cand <= nxt:
                lam = cand
                break
        x = {i: F(0) for i in act}
        for i in act:
            if lo[i] < lam:
                x[i] = cap0[i] + self.E[i][3] * (lam - lo[i])
        rest = b - sum(x.values())
        assert rest >= 0
        ties = [i for i in act if lo[i] == lam and cap0[i] > 0]
        if rest > 0:
            assert ties and rest <= sum(cap0[i] for i in ties)
            if self.tiebreak == "prop":
                tot = sum(cap0[i] for i in ties)
                for i in ties:
                    x[i] = rest * cap0[i] / tot
            else:
                for i in (ties if self.tiebreak == "first" else ties[::-1]):
                    x[i] = min(rest, cap0[i])
                    rest -= x[i]
        return lam, x

    def step(self, tmax=None):
        E, q = self.E, self.q
        l = self.labels()
        order = sorted((v for v in self.V if l[v] != INF), key=lambda v: (l[v], str(v)))
        arr, alpha = {}, None

        def cap_alpha(a):
            nonlocal alpha
            assert a > 0
            if alpha is None or a < alpha:
                alpha = a

        for i in range(len(E)):
            arr[i], nxt = self.arr_rate(i)
            if nxt is not None:
                cap_alpha(nxt - self.theta)
        dl = {self.t: F(0)}
        x = [F(0)] * len(E)
        for v in order:
            if v == self.t:
                continue
            b = self.u[v] + sum(arr[i] for i in self.inn[v])
            act = [i for i in self.out[v] if l[E[i][1]] != INF and
                   E[i][2] + q[i] / E[i][3] + l[E[i][1]] == l[v]]
            assert act
            dl[v], xv = self.split(b, act, dl)
            for i, xi in xv.items():
                x[i] = xi
        for v in self.V:
            if l[v] == INF:
                assert self.u[v] + sum(arr[i] for i in self.inn[v]) == 0
        # derivatives of queues and IDE checks
        dq = []
        for i, (v, w, tau, nu) in enumerate(E):
            dq.append(x[i] - nu if q[i] > 0 else max(x[i] - nu, F(0)))
        for i, (v, w, tau, nu) in enumerate(E):
            if l[v] == INF or l[w] == INF:
                assert x[i] == 0
                continue
            slack = tau + q[i] / nu + l[w] - l[v]
            ds = dq[i] / nu + dl[w] - dl[v]
            assert slack >= 0 and x[i] >= 0
            if slack > 0:
                assert x[i] == 0           # IDE: flow only into active edges
                if ds < 0:
                    cap_alpha(slack / -ds)
            else:
                assert ds >= 0, "label derivative must be the min over active edges"
                if x[i] > 0:
                    assert ds == 0         # used edges stay active
            if q[i] > 0 and dq[i] < 0:
                cap_alpha(q[i] / -dq[i])
        for i, (v, w, tau, nu) in enumerate(E):  # record rate leaving the queue; it reaches w at theta+tau
            r = nu if q[i] > 0 else min(x[i], nu)
            if self.hist[i][-1][1] != r:
                self.hist[i].append((self.theta, r))
                cap_alpha(tau)
        for v in order:  # flow conservation
            if v != self.t:
                assert sum(x[i] for i in self.out[v]) == self.u[v] + sum(arr[i] for i in self.inn[v])
        if alpha is None:
            alpha = F(1) if tmax is None else max(tmax - self.theta, F(1))  # steady forever
            steady = True
        else:
            steady = False
        if tmax is not None and self.theta + alpha > tmax:
            alpha = tmax - self.theta
        self.log.append((self.theta, tuple(q), tuple(x)))
        # advance
        for i, (v, w, tau, nu) in enumerate(E):
            q[i] = q[i] + alpha * dq[i]
            assert q[i] >= 0
        self.arrived += alpha * sum(arr[i] for i in self.inn[self.t])
        self.theta += alpha
        return steady

    def run(self, tmax, max_phases=10**6):
        tmax = F(tmax)
        n = 0
        while self.theta < tmax and n < max_phases:
            self.step(tmax)
            n += 1
        return n

    def volume(self):
        return self.vol0 + sum(self.u.values()) * self.theta - self.arrived


FIG4 = [("s", "v", 1, 2), ("s", "w", 1, 2), ("v", "t", 1, 1), ("w", "x", 1, 1), ("x", "t", 1, 1)]

if __name__ == "__main__":
    # Validation: Table 1 of arXiv:2007.07808 (Theorem 4.1 / 4.5 instance, Figure 4).
    S = Sim(FIG4, "t", {"s": 2})
    S.run(60)
    at = {th: (qq, xx) for th, qq, xx in S.log}
    # Figure 4 snapshots (irregular start, k=0)
    T = Sim(FIG4, "t", {"s": 2})
    for th, qvt, qwx in [(2, 1, 0), (3, 2, 0), (F(7, 2), F(3, 2), F(1, 2)), (F(9, 2), F(1, 2), F(3, 2)),
                         (F(11, 2), F(3, 2), F(1, 2)), (F(13, 2), F(5, 2), 0)]:
        T.run(th)
        assert (T.q[2], T.q[3]) == (qvt, qwx), (th, T.q)
    for k in range(1, 14):
        e = F(1, 2**k)
        rows = [  # theta, f+_vt, f+_wx, q_vt, q_wx, f+_sv, f+_sw
            (4*k + e - 1, 0, 2, 2 - e, 1 - e, 2, 0),
            (4*k + e,     2, 0, 1 - e, 2 - e, 2, 0),
            (4*k + e + 1, 2, 0, 2 - e, 1 - e, 0, 2),
            (4*k + 2,     2, 0, 3 - 2*e, 0,   0, 2),  # Table 1 prints 2 - 2^-k here; rows 3 and 5 force 3 - 2^(1-k)
            (4*k + e + 2, 0, 2, 3 - e, 0,     0, 2),
        ]
        for th, fvt, fwx, qvt, qwx, fsv, fsw in rows:
            if th < 0 or (k == 0 and th == 0):
                continue
            qq, xx = at[th]
            assert (xx[2], xx[3], qq[2], qq[3], xx[0], xx[1]) == (fvt, fwx, qvt, qwx, fsv, fsw), (k, th)
    assert max(max(qq) for _, qq, _ in S.log) < 3
    print("Figure 4 / Table 1 reproduced for k=0..13; phases:", len(S.log), "max queue < 3 OK")

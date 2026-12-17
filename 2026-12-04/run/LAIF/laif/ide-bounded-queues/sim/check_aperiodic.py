"""Proposition 7 (PROOFS.md, Section 11): long-run behaviour strictly below the minimum cut on the network of
[2, Theorem 4.5] (FIG4, kappa = 2). Exact computations.
 (a) u = 3/2: the IDE flow is periodic with period 4 from time 3 on, and its queues never become constant.
 (b) u = 9/5: the state at the start of cycle K0 + j is an affine function S(e) of e = (4/9)^j. One cycle of the IDE,
     simulated in exact affine arithmetic for all e in (0, 1] at once (every comparison must have one sign on the
     whole interval), maps S(e) to S(4e/9). Every value of q_vt at a phase boundary is below 52/25 and the cycle
     maxima tend to 52/25, so the flow never reaches a periodic state.
 In both cases the water-filling at the nodes never leaves a free choice (asserted).
Usage: check_aperiodic.py"""
import sys
from fractions import Fraction as F
import ide_sim
from ide_sim import Sim, FIG4

EMAX = F(1)

class Aff:
    __slots__ = ("a", "b")
    def __init__(self, a, b=0):
        if isinstance(a, Aff): a, b = a.a, a.b
        self.a, self.b = F(a), F(b)
    def _c(o): return o if isinstance(o, Aff) else Aff(o)
    def __add__(s, o): o = Aff._c(o); return Aff(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return Aff(-s.a, -s.b)
    def __sub__(s, o): return s + (-Aff._c(o))
    def __rsub__(s, o): return Aff._c(o) - s
    def __mul__(s, o):
        o = Aff._c(o)
        if s.b and o.b: raise ArithmeticError("product of two e-dependent numbers")
        return Aff(s.a * o.a, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = Aff._c(o)
        if o.b: raise ArithmeticError("division by an e-dependent number")
        return Aff(s.a / o.a, s.b / o.a)
    def __rtruediv__(s, o): return Aff._c(o) / s
    # value on (0, EMAX] is affine: its infimum side is a (e -> 0+), the other end a + b EMAX
    def _ends(s): return s.a, s.a + s.b * EMAX
    def _lt0(s): lo, hi = s._ends(); return lo <= 0 and hi < 0 and (s.a < 0 or s.b < 0) or (lo < 0 and hi < 0)
    def _gt0(s): return (-s)._lt0()
    def _le0(s): lo, hi = s._ends(); return lo <= 0 and hi <= 0
    def _ge0(s): return (-s)._le0()
    @staticmethod
    def _decide(yes, no, what, d):
        if yes: return True
        if no: return False
        raise ArithmeticError("%s not uniform on (0, EMAX]: %s + %s e" % (what, d.a, d.b))
    def __lt__(s, o):
        if isinstance(o, float): return o > 0      # only +inf (unreached labels) occurs
        d = s - Aff._c(o); return Aff._decide(d._lt0(), d._ge0(), "<", d)
    def __le__(s, o):
        if isinstance(o, float): return o > 0
        d = s - Aff._c(o); return Aff._decide(d._le0(), d._gt0(), "<=", d)
    def __gt__(s, o): return False if isinstance(o, float) and o > 0 else Aff._c(o) < s
    def __ge__(s, o): return False if isinstance(o, float) and o > 0 else Aff._c(o) <= s
    def __eq__(s, o):
        if isinstance(o, float): return False
        d = s - Aff._c(o)
        return Aff._decide(d.a == 0 and d.b == 0, d._lt0() or d._gt0(), "==", d)
    def __ne__(s, o): return not s == o
    def __hash__(s): return hash((s.a, s.b))
    def __repr__(s): return "%s%+s e" % (s.a, s.b) if s.b else str(s.a)



_split = Sim.split


def split_no_choice(self, b, act, dl):
    lam, x = _split(self, b, act, dl)
    lo = {i: (dl[self.E[i][1]] - 1 if self.q[i] > 0 else dl[self.E[i][1]]) for i in act}
    ties = [i for i in act if lo[i] == lam and self.q[i] == 0]
    forced = sum(self.E[i][3] * (lam - lo[i]) + (0 if self.q[i] > 0 else self.E[i][3]) for i in act if lo[i] < lam)
    assert not (b - forced > 0 and len(ties) > 1), "free choice in the water-filling"
    return lam, x


Sim.split = split_no_choice


def part_a():
    S = Sim(FIG4, "t", {"s": F(3, 2)}); S.run(60)
    L = [(th, q, x) for th, q, x in S.log]
    start = next(n for n, (th, _, _) in enumerate(L) if th == 3)
    end = next(n for n, (th, _, _) in enumerate(L) if th == 7)
    per = end - start
    for n in range(start, len(L) - per):     # the phase sequence repeats with period 4 (transit times 1 < 4)
        assert L[n + per][0] - L[n][0] == 4 and L[n + per][1:] == L[n][1:]
    assert any(L[n][2][2] != L[n][2][0] for n in range(start, end)) and len({L[n][1] for n in range(start, end)}) > 1
    print("(a) u = 3/2: periodic with period 4 from time 3 on (%d phases per period), queues not constant" % per)


def part_b(K0=3):
    u, R = F(9, 5), F(4, 9)
    S = Sim(FIG4, "t", {"s": u})
    snaps, prev = [], False
    while len(snaps) < K0 + 2:
        S.step()
        now = S.log[-1][2][0] > 0
        if now and not prev and len(S.log) > 1:
            th = S.log[-1][0]
            snaps.append((th, list(S.log[-1][1]), [[(st - th, r) for st, r in h] for h in S.hist]))
        prev = now
    (t0, q0, h0), (t1, q1, h1) = snaps[K0], snaps[K0 + 1]
    assert [len(h) for h in h0] == [len(h) for h in h1]

    def fit(x0, x1):
        B = (x0 - x1) / (1 - R); return Aff(x0 - B, B)

    def state(scale):
        sub = lambda z: Aff(z.a, z.b * scale)
        q = [sub(fit(a, b)) for a, b in zip(q0, q1)]
        hist = [[(sub(fit(sa, sb)) if sa > -10**8 else Aff(sa), sub(fit(ra, rb))) for (sa, ra), (sb, rb) in zip(ha, hb)]
                for ha, hb in zip(h0, h1)]
        return q, hist

    def recent(hist):
        return [h[max(j for j in range(len(h)) if h[j][0] <= -tau):] for h, (_, _, tau, _) in zip(hist, FIG4)]

    T = Sim(FIG4, "t", {"s": u})
    T.q, T.hist = state(F(1))
    T.theta, T.u = Aff(0), {v: Aff(r) for v, r in T.u.items()}
    T.E = [(v, w, Aff(tau), Aff(nu)) for v, w, tau, nu in T.E]
    n = 0
    while True:
        T.step(); n += 1
        if len(T.log) > 1 and T.log[-1][2][0] > 0 and T.log[-2][2][0] == 0:
            break
        assert n < 30
    th_end = T.log[-1][0]
    qn, hn = state(R)
    assert all(a == b for a, b in zip(T.log[-1][1], qn))
    for a, b in zip(recent([[(st - th_end, r) for st, r in h] for h in T.hist]), recent(hn)):
        assert len(a) == len(b) and a[0][1] == b[0][1] and all(x == y for x, y in zip(a[1:], b[1:]))
    qvt = [q[2] for _, q, _ in T.log[:-1]]
    assert all(v < F(52, 25) for v in qvt) and any(v.a == F(52, 25) and v.b < 0 for v in qvt)
    print("(b) u = 9/5: one cycle (%d phases, length %s) maps S(e) to S(4e/9) for all e in (0, 1];" % (n - 1, th_end),
          "q_vt < 52/25 with cycle maxima 52/25 - c e, c > 0, so no periodic state")


if __name__ == "__main__":
    part_a()
    part_b()

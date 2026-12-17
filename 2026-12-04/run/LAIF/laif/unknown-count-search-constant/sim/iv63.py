"""Vectorized interval arithmetic over numpy arrays, outward rounded by one ulp after every IEEE operation
(+, -, *, 1/x and sqrt are correctly rounded in IEEE 754, so the enclosures are rigorous), and forward-mode
derivatives in (tau, s) with interval values (AD) for centred forms. No libm functions are used."""
import numpy as np
INF = np.inf
def dn(x): return np.nextafter(x, -INF)
def up(x): return np.nextafter(x, INF)

class I:
    __slots__ = ("lo", "hi")
    def __init__(s, lo, hi=None):
        lo = np.asarray(lo, float); hi = lo if hi is None else np.asarray(hi, float)
        s.lo, s.hi = np.broadcast_arrays(lo, hi)
    @staticmethod
    def c(x): return x if isinstance(x, I) else I(x)
    def __add__(s, o): o = I.c(o); return I(dn(s.lo + o.lo), up(s.hi + o.hi))
    __radd__ = __add__
    def __neg__(s): return I(-s.hi, -s.lo)
    def __sub__(s, o): o = I.c(o); return I(dn(s.lo - o.hi), up(s.hi - o.lo))
    def __rsub__(s, o): return I.c(o) - s
    def __mul__(s, o):
        o = I.c(o)
        with np.errstate(invalid="ignore"):
            p = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        p = [np.where(np.isnan(x), 0.0, x) for x in p]          # 0 * inf (only in unbounded tails) -> 0
        return I(dn(np.minimum.reduce(p)), up(np.maximum.reduce(p)))
    __rmul__ = __mul__
    def sq(s):
        a = np.minimum(np.abs(s.lo), np.abs(s.hi)); b = np.maximum(np.abs(s.lo), np.abs(s.hi))
        a = np.where((s.lo <= 0) & (s.hi >= 0), 0.0, a); return I(dn(a * a), up(b * b))
    def recip_pos(s):
        assert (s.lo > 0).all(); return I(dn(1 / s.hi), up(1 / s.lo))
    def sqrt_pos(s):
        assert (s.lo >= 0).all(); return I(dn(np.sqrt(s.lo)), up(np.sqrt(s.hi)))
    def hull(s, o): o = I.c(o); return I(np.minimum(s.lo, o.lo), np.maximum(s.hi, o.hi))

class AD:
    """value and partial derivatives in (tau, s), all intervals"""
    __slots__ = ("v", "t", "s")
    def __init__(a, v, t, s): a.v, a.t, a.s = v, t, s
    @staticmethod
    def c(x): return x if isinstance(x, AD) else AD(I.c(x), I(0.0), I(0.0))
    def __add__(a, b): b = AD.c(b); return AD(a.v + b.v, a.t + b.t, a.s + b.s)
    __radd__ = __add__
    def __sub__(a, b): b = AD.c(b); return AD(a.v - b.v, a.t - b.t, a.s - b.s)
    def __rsub__(a, b): return AD.c(b) - a
    def __neg__(a): return AD(-a.v, -a.t, -a.s)
    def __mul__(a, b):
        if isinstance(b, (float, int)): return AD(a.v * b, a.t * b, a.s * b)
        b = AD.c(b); return AD(a.v * b.v, a.t * b.v + a.v * b.t, a.s * b.v + a.v * b.s)
    __rmul__ = __mul__
    def recip_pos(a):
        r = a.v.recip_pos(); r2 = r.sq(); return AD(r, -(a.t * r2), -(a.s * r2))

def selftest():
    rng = np.random.default_rng(1)
    a = rng.uniform(-3, 3, 1000); b = a + rng.uniform(0, 1, 1000); x = I(a, b)
    for _ in range(20):
        p = rng.uniform(a, b)
        z = (x * x - x).sq(); v = (p * p - p) ** 2; assert ((v >= z.lo) & (v <= z.hi)).all()
        y = (x.sq() + 1).sqrt_pos(); w = np.sqrt(p * p + 1); assert ((w >= y.lo) & (w <= y.hi)).all()
        r = (x.sq() + 0.5).recip_pos(); w = 1 / (p * p + 0.5); assert ((w >= r.lo) & (w <= r.hi)).all()
    print("iv63 selftest ok")

class AD2:
    """value, gradient and Hessian in (tau, s), all intervals: v, t, s, tt, ts, ss"""
    __slots__ = ("v", "t", "s", "tt", "ts", "ss")
    def __init__(a, v, t, s, tt, ts, ss): a.v, a.t, a.s, a.tt, a.ts, a.ss = v, t, s, tt, ts, ss
    @staticmethod
    def c(x):
        if isinstance(x, AD2): return x
        z = I(0.0); return AD2(I.c(x), z, z, z, z, z)
    @staticmethod
    def var(lo, hi, which):
        z, o = I(0.0), I(1.0)
        return AD2(I(lo, hi), o if which == 0 else z, o if which == 1 else z, z, z, z)
    def __add__(a, b): b = AD2.c(b); return AD2(a.v + b.v, a.t + b.t, a.s + b.s, a.tt + b.tt, a.ts + b.ts, a.ss + b.ss)
    __radd__ = __add__
    def __neg__(a): return AD2(-a.v, -a.t, -a.s, -a.tt, -a.ts, -a.ss)
    def __sub__(a, b): return a + (-AD2.c(b))
    def __rsub__(a, b): return AD2.c(b) + (-a)
    def __mul__(a, b):
        if isinstance(b, (float, int)): return AD2(a.v * b, a.t * b, a.s * b, a.tt * b, a.ts * b, a.ss * b)
        b = AD2.c(b)
        return AD2(a.v * b.v, a.t * b.v + a.v * b.t, a.s * b.v + a.v * b.s,
                   a.tt * b.v + 2.0 * (a.t * b.t) + a.v * b.tt, a.ts * b.v + a.t * b.s + a.s * b.t + a.v * b.ts,
                   a.ss * b.v + 2.0 * (a.s * b.s) + a.v * b.ss)
    __rmul__ = __mul__
    def _chain(a, g, g1, g2):
        """compose a scalar function with value g, derivatives g1, g2 (intervals at a.v)"""
        return AD2(g, g1 * a.t, g1 * a.s, g2 * a.t.sq() + g1 * a.tt, g2 * (a.t * a.s) + g1 * a.ts, g2 * a.s.sq() + g1 * a.ss)
    def recip_pos(a):
        r = a.v.recip_pos(); r2 = r.sq(); return a._chain(r, -r2, 2.0 * (r2 * r))
    def sqrt_pos(a):
        g = a.v.sqrt_pos(); ig = g.recip_pos(); return a._chain(g, 0.5 * ig, -0.25 * (ig * ig.sq()))

def selftest2():
    f = lambda t, s: np.sqrt((1 + t * s) / (0.5 + t * t)) * (t + s) ** 2
    def F(t, s): return (((1.0 + t * s) * (0.5 + t * t).recip_pos()).sqrt_pos()) * ((t + s) * (t + s))
    t0, s0, h = 0.7, 0.2, 1e-4
    r = F(AD2.var(t0, t0, 0), AD2.var(s0, s0, 1))
    num = {"t": (f(t0 + h, s0) - f(t0 - h, s0)) / (2 * h), "s": (f(t0, s0 + h) - f(t0, s0 - h)) / (2 * h),
           "tt": (f(t0 + h, s0) - 2 * f(t0, s0) + f(t0 - h, s0)) / h ** 2, "ss": (f(t0, s0 + h) - 2 * f(t0, s0) + f(t0, s0 - h)) / h ** 2,
           "ts": (f(t0 + h, s0 + h) - f(t0 + h, s0 - h) - f(t0 - h, s0 + h) + f(t0 - h, s0 - h)) / (4 * h * h)}
    for k, v in num.items():
        x = getattr(r, k); assert abs((x.lo + x.hi) / 2 - v) < 1e-5 * max(1, abs(v)), (k, x.lo, v)
    print("AD2 selftest ok")
if __name__ == "__main__": selftest(); selftest2()

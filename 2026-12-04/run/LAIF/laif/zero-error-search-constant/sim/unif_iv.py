"""vectorized interval arithmetic over numpy arrays, outward rounded (one ulp after each IEEE op; 1e-13 for libm cos/arccos)"""
import numpy as np
INF=np.inf
def dn(x): return np.nextafter(x,-INF)
def up(x): return np.nextafter(x,INF)
class I:
    __slots__=("lo","hi")
    def __init__(s,lo,hi=None):
        lo=np.asarray(lo,float); hi=lo if hi is None else np.asarray(hi,float)
        s.lo,s.hi=np.broadcast_arrays(lo,hi)
    def __add__(s,o):
        o=o if isinstance(o,I) else I(o); return I(dn(s.lo+o.lo),up(s.hi+o.hi))
    __radd__=__add__
    def __neg__(s): return I(-s.hi,-s.lo)
    def __sub__(s,o):
        o=o if isinstance(o,I) else I(o); return I(dn(s.lo-o.hi),up(s.hi-o.lo))
    def __rsub__(s,o): return I(o)-s
    def __mul__(s,o):
        o=o if isinstance(o,I) else I(o)
        p=[s.lo*o.lo,s.lo*o.hi,s.hi*o.lo,s.hi*o.hi]
        return I(dn(np.minimum.reduce(p)),up(np.maximum.reduce(p)))
    __rmul__=__mul__
    def sq(s):
        a=np.minimum(np.abs(s.lo),np.abs(s.hi)); b=np.maximum(np.abs(s.lo),np.abs(s.hi))
        a=np.where((s.lo<=0)&(s.hi>=0),0.0,a); return I(dn(a*a),up(b*b))
    def recip_pos(s):
        assert (s.lo>0).all(); return I(dn(1/s.hi),up(1/s.lo))
def cosI(x):
    """exact range of cos on [x.lo, x.hi] (x >= 0), widened"""
    lo,hi=x.lo,x.hi; cl,ch=np.cos(lo),np.cos(hi)
    mn=np.minimum(cl,ch); mx=np.maximum(cl,ch)
    k1=np.ceil(lo/np.pi-1e-12); k2=np.floor(hi/np.pi+1e-12)    # multiples of pi possibly inside
    has=k2>=k1
    even=has&((k2>k1)|(k1%2==0)); odd=has&((k2>k1)|(k1%2==1))
    mx=np.where(even,1.0,mx); mn=np.where(odd,-1.0,mn)
    return I(np.maximum(mn-1e-13,-1.0),np.minimum(mx+1e-13,1.0))
def selftest():
    rng=np.random.default_rng(1)
    a=rng.uniform(-3,3,1000); b=a+rng.uniform(0,1,1000); x=I(a,b)
    for _ in range(20):
        p=rng.uniform(a,b); y=cosI(I(np.abs(a),np.abs(a)+b-a)); q=np.abs(a)+(p-a)
        assert ((np.cos(q)>=y.lo)&(np.cos(q)<=y.hi)).all()
        z=(x*x-x).sq(); v=(p*p-p)**2; assert ((v>=z.lo)&(v<=z.hi)).all()
    print("iv selftest ok")
if __name__=="__main__": selftest()

"""exact cost constant of a design: c' = (int_0^te m0 + m0(te)/r) / ((pi/4) H_2), m0 = 1 - x^p H(x), x = tau/te; and the extra
additive term eps = (s0^(p-1)/te^p)(te + 1/r) sum|h_k|; plus the crossover with the sequential lower bound"""
import json, sys
from fractions import Fraction as Fr
from math import asin, sqrt, pi, floor
def cheb_to_power(c):
    """coefficients in x of sum c_k T_k(2x - 1)"""
    T0=[Fr(1)]; T1=[Fr(-1),Fr(2)]; Ts=[T0,T1]
    for k in range(1,len(c)-1):
        a=[Fr(0)]+[4*v for v in Ts[k]]                       # T_{k+1} = 4x T_k - 2 T_k - T_{k-1}
        a=[x-2*y for x,y in zip(a,Ts[k]+[Fr(0)])]; a=[x-y for x,y in zip(a,Ts[k-1]+[Fr(0)]*(len(a)-len(Ts[k-1])))]
        Ts.append(a)
    out=[Fr(0)]*len(c)
    for ck,Tk in zip(c,Ts):
        for j,v in enumerate(Tk): out[j]+=Fr(ck)*v
    return out
def cprime(A):
    te=1/Fr(A.get("ite",1/A["te"])); r=Fr(A["r"]); p=A["p"]; P=cheb_to_power(A["h"])
    integ=te*(1-sum(v/(p+j+1) for j,v in enumerate(P)))
    me=1-sum(Fr(x) for x in A["h"])
    num=integ+me/r
    PI_LO=Fr(314159265358979,10**14); SQ2_LO=Fr(141421356237309,10**14)     # pi > PI_LO, sqrt2 > SQ2_LO
    unit_lo=PI_LO/4*(1+1/SQ2_LO*0+Fr(1)/Fr(141421356237310,10**14))      # H_2 = 1 + 1/sqrt2 > 1 + 1/1.41421356237310
    return num, num/unit_lo
if __name__=="__main__":
    A=json.load(open(sys.argv[1])); s0=float(sys.argv[2]) if len(sys.argv)>2 else 1/32
    # self-check of the conversion
    import numpy as np; from numpy.polynomial import chebyshev as Ch
    P=cheb_to_power(A["h"]); xs=np.linspace(0,1,7); assert np.allclose([float(sum(v*Fr(x)**j for j,v in enumerate(P))) for x in xs],Ch.chebval(2*xs-1,A["h"]))
    num,c=cprime(A)
    eps=(s0**(A["p"]-1)/A["te"]**A["p"])*(A["te"]+1/A["r"])*sum(abs(x) for x in A["h"])
    print("int m0 + m0(te)/r = %.8f, c' <= %.6f (rounded up), extra additive eps <= %.2e"%(float(num),float(c)+1e-6,eps))
    UNIT=pi/4*(1+2**-.5)
    for N in [2**j for j in range(10,40)]:
        th1=asin(1/sqrt(floor(N/2))); th2=asin(1/sqrt(N-1))
        seq=(pi/4+0.5-th1)/(2*th1)+(pi/4+0.5-th2)/(2*th2)
        ub=float(c)*UNIT*sqrt(N)+1+eps
        if ub<seq: print("UB < every sequential strategy from N = %d on the 2^j grid (UB %.3f, seq LB %.3f)"%(N,ub,seq)); break

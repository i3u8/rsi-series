"""smallest N1 such that for every N >= N1: c' (pi/4) sqrt(N) H_2 + 1 + eps < sequential lower bound (Thm 1 + Cor 2):
seq(N) = (pi/4 + 1/2 - th1)/(2 th1) + (pi/4 + 1/2 - th2)/(2 th2), th1 = asin(1/sqrt(floor(N/2))), th2 = asin(1/sqrt(N-1)).
For N > 10^7: asin x <= x/sqrt(1-x^2) gives seq >= (pi/4+1/2)(sqrt(M-1) + sqrt(N-2))/2 - 1, M - 1 >= (N-3)/2, which beats the
UB for all N >= 10^7 once it does at N = 10^7 (difference ~ (0.8183 - c') U sqrt N - O(1), increasing)."""
import sys
from math import asin, sqrt, pi, floor
def seq(N):
    th1=asin(1/sqrt(floor(N/2))); th2=asin(1/sqrt(N-1))
    return (pi/4+0.5-th1)/(2*th1)+(pi/4+0.5-th2)/(2*th2)
def run(c,eps=1e-6,Nmax=10**7):
    U=pi/4*(1+2**-.5); last_bad=None
    for N in range(64,Nmax+1):
        if c*U*sqrt(N)+1+eps>=seq(N)*(1-1e-12): last_bad=N
    # tail: explicit lower bound, its slope in sqrt N is (pi/4+1/2)(1/sqrt2+1)/2 = 0.8183 U > c U
    lb=lambda N:(pi/4+0.5)*(sqrt((N-3)/2)+sqrt(N-2))/2-1
    assert lb(Nmax)>c*U*sqrt(Nmax)+1+eps and (pi/4+0.5)*(2**-.5+1)/2>c*U
    return last_bad+1
if __name__=="__main__": print("UB below every sequential strategy for all N >=",run(float(sys.argv[1])))

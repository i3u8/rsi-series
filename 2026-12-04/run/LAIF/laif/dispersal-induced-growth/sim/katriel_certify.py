"""Certified counterexample: the critical curve omega_c(m) of dispersal-induced growth (two sinks, x' = (R(omega t)
+ m L) x, L = [[-1, 1], [1, -1]]) is not concave, so the growth region {omega < omega_c(m)} is not convex.
Profiles: piecewise constant (data trial45.npz, L rescaled to the standard Laplacian), then a continuous version
by linear ramps of width delta at every jump. Interval arithmetic (mpmath.iv) for the sign of Lambda = log rho / period
at three points; the ramp changes Lambda by at most (1/2pi) * sum over jumps of |jump| * delta (comparison)."""
import numpy as np
from mpmath import iv, mp
iv.prec = 120
r = np.array([[-1.548033975510687, 0.9577802471515718, -1.22801705961744, 0.6600464697928875, -3.6824833378974864, 1.6585509567925654, 1.8365844537629685], [1.519955533411835, 1.7614456115135082, 4.673901900623805, -0.7335895265466901, -0.3937135833531251, -0.7550128586135871, 0.5831393867062261]])
tau = np.array([0.09993874015179198, 0.9491505126652018, 0.05171544148093882, 1.9688641595877758, 2.009863945102216, 1.1958262171122167, 0.007826291079444046])
Ls = np.array([[-0.853440200918664, 0.853440200918664], [0.853440200918664, -0.853440200918664]])
c = Ls[0, 1]                                  # L = c * standard Laplacian, so m_std = c * m
twopi = 2*iv.pi

def rho_iv(m, w):
    """Interval for rho(Phi) of the piecewise-constant system with standard L, dispersal m, frequency w."""
    P = [[iv.mpf(1), iv.mpf(0)], [iv.mpf(0), iv.mpf(1)]]
    for k in range(r.shape[1]):
        p, s, t = iv.mpf(float(r[0, k])) - m, iv.mpf(float(r[1, k])) - m, iv.mpf(float(tau[k]))/w
        cc, h = (p + s)/2, (p - s)/2; d = iv.sqrt(h*h + m*m)
        e, ep, em = iv.exp(cc*t), iv.exp(d*t), iv.exp(-d*t); ch, sh = (ep + em)/2, (ep - em)/(2*d)
        E = [[e*(ch + sh*h), e*sh*m], [e*sh*m, e*(ch - sh*h)]]
        P = [[sum(E[i][l]*P[l][j] for l in range(2)) for j in range(2)] for i in range(2)]
    tr = P[0][0] + P[1][1]; det = P[0][0]*P[1][1] - P[0][1]*P[1][0]
    return (tr + iv.sqrt(tr*tr - 4*det))/2

def Lam_iv(m, w):
    return w/twopi*iv.log(rho_iv(m, w))

# three dispersal rates (standard L) in the region where omega_c bends upward, and test frequencies
ms = [c*f*2.014087193077909 for f in (0.86, 0.895, 0.93)]
ms = [iv.mpf(float(x)) for x in ms]
ms[1] = (ms[0] + ms[2])/2                     # exact midpoint
# float estimates of omega_c from the scan
import sys
sys.argv = ['x']; exec(open('concavity_scan.py').read().split('rng = np.random.default_rng')[0])
Lst = np.array([[-1.0, 1.0], [1.0, -1.0]])
wc = [omc(r, tau, Lst, float(mm.mid)) for mm in ms]
d2 = wc[0] + wc[2] - 2*wc[1]
print("omega_c at the three rates:", wc, " second difference:", d2)
assert d2 > 0
w1, w3 = wc[0] - d2/4, wc[2] - d2/4           # just inside the growth region
w2 = (w1 + w3)/2                              # = mean - d2/4 > omega_c(m2) by d2/4
L1, L3 = Lam_iv(ms[0], iv.mpf(float(w1))), Lam_iv(ms[2], iv.mpf(float(w3)))
L2 = Lam_iv(ms[1], (iv.mpf(float(w1)) + iv.mpf(float(w3)))/2)
print("Lambda intervals:", L1, L2, L3)
assert L1.a > 0 and L3.a > 0 and L2.b < 0     # certified: omega_c(m1) > w1, omega_c(m3) > w3, omega_c(m2) < (w1+w3)/2
margin = min(L1.a, L3.a, -L2.b)
# continuous profile: ramps of width delta at each of the K jumps of (r_1, r_2); comparison bound
jumps = np.abs(np.roll(r, -1, axis=1) - r).max(0).sum()
delta = float(margin)*np.pi/jumps             # error <= jumps*delta/(2pi) = margin/2
print("certified margin", float(margin), "-> ramp width delta =", delta, "(min season length", tau.min(), ")")
assert delta < tau.min()/2
# sinks and chi > 0 survive the ramps (changes of the means are at most jumps*delta/(2pi))
rbar = r @ tau/(2*np.pi); chi = r.max(0) @ tau/(2*np.pi); slack = jumps*delta/(2*np.pi)
print("means", rbar, "chi", chi)
assert (rbar + slack < 0).all() and chi - slack > 0
print("certified: omega_c(m2) < (omega_c(m1) + omega_c(m3))/2 for the continuous profile")

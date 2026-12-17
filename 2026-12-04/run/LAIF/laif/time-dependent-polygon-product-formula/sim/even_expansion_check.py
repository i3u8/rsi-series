# Small checks for td_proof.md (1 core). No full polygon circuit here.
import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import expm
np.set_printoptions(precision=3, suppress=False)

f = lambda s: 1 - np.exp(1 - np.exp(s))
g = lambda s: np.exp(1 + s - np.exp(s))

# (i) region f(D), D = 1/4-neighbourhood of [0,inf): distance of f(u) from [0,1], sup|g|
ss = np.linspace(0, 6, 2401); th = np.linspace(0, 2*np.pi, 721)
U_ = ss[:, None] + 0.25*np.exp(1j*th)[None, :]
F = f(U_); dist = np.abs(F - np.clip(F.real, 0, 1))
print("c1 = sup dist(f(D),[0,1]) ~", dist.max(), " sup|g| on D ~", np.abs(g(U_)).max())
assert dist.max() < np.exp(0.25)

# time-dependent 2-generator example, 4x4, analytic in t
rng = np.random.default_rng(1)
def herm(n):
    A = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)); A = A + A.conj().T
    return A/np.linalg.norm(A, 2)
A0, A1, B0, B1 = herm(4), herm(4), herm(4), herm(4)
om = 1.3
HA  = lambda t: A0*np.cos(om*t) + 0.7*A1*np.sin(om*t)
HB  = lambda t: B0/(1 + 0.5*t) + 0.5*B1*np.cos(2*om*t)
dHA = lambda t: om*(-A0*np.sin(om*t) + 0.7*A1*np.cos(om*t))
dHB = lambda t: -0.5*B0/(1 + 0.5*t)**2 - om*B1*np.sin(2*om*t)

def evolve(gen, s0, s1):  # dW/ds = gen(s) W
    rhs = lambda s, y: (gen(s) @ y.reshape(4, 4)).ravel()
    sol = solve_ivp(rhs, (s0, s1), np.eye(4, dtype=complex).ravel(), method="DOP853", rtol=1e-13, atol=1e-14)
    return sol.y[:, -1].reshape(4, 4)

Uex = evolve(lambda t: -1j*(HA(t) + HB(t)), 0.0, 1.0)

def stage(s, d):  # midpoint-frozen Strang stage over [s, s+d]
    mu = s + d/2; t = f(mu); w = d*g(mu)
    eA = expm(-0.5j*w*HA(t)); return eA @ expm(-1j*w*HB(t)) @ eA

def Qinf(d, smax=4.2):   # 1-f(4.2) ~ 3e-29
    W = np.eye(4, dtype=complex)
    for k in range(int(np.ceil(smax/d))):
        W = stage(k*d, d) @ W
    return W

# (ii) even expansion of Q_inf(d) U^-1 = I + d^2 E2 + d^4 E4 + ...
ds = [0.08, 0.04, 0.02, 0.01]
R = [(Qinf(d) @ Uex.conj().T - np.eye(4))/d**2 for d in ds]
d1 = [np.linalg.norm(R[i] - R[i+1], 2) for i in range(3)]
print("||E2-estimate differences||:", d1, "ratios", d1[0]/d1[1], d1[1]/d1[2])
assert abs(d1[0]/d1[1] - 4) < 0.3 and abs(d1[1]/d1[2] - 4) < 0.3   # 4 = even (d^4 next), 2 would be odd
# eliminate d^2 and d^4 by Richardson: remainder must scale like d^6 (no d^3, d^5 terms)
E = [Qinf(d) @ Uex.conj().T - np.eye(4) for d in ds]
r4 = [ (4*E[i+1] - E[i])/3 for i in range(3)]          # kills d^2 ; leading d^4 * (-1/4)
r6 = [ (16*r4[i+1] - r4[i])/15 for i in range(2)]      # kills d^4 ; leading d^6
n6 = [np.linalg.norm(x, 2) for x in r6]
print("after removing d^2,d^4:", n6, "ratio", n6[0]/n6[1], "(64 expected)")
assert 40 < n6[0]/n6[1] < 90

# (iii) Lemma 9' at q=2: stage vs evolution under M + d^2 K3,  K3 = p3(MA,MB) - M''/24 + [M,M']/12
MA  = lambda s: -1j*g(s)*HA(f(s));  MB = lambda s: -1j*g(s)*HB(f(s))
gp  = lambda s: (1 - np.exp(s))*g(s)
dMA = lambda s: -1j*(gp(s)*HA(f(s)) + g(s)**2*dHA(f(s)))
dMB = lambda s: -1j*(gp(s)*HB(f(s)) + g(s)**2*dHB(f(s)))
M   = lambda s: MA(s) + MB(s);  dM = lambda s: dMA(s) + dMB(s)
def d2M(s, e=1e-4): return (dM(s + e) - dM(s - e))/(2*e)
c = lambda X, Y: X @ Y - Y @ X
def K3(s):
    a, b = MA(s), MB(s)
    return -c(a, c(a, b))/24 - c(b, c(a, b))/12 - d2M(s)/24 + c(M(s), dM(s))/12
s0 = 0.3; errs = []; errs0 = []
for d in [0.2, 0.1, 0.05]:
    Om = evolve(lambda s: M(s) + d**2*K3(s), s0, s0 + d)
    errs.append(np.linalg.norm(stage(s0, d) - Om, 2))
    errs0.append(np.linalg.norm(stage(s0, d) - evolve(M, s0, s0 + d), 2))
print("stage - Omega_{2,s}:", errs, "ratios", errs[0]/errs[1], errs[1]/errs[2], "(32 expected)")
print("stage - exact      :", errs0, "ratios", errs0[0]/errs0[1], errs0[1]/errs0[2], "(8 expected)")
assert 24 < errs[1]/errs[2] < 40 and 6.5 < errs0[1]/errs0[2] < 9.5
print("all checks passed")

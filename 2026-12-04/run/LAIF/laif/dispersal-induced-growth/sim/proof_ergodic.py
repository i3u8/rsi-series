"""Checks of Theorem G of the README (slow, general ergodic environments). Environment: a phase phi on the circle
moving at speed +5 or -5, the direction flipping at rate 1 (a piecewise deterministic Markov process, uniform
invariant law). Two patches, g = cos(phi), r1 = g - c, r2 = -g - c.
Example 1 (dispersal leads into the better patch): rate 2 -> 1 is m (g + 1/2)_+, rate 1 -> 2 is m (1/2 - g)_+, so the
matrix is reducible where |g| > 1/2 (two thirds of the time) but the dominant patch is reachable from both patches:
prediction lim Lambda^T = mean of lambda_max over phi.
Example 2 (one-way migration 1 -> 2 at rate m): prediction max(mean r1 - m, mean r2) = -c, below the mean of lambda_max.
One core, about 30 s."""
import numpy as np

c, m = 0.2, 0.6

def A1(g):
    a21, a12 = m*max(g + 0.5, 0.0), m*max(0.5 - g, 0.0)     # a21: 2 -> 1, a12: 1 -> 2
    return np.array([[g - c - a12, a21], [a12, -g - c - a21]])

def A2(g):
    return np.array([[g - c - m, 0.0], [m, -g - c]])

def lmax(A):
    return max(np.linalg.eigvals(A).real)

phis = (np.arange(20000) + 0.5)*2*np.pi/20000
pred1 = np.mean([lmax(A1(np.cos(p))) for p in phis])
mean_lmax2 = np.mean([lmax(A2(np.cos(p))) for p in phis])
pred2 = max(-c - m, -c)

def simulate(Af, T, U, seed, du_T=0.02):
    """log|y(U)|/(T U) for y' = T A(phi_u) y; step in T-time du_T, exact 2x2 exponential per step. Also returns the
    predictions along the same path (common random numbers): the time average of lambda_max, and for one-way
    migration max over r of [int_0^r (r1 - m) + int_r^U r2]/U."""
    rng = np.random.default_rng(seed)
    du = du_T/T; nsteps = int(U/du)
    phi, s, logn = rng.uniform(0, 2*np.pi), 1.0, 0.0
    y = np.array([0.5, 0.5]); lm, c1, c2 = 0.0, [0.0], [0.0]
    flips = rng.random(nsteps) < du                 # direction flips at rate 1 in u-time
    for k in range(nsteps):
        g = np.cos(phi); A = Af(g)
        lm += lmax(A)*du; c1.append(c1[-1] + (g - c - m)*du); c2.append(c2[-1] + (-g - c)*du)
        # exact exponential of a 2x2 matrix
        tr, det = A[0, 0] + A[1, 1], A[0, 0]*A[1, 1] - A[0, 1]*A[1, 0]
        h = tr/2; d2 = h*h - det; d = np.sqrt(abs(d2))
        x = d*du_T
        if d2 > 1e-14:   f0, f1 = np.cosh(x), np.sinh(x)/d
        elif d2 < -1e-14: f0, f1 = np.cos(x), np.sin(x)/d
        else:            f0, f1 = 1.0, du_T
        E = np.exp(h*du_T)*((f0 - h*f1)*np.eye(2) + f1*A)
        y = E @ y; n = y.sum(); logn += np.log(n); y /= n
        phi += 5.0*s*du
        if flips[k]: s = -s
    c1, c2 = np.array(c1), np.array(c2)
    return logn/(T*U), lm/U, np.max(c1 + c2[-1] - c2)/U

print(f"Example 1: prediction {pred1:.4f}")
r1 = [(T, *simulate(A1, T, 120.0, 1)) for T in (10, 40, 160)]
for T, v, p, _ in r1: print(f"  T = {T:4d}: {v:.4f}, path average of lambda_max {p:.4f}, diff {v - p:+.4f}")
print(f"Example 2: prediction {pred2:.4f}, mean of lambda_max {mean_lmax2:.4f}")
r2 = [(T, *simulate(A2, T, 120.0, 2)) for T in (10, 40, 160)]
for T, v, p, q in r2: print(f"  T = {T:4d}: {v:.4f}, path prediction {q:.4f}, diff {v - q:+.4f}; path average of lambda_max {p:.4f}")
e1 = [abs(v - p) for _, v, p, _ in r1]; e2 = [abs(v - q) for _, v, _, q in r2]
assert e1[-1] < 0.01 and e1[0] > e1[1] > e1[2]
assert e2[-1] < 0.01 and min(p - v for _, v, p, _ in r2) > 0.2
print("all asserts pass")

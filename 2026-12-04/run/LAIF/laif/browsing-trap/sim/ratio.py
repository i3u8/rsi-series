"""Two tree species in the browsing trap (trap.py), equal number k of height classes.
With t = s^(1/k) (s = free space) and the satiated browse level Psi = a D / (1 + a h sum pi_j N_j), species i
grows from rare iff  A_i t - B_i > mu Psi,  A_i = (e f_i g_i^k / mC_i)^(1/k) / pi_i,  B_i = (g_i + m) / pi_i.
A resident monoculture i sits on its own line, mu Psi = A_i t_i - B_i, so species j invades it iff
  (A_j - A_i) t_i > B_j - B_i.
Check: the sign of this margin against ODE invasion runs; and the switch density D_i(C = 1 - t*^k), where the two
lines cross at t*, against the invasion outcome on both sides of it."""
import sys
import numpy as np
from trap import make, settle

def branch_D(C, f, g, mC, pi, k, a, h, mu, m, e):
    O = ((1 - C)*e*f*g**k/mC)**(1/k)
    phi = (O - g - m)/mu
    N = f*C*(1 - C)/O*sum((g/O)**c for c in range(k))
    return phi*(1 + a*h*pi*N)/(a*pi)

rng = np.random.default_rng(int(sys.argv[1])); trials = int(sys.argv[2])
k, a, mu, m, e = 4, 1.0, 1.0, 0.05, 0.05
agree = dis = unclear = 0; sw_ok = sw_bad = sw_rising = sw_rising_flip = 0
for _ in range(trials):
    f = np.exp(rng.uniform(np.log(1), np.log(6), 2)); g = rng.uniform(0.3, 0.8, 2)
    mC = rng.uniform(0.01, 0.04, 2); pi = np.exp(rng.uniform(np.log(0.2), np.log(2), 2)); h = rng.uniform(0, 20)
    par = (f, g, mC, pi, k, a, h, mu, m, e); rhs, S = make(par)
    A = (e*f*g**k/mC)**(1/k)/pi; B = (g + m)/pi
    tstar = (B[1] - B[0])/(A[1] - A[0])
    def mono(i, D):
        y = np.zeros(2*k + 2); y[i*k:(i+1)*k] = 1.0; y[2*k + i] = 0.6
        y = settle(rhs, y, D, T=20000); return y
    def invades(i, D):
        y = mono(i, D)
        if y[2*k + i] < 1e-3: return None, None
        j = 1 - i; y = y.copy(); y[2*k + j] = 1e-7
        yT = settle(rhs, y, D, T=4000)
        r = np.log(yT[2*k + j]/1e-7)
        t = (1 - y[2*k + i])**(1/k)
        return (r > 1.0) if abs(r) > 1.0 else None, (A[j] - A[i])*t - (B[j] - B[i])
    for D in rng.uniform(0.05, 1.5, 2):
        for i in (0, 1):
            obs, marg = invades(i, D)
            if obs is None or abs(marg) < 1e-3: unclear += 1; continue
            agree += obs == (marg > 0); dis += obs != (marg > 0)
    if 0 < tstar < 1:                                   # switch density of monoculture 0
        Dsw = branch_D(1 - tstar**k, f[0], g[0], mC[0], pi[0], k, a, h, mu, m, e)
        if 0.05 < Dsw < 3:
            lo, hi = invades(0, 0.8*Dsw)[0], invades(0, 1.2*Dsw)[0]
            Cs = 1 - tstar**k
            slope = branch_D(Cs + 1e-6, f[0], g[0], mC[0], pi[0], k, a, h, mu, m, e) - branch_D(Cs - 1e-6, f[0], g[0], mC[0], pi[0], k, a, h, mu, m, e)
            if lo is not None and hi is not None:
                if slope < 0: sw_ok += lo != hi; sw_bad += lo == hi
                else: sw_rising += 1; sw_rising_flip += lo != hi
print(f"invasion sign: agree {agree}, disagree {dis}, unclear {unclear};  switch density: outcome flips {sw_ok}, no flip {sw_bad}; crossing on the rising branch part {sw_rising} (flips {sw_rising_flip})")
assert dis == 0 and sw_bad == 0 and sw_ok > 20   # run: ratio.py 2 400

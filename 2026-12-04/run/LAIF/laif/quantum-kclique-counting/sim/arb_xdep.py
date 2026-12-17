"""README Lemmas 10 and 11: why the time cap of the truncated chain must not depend on the random threshold x.
With tau_c = 2 sqrt(B/x), g_c(I) depends on x and the consistency bound of Lemma 11(c) can fail; with
tau_c = 2 sqrt(B/x_lo) (the rule used), g_c(I) is a function of I alone and the bound holds.
Abstract straggler profile for one prefix I (any variable-time chain with these stopping-time marginals):
accepted mass g settled at time 1; rejecting branches alive at time tau with mass R(tau).
g_c(x) = g + R(tau_c(x)).  Fuzzy iff |g_c - x| <= eps' x.  x log-uniform on [x_lo, x_hi], log-length L.
Case M (middle band, non-costly): T2^2 <= B required; R(tau) = clip(4B/tau^2 - g, 0, g/3).
Case K (costly): T2 unbounded; R(tau) = 4B/tau^2 - g over the whole range (g_c(x) = x).
Rule used: tau_c = 2 sqrt(B/x_lo), independent of x -> fuzzy window of log-width ln((1+e')/(1-e')).
Run: .conda/bin/python -I arb_xdep.py   (1 core, seconds)
"""
import math
k, eps = 3, 0.1
epsp = eps / (100 * math.factorial(k) ** 2)
L = math.log(7 / 16 * k * math.factorial(k) * (6 * k) ** k)     # i = 1 log-length, (1 - k gamma) ~ 1
xlo, B = 1.0, 1.0                                                # units: x_lo = 1, budget B = 1 (scale-free)
xhi = xlo * math.exp(L)
def frac_fuzzy(gc, npts=400000):
    c = 0
    for j in range(npts):
        x = xlo * math.exp(L * (j + 0.5) / npts)
        c += abs(gc(x) - x) <= epsp * x
    return c / npts
# case M: g in the middle of the range, stragglers make g_c(x) track x on [g, 4g/3]
g = xlo * math.exp(L / 2)
w = math.exp(0.25) - 1          # largest window with T2^2 = 4 B ln(1+w) <= B
Rm = lambda tau: min(max(4 * B / tau ** 2 - g, 0.0), g * w)
gcM = lambda x: g + Rm(2 * math.sqrt(B / x))
# l2 check for case M: T2^2 = int 2 tau Pr[T > tau] dtau, Pr[T > tau] = Rm(tau) for tau >= 1
a, b = 2 * math.sqrt(B / (g * (1 + w))), 2 * math.sqrt(B / g)
T2sq = (g * w) * a * a + 8 * B * math.log(b / a) - g * (b * b - a * a)   # = 4 B ln(1+w)
fM = frac_fuzzy(gcM)
gcK = lambda x: x                                                 # costly: R(tau) = 4B/tau^2 - g everywhere
fK = frac_fuzzy(gcK)
bound = math.log((1 + epsp) / (1 - epsp)) / L
print(f"k={k} eps={eps} eps'={epsp:.2e} L={L:.2f}; Lemma 11(c) bound = {bound:.2e}")
print(f"case M (middle band, T2^2/B = {T2sq / B:.3f} <= 1 budget met): Pr_u[fuzzy] = {fM:.4f} "
      f"= {fM / bound:.0f} x bound (expected 0.25/L = {0.25/L:.4f})")
print(f"case K (costly, g_c(x) = x): Pr_u[fuzzy] = {fK:.3f}")
assert T2sq <= B * (1 + 1e-9) and abs(fM - 0.25 / L) < 2e-3 and fK == 1.0
# bias if middle-band prefixes have this profile: e (k!)^2 Pr[fuzzy] C
print(f"bias bound e (k!)^2 Pr[fuzzy] C with case M: {math.e * math.factorial(k) ** 2 * fM:.2f} C  (claimed eps C/100 = {eps/100:.4f} C)")
# rule used: tau_c fixed at x_lo -> g_c(I) = g + R(2 sqrt(B/x_lo)), constant in x
fF = frac_fuzzy(lambda x: g * 1.1, 2000000)
print(f"tau_c = 2 sqrt(B/x_lo) (g_c independent of x): Pr_u[fuzzy] = {fF:.2e} vs bound {bound:.2e}")
assert fF <= bound * 1.5 + 1e-6
print("all arb_xdep checks passed")

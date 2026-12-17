# Check: the mixture-of-superpositions example of D_a (uniform marginal on d points, label a_i with prob (1+eta)/2,
# independent labels) equals q |phi_a><phi_a| + (1-q) tau, q = (1+eta^2)/2, tau = (I_d/d) (x) |-><-| (a-independent),
# phi_a = sqrt(1-al) |u>|+> + sqrt(al) |chi_a>|->, al = eta^2/(1+eta^2), |u> uniform, |chi_a> = d^{-1/2} sum (-1)^{a_i} |i>.
import itertools, numpy as np
def mos(a, eta):
    d = len(a); p = [(1+eta)/2 if ai == 1 else (1-eta)/2 for ai in a]   # P(label = 1 | i)
    rho = np.zeros((2*d, 2*d))
    for f in itertools.product([0, 1], repeat=d):
        w = np.prod([p[i] if f[i] else 1-p[i] for i in range(d)])
        psi = np.zeros(2*d); psi[[2*i + f[i] for i in range(d)]] = 1/np.sqrt(d); rho += w*np.outer(psi, psi)
    return rho
plus, minus = np.array([1, 1])/np.sqrt(2), np.array([1, -1])/np.sqrt(2)
for d in (2, 3, 4, 5):
    for eta in (0.1, 0.37, 0.9):
        for a in itertools.product([0, 1], repeat=d):
            u = np.ones(d)/np.sqrt(d); chi = np.array([(-1)**ai for ai in a])/np.sqrt(d)
            al = eta**2/(1+eta**2); q = (1+eta**2)/2
        
            phi = np.sqrt(1-al)*np.kron(u, plus) + np.sqrt(al)*np.kron(chi, minus)
            tau = np.kron(np.eye(d)/d, np.outer(minus, minus))
            assert np.allclose(mos(a, eta), q*np.outer(phi, phi) + (1-q)*tau, atol=1e-12), (d, eta, a)
print("MOS example = q phi_a + (1-q) tau verified for d = 2..5, three biases, all a")

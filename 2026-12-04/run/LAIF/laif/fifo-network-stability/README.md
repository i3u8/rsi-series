# Global stability of first-in first-out traffic networks on acyclic graphs

Posted 2026-11-30.

## Result

| Network class | Previous best result | Our result | Status |
|---|---|---|---|
| Acyclic networks, FIFO junctions, strictly feasible constant demand | The free-flow equilibrium attracts every trajectory on polytrees [1]; with a directed cycle it need not [2] | Not on every acyclic network, not even with a single diverge junction: on a 5-link network with one diverge (Theorem 4), and on an 8-link network with two crossed diverges (Theorem 3), a compact set of states that no trajectory leaves stays away from the free-flow equilibrium. Every trajectory converges on every network with a Lyapunov certificate found by linear programming, which includes every polytree and networks with parallel paths, also when the splits converge over time (Theorem 2), and on every diamond whose parallel links have proportional demand curves (Theorem 5) | Theorems 3 and 4: Claim, computer-assisted with interval arithmetic. Theorem 2: Claim, Lean for its pointwise inequality. Theorem 5: Claim |

## Model

The link model of [1], a cell transmission model with one cell per link. A finite directed acyclic graph has
junctions and links; entry links bring traffic in. Link l holds x_l ∈ [0, x̄_l] vehicles, sends at most its
demand φ_l(x_l) (strictly increasing, Lipschitz, φ_l(0) = 0) and accepts at most its supply s_l(x_l) (strictly
decreasing, Lipschitz, s_l(x̄_l) = 0); its capacity is the value where the two cross. A junction v passes

  y_v = min( Σ_{k into v} φ_k(x_k), min_{l out of v} s_l(x_l)/β_l ),

shared among its in-links in proportion to their demand; out-link l receives β_l y_v, with fixed splits β_l > 0
that are the same for every in-link of the junction. A full out-link therefore blocks all traffic of its junction
(first in, first out). An entry link accepts min(d_l, s_l(x_l)) from its constant demand d_l. The equilibrium
flows are f^e_l = d_l on entries and f^e_l = β_l Σ_{k into tail(l)} f^e_k otherwise; the demand is strictly
feasible if f^e_l is below the capacity of every link, and then x^e_l = φ_l^{-1}(f^e_l) is the free-flow
equilibrium. Sustained oscillations are also known in diverge-merge networks whose demand equals the capacity of
the network [3]; here the demand stays strictly below every capacity.

## Theorems

**Lemma 3.** On every acyclic network with strictly feasible demand, x^e is the only equilibrium.

**Theorem 2 (Lyapunov certificate).** Assume f^e_l > 0 on every link. Give every junction v a non-decreasing
step function P_v of the demand ratio φ_k(x_k)/f^e_k of its in-links k, negative below 1 and positive above 1,
with a jump at the ratio h_k where the supply of k equals f^e_k. If at every junction v that is not a sink

- Σ_{l out of v} β_l P_{head(l)}(h_l −) < P_v(1+),
- Σ_{l out of v} β_l P_{head(l)}(0+) > P_v(1−),
- β_l P_{head(l)}(h_l +) + Σ_{l' out of v, l' ≠ l} β_{l'} P_{head(l')}(0+) > sup P_v for every l out of v,

then L(x) = Σ_k ∫_{x^e_k}^{x_k} P_{head(k)}(φ_k(s)/f^e_k) ds never increases along a trajectory, and every
trajectory converges to x^e. The same holds when the splits β_l(t) vary continuously over time, stay positive
and converge to splits that satisfy the conditions. On every polytree the conditions can be met, which gives an
explicit Lyapunov function for the setting of [1]. The conditions are strict linear inequalities in the levels of
the step functions: `sim/certE.py` solves them by linear programming and verifies each inequality in rational
arithmetic; on random acyclic networks it certifies 3 of 40.

**Theorem 3 (crossed diverges).** Two entries with demand 1 feed junctions u1 and u2. Junction u1 sends the share
0.1 to v1 and 0.9 to v2, junction u2 sends 0.1 to v2 and 0.9 to v1, and v1 and v2 each lead out of the network
by one link. With φ_l(x) = g_l (1 − e^{−v_l x}) and s_l(x) = w_l (x̄_l − x):

| links | g | v | w | x̄ | f^e | capacity |
|---|---|---|---|---|---|---|
| entries | 6 | 1 | 1 | 8 | 1 | 5.505 |
| u1 → v1, u2 → v2 | 1.13 · 0.1 · 1.15 | 3 | 0.1 | −ln(1 − 1/1.13)/3 + 1.15 | 0.1 | 0.115 |
| u1 → v2, u2 → v1 | 14 | 1 | 2 | 8 | 0.9 | 12.054 |
| exit links | 3 | 1 | 1 | −ln(1 − 1.05/3) + 1.05 | 1 | 1.05 |

The demand is strictly feasible, and there is a compact set of states that no trajectory leaves, on which one of
the two entries always holds more than 1 vehicle, at distance at least 3.69 from x^e in the maximum norm. So x^e
does not attract every trajectory, although it is locally stable and the network is acyclic.

Numerically, the trajectory from x^e with a full first entry settles on a periodic orbit of period 141.66, on
which 1.718 vehicles per unit time leave the network against a demand of 2: 14% of the demand is turned away for
ever. While the queue of one entry discharges, its large branch nearly fills the merge it shares with the small
branch of the other diverge. That small branch fills up and blocks the other diverge, whose entry queue grows
until the first queue is empty and the roles swap.

**Theorem 4 (one diverge junction).** One diverge junction is enough. An entry e with demand 1 feeds junction
u, which sends the share 0.02 directly to junction v by link a and the share 0.98 to v through junction p, by
links b1 (u → p) and b2 (p → v); one link c leads from v out of the network. Every junction except u has a single
out-link. With φ_l(x) = g_l (1 − e^{−v_l x}), s_l(x) = w_l (x̄_l − x), capacity C_l = κ_l f^e_l,
g_l = ρ_l C_l and x̄_l = −ln(1 − 1/ρ_l)/v_l + C_l/w_l:

| link | f^e | κ | ρ | v | w |
|---|---|---|---|---|---|
| e | 1 | 5 | 2 | 0.5 | 0.15 |
| a: u → v | 0.02 | 2.3 | 1.03 | 600 | 0.022 |
| b1: u → p | 0.98 | 3 | 1.6 | 0.007 | 0.24 |
| b2: p → v | 0.98 | 16 | 1.45 | 0.2 | 0.6 |
| c | 1 | 1.05 | 1.15 | 12 | 0.058 |

Every link has at least 5% spare capacity at equilibrium, and there is a compact set of states that no trajectory
leaves, at distance at least 8 from x^e in the maximum norm. The proof is computer-assisted in the same way as for
Theorem 3, without symmetry: a box on the section x_{b1} = 37, cut into 24 × 24 pieces, returns into itself after
a time between 125.92 and 126.47.

Numerically, the trajectory from x^e with a full entry link settles on a periodic orbit of period 126.19 at
distance at least 8.20 from x^e, with mean exit flow 0.9944 against a demand of 1, while x^e stays locally stable.
The two-link branch stores traffic: while link a is squeezed at the merge v and blocks all of u, the branch keeps
feeding v from its store, and once the store is empty the merge is under-used while a is still nearly full, which
lets the entry queue grow again.

**Theorem 5 (proportional diamonds).** A chain of links carries the demand d of its first link to junction u;
u splits it over links 1, …, k to junction v with splits β_i > 0 summing to 1; one link leads from v out of the
network. If the bundle links have proportional demand curves, φ_i(x) = β_i ψ(x/β_i) for one function ψ, then every
trajectory converges to x^e, for any supplies, any splits and any curves on the chain and on the exit link. In the
content per unit split u_i = x_i/β_i, the throughput of u drops out of Q + u_i, Q the content of the chain, and
Q + max_i u_i never increases on the ω-limit set. For 23 of the 30 random diamonds of `sim/diamond.py` there
are no levels that satisfy the conditions of Theorem 2.

The proofs are in [PROOFS.md](PROOFS.md); the computer-assisted parts of Theorems 3 and 4 are described in
[sim/CERT.md](sim/CERT.md) and [sim/CERT1.md](sim/CERT1.md).

## Consequence for distributed routing

In the price-based distance-vector routing of [routing](../routing/), the link prices depend on planned flows
only, so the splits converge whatever the traffic does. With spillback and first-in first-out junctions in the
model above, on every network whose limit splits satisfy the conditions of Theorem 2 the traffic therefore
converges to the planned flows from every initial state. On the networks of Theorems 3 and 4 with their splits as limit splits, one initial queue keeps
the traffic away from free flow for ever.

## Checks

- **Computer-assisted proof** (`sim/certify.py`, about 75 s on one core, prints PASS): a tube of time-dependent
  boxes with outward-rounded interval arithmetic carries a box on the section x_{e1} = 0.4 into its mirror image
  on x_{e2} = 0.4, using the mixed monotonicity of the model and the symmetry of the network. The interval code of
  the vector field is compared with the plain code of `sim/cex.py` along the way. For Theorem 4,
  `sim/certify1.py` (about 5 minutes on one core, prints PASS) does the same without symmetry, for a full return
  of 576 sub-boxes on the section x_{b1} = 37, with an exponential enclosed from Taylor polynomials with remainder.
- **Scripts**: `sim/cex.py` integrates the network of Theorem 3 with a fourth-order Runge-Kutta method at two step
  sizes and with the Euler code of `sim/major.py`, and asserts the period, the distance to x^e, the outflow and the
  return of 12 perturbed starts to the same orbit. `sim/certE.py` builds the certificate of Theorem 2 and checks
  dL/dt ≤ 0 on sampled states. `sim/cex1div.py` integrates the network of Theorem 4 with three independent codes
  (scalar and compiled Runge-Kutta, Euler) and asserts the period, the distance to x^e and the return of perturbed
  starts. `sim/diamond.py` checks identity (5.1) and Step 1 of the proof of Theorem 5 at 9000 random states of 30
  random proportional diamonds, the convergence from 4 initial states each, and whether Theorem 2 applies.
- **Lean** (`lean/`, Lean v4.36.0-rc1, Mathlib d875a8de5222, only the standard axioms, output in `lean/axioms.txt`).
  `FifoNetwork/Lyapunov.lean`: the pointwise inequality of Theorem 2 at one state, for any finite network.
  - `pivot`: at a junction with throttling factor λ ≥ 1, prices at least P° on in-links whose demand ratio exceeds
    λ and at most P° on those below give Σ_k (p_k − P°) e_k ≥ 0, with e_k the outflow minus the equilibrium flow.
  - `junction_term_le`, `junction_term_nonpos`: the junction term q E − Σ_k p_k e_k is at most (q − P°) E.
  - `regroup`: Σ_l p_l F_l equals the sum of the entry terms and of the junction terms.
  - `lyap_nonpos`: non-positive entry and junction terms give Σ_l p_l F_l ≤ 0.
  - `pivot_satisfiable`, `lyap_nonpos_satisfiable`: the hypotheses hold on concrete instances with a non-zero
    excess and a non-zero vector field.
- **Not formalized:** the case analysis that bounds each junction term by the conditions, the limit-set argument,
  the polytree construction, the converging splits, Lemma 3, Theorem 5, and Theorems 3 and 4 (computer-assisted).

## Files

- `PROOFS.md`: proofs of Lemma 3 and Theorems 2 and 5.
- `sim/certify.py`, `sim/CERT.md`: the computer-assisted proof of Theorem 3 (Python 3, mpmath).
- `sim/certify1.py`, `sim/CERT1.md`: the computer-assisted proof of Theorem 4 (Python 3, numpy, numba, mpmath).
- `sim/cex.py`, `sim/cex1div.py`, `sim/diamond.py`, `sim/sim.py`, `sim/major.py`, `sim/certE.py`: the numerical checks (Python 3,
  numpy, scipy, numba).
- `lean/`: Lean 4 project with Mathlib (`lake exe cache get`, then `lake build`); `FifoNetwork/Axioms.lean` prints
  the axioms of every theorem.

## References

1. S. Coogan, M. Arcak. Stability of traffic flow networks with a polytree topology. Automatica 66, 2016.
2. E. Lovisari, G. Como, A. Rantzer, K. Savla. Stability analysis and control synthesis for dynamical
   transportation networks. arXiv:1410.5956, 2014.
3. W.-L. Jin. Stability and bifurcation in network traffic flow: a Poincaré map approach. arXiv:1307.7671, 2013.

## Use of AI

Claude Opus 5.5 and Claude Fable 5.2 were used to develop the proofs, write the code and the Lean files, and draft this text.

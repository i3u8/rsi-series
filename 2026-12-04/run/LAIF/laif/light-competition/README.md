# Competition for light with variable individual growth: finitely many coexisting species

1 December 2026

## Setting

The annual plant model of [1] describes competition for light under the perfect plasticity approximation. Each
year seeds germinate together. A plant of species $i$ has crown area $C = k_i(\omega t)^\gamma$ and height
$H = r_i(\omega t)^\delta$ at time $t$ of a season of length $T$. Here $r_i$ decreases with $k_i$ (the trade-off
between growing out and growing up), and $\omega$ is a random growth factor drawn independently for each plant.
At every time the tallest plants fill the canopy up to unit crown area per unit ground. A plant that drops out of
the canopy sets $f\,C$ seeds and dies, and plants still in the canopy at the end of the season set $f\,C(T)$ seeds.
A fraction $g$ of the seeds germinates in the next year. We write $F = fg$, $u = \log r$, and $K(u)$ for the crown
coefficient of trait $u$.

Without growth variation ($\omega \equiv 1$, the strict height hierarchy) the model in [1] supports an unlimited
number of coexisting species, and in the limit of a rich species pool a continuum of them. In [1] the growth factor
carries a parameter $\theta$, with variation vanishing as $\theta \to \infty$. Two conjectures are stated there,
with simulations in support. First, the infinite diversity of the strict hierarchy is structurally unstable under
any $\theta < \infty$. Second, small variation still supports large numbers of coexisting species. The results
below prove both.

## Results

| Result | Statement | Status |
|---|---|---|
| Lemma 1 | Per-capita growth $\lambda(u) = F\,K(u)\,J(u)$ with $J(u) = \mathbb E\big[\omega^\gamma \min\{1/B(e^{u}\omega^\delta),\,T^\gamma\}\big]$, where $B(\rho)$ is the crown coefficient of all plants taller than rank $\rho$ | Claim, checked against an individual-based simulation |
| Theorem 1 | If $\log\omega$ has a density that extends analytically to a strip (lognormal, or gamma of any shape $\theta$) and $K$ is real-analytic with $K \to 0$ at the tall end of the trade-off, then every equilibrium has finitely many species in every compact trait range | Claim; Lean for the analytic core |
| Theorem 2 | Lognormal growth factor, $\log\omega \sim N(0,\sigma^2)$, and power trade-off $k = c\,r^{-1/a}$: every equilibrium, stable or not and from any species pool in a fixed trait range, has at most $\dfrac{e^2R^2}{2\delta^2\sigma^2} + \dfrac{eR}{a} + 1.1$ species, where $R$ is given below | Claim; Lean for the arithmetic step |
| Theorem 3 | For every $n$ there is $\sigma_n > 0$ such that for $\sigma < \sigma_n$ some $n$ species coexist at a locally stable equilibrium, within any trait range that admits $n$ species under the strict hierarchy | Claim |

Together: for every amount of growth variation the number of coexisting species is finite and bounded uniformly over
species pools in a fixed trait range, and the bound grows without limit as the variation vanishes.

### Lemma 1

Heights keep their order through the season, since $H = \rho\,t^\delta$ with rank $\rho = r\omega^\delta$. When the
law of $\omega$ has no atoms, the plants taller than rank $\rho$ have crown area $B(\rho)\,t^\gamma$ at time $t$,
with $B(\rho) = \sum_j N_j k_j\,\mathbb E[\omega^\gamma \mathbf 1\{r_j\omega^\delta > \rho\}]$. A plant of rank
$\rho$ therefore leaves the canopy at $t = B(\rho)^{-1/\gamma}$, or stays to the end of the season, and sets
$f k\omega^\gamma \min\{1/B(\rho), T^\gamma\}$ seeds.

### Theorem 1

With $s = u + \delta\log\omega$, $J(u) = \int q(s-u)\,E(s)\,ds$, where $E(s) = \min\{1/B(e^s), T^\gamma\}$ lies in
$[0, T^\gamma]$ and $q(x) = \delta^{-1}p(x/\delta)e^{\gamma x/\delta}$ with $p$ the density of $\log\omega$. If $p$
is analytic and integrable on a strip, so is $J$, and $h(u) = F K(u) J(u) - 1$ is real-analytic on the trade-off
interval. Species present at an equilibrium are zeros of $h$. If these zeros accumulated inside the interval, $h$
would vanish identically, but $F K(u) J(u) \le F K(u)\,T^\gamma\,\mathbb E[\omega^\gamma] \to 0$ at the tall end.
Zeros of a nonzero analytic function are isolated, so every compact trait range holds finitely many species.

### Theorem 2

For the lognormal law, $J$ is entire with $|J(u + i\eta)| \le J_{\max}\,e^{\eta^2/(2\delta^2\sigma^2)}$ and
$J_{\max} = T^\gamma\,\mathbb E[\omega^\gamma]$. Species traits are zeros of $g = F J - 1/K$, and
$1/K(u) = c^{-1}e^{u/a}$. Choose $u_0 \ge u_{\max}$ with $1/K(u_0) \ge 2FJ_{\max}$, so that
$|g(u_0)| \ge 1/(2K(u_0))$, and set $R = u_0 - u_{\min}$, where $[u_{\min}, u_{\max}]$ is the trait range of the
pool. Jensen's formula in the disc of radius $eR$ about $u_0$ bounds the number of zeros in $[u_{\min}, u_{\max}]$ by
$\log\big(e^{e^2R^2/(2\delta^2\sigma^2)} + 2e^{eR/a}\big) \le e^2R^2/(2\delta^2\sigma^2) + eR/a + \log 3$. The bound
does not depend on the equilibrium, and depends on the pool only through its lower trait end $u_{\min}$.

### Theorem 3

Under the strict hierarchy, $n$ species that satisfy the sequential invasion conditions of [1] have a positive
equilibrium. Taller species do not feel shorter ones, so the Jacobian of the annual map is triangular. Its
diagonal entries are $x/((1+x)\log(1+x)) \in (0,1)$ for $j \ge 2$, where $x = N_jk_j/A_{j-1}$ and $A_{j-1}$ is the
crown coefficient of the taller species, and $1/(1+\log y) \in (0,1)$ for the tallest species, where
$y = N_1k_1T^\gamma > 1$. The equilibrium is therefore hyperbolic and stable. As $\sigma \to 0$, the annual map converges
in $C^1$ near this equilibrium: ranking by $\omega$ within a species reproduces the split-cohort logarithm of the
strict hierarchy, and rank overlap between species decays like $e^{-d^2/(4\delta^2\sigma^2)}$ in the trait gap $d$.
A hyperbolic stable fixed point persists under $C^1$-small perturbations. With small enough steps in $k$, the
invasion conditions admit arbitrarily many species in a bounded trait range.

## Scripts

`sim/check_finite.py` (fixed seeds, asserts):

- the seed formula of Lemma 1 against a time-stepped individual-based simulation with 600 000 plants, three random
  communities, relative error below 1.5%;
- the growth bound $|J(u+i\eta)| \le J_{\max}e^{\eta^2/(2\delta^2\sigma^2)}$ at 45 complex points for three random
  communities;
- Theorem 3 for five strict-hierarchy species at $\sigma = 0.04, 0.02, 0.01$: positive equilibrium, residual below
  $10^{-8}$, spectral radius of the Jacobian about 0.70, densities converging to the strict-hierarchy values.

## Lean

`lean/LightCompetition/Finite.lean`, Lean 4 with Mathlib:

- `finite_zeros_of_analytic`: a function analytic on an open interval and nonzero at one point has finitely many
  zeros in every compact subinterval;
- `finite_coexisting` and `finite_coexisting_atTop`: the core of Theorem 1, for a trade-off on a bounded interval or
  a half-line. If $K \ge 0$ and $J \le J_{\max}$ are analytic and $K \to 0$ at the tall end, then
  $\{u \in [c,d] : F K(u) J(u) = 1\}$ is finite;
- `hierarchy_factor`: $0 < x/((1+x)\log(1+x)) < 1$ for $x > 0$ (stability in Theorem 3);
- `log_sum_le`: $\log(e^A + 2e^B) \le A + B + \log 3$ for $A, B \ge 0$ (last step of Theorem 2);
- non-vacuity: `finite_coexisting_nonvacuous` gives concrete $K$, $J$, $F$ satisfying the hypotheses with a
  solution in the range, and `not_finite_of_constant` shows that the conclusion fails without $K \to 0$.

`axioms.txt` lists the axioms of each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

Not formalized: Lemma 1, the analyticity of $J$, Jensen's formula and the growth estimate in Theorem 2, and the
perturbation argument of Theorem 3.

## Related work

The general principle that analytic fitness functions rule out the coexistence of infinitely many strategies goes
back to [2]. Theorems 1 to 3 apply it to the light competition model of [1] and make it quantitative there.

## References

[1] M. Detto, J. M. Levine, S. W. Pacala. Maintenance of high diversity in mechanistic forest dynamics models of
competition for light. Ecological Monographs.

[2] M. Gyllenberg, G. Meszéna. On the impossibility of coexistence of infinitely many strategies. Journal of
Mathematical Biology, 2005.

## Use of AI

The proofs, scripts and Lean files were developed with Claude Opus 5.5.

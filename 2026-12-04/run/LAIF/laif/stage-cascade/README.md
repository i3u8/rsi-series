# Which cull raises tree regeneration: an exact criterion for stage-structured herbivores

Written 25 Nov 2026.

**Setting.** A herbivore (deer) has life stages 1, ..., n, with stage 1 the newborns. Every stage may browse tree
saplings S, with per-capita browsing weights β_j. Reproduction is regulated by one or more resources Z_1, ..., Z_r
(for example summer forage) that the population depletes, Z_ℓ = g_ℓ(α_ℓ·x) with weights α_ℓ. Saplings at equilibrium
decrease with the browsing pressure β·x. A cull, or a predator, adds mortality to one stage.

It is known that higher mortality can raise the biomass of a single stage when the stages are limited by different
resources [1, 2]. Here this becomes an exact condition for the sign of the effect on the browsed saplings.

## Results

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | Sign of the effect of a cull on stage j on the browsed saplings | Qualitative: overcompensation of stage biomass needs different limiting resources for different stages [1, 2] | A small extra mortality on a cut stage j lowers the saplings if and only if U^β_j − Σ_ℓ w_ℓ U^{α_ℓ}_j > 1/E. A cull of newborns never lowers them. When the saplings are the only regulating resource, no cull lowers them | Lean: the linear algebra of the criterion, the determinant factorization and the sign step. Claim: the reduction to the linearized equations. Numerical: the criterion matches the computed sign in all tested cases |
| Thm 2 | The same question in a web of several herbivore species with shared regulators | Press perturbations of unstructured webs through the inverse of the interaction matrix [3] | The response is the unstructured press response plus two stage terms; culling the entry stage gives the unstructured sign | Lean: the three-term formula from the linearized equations. Claim: the reduction. Numerical: matches the computed sign in all tested two-species cases, including cases where the unstructured sign is wrong |
| Cor. 1 | Hydra effect: when does extra mortality on one stage raise a population density | In stable unstructured communities, a hydra effect requires that fixing the species' density destabilizes the system [5]; necessary conditions for juvenile-adult models [6] | For a population regulated through fecundity, a small cull on a cut stage j raises the weighted density ω·x iff U^ω_j − Σ_ℓ w_ℓ U^{α_ℓ}_j > 1/E, for any stage weights ω (total density, juveniles, adults, biomass) | Lean: the algebra (as Theorem 1). Numerical: matches the computed sign in all tested cases |
| Obs. 1 | Effect of environmental noise on the sign | | In an annual two-stage model, a 2 % adult cull raises the long-run mean of the saplings in a constant environment, and lowers it when summer forage varies from year to year with σ = 0.3. The equilibrium is stable at σ = 0 | Numerical |
| Prop. 1 | Size of the noise effect on the sign | | To second order, dE[S] = dS* + σ² dS₂ with S₂ from the discrete Lyapunov equation of the linearized map. In the model of Obs. 1 the sign changes at σ_c = 0.177 | Claim (standard small-noise expansion). Numerical: matches Monte Carlo at σ = 0.05 and 0.1 |

## Statement

Write v for the expected time per newborn spent in each stage at equilibrium. Stage j is a cut: every path from
stage 1 to a fecund stage passes through j, and the stages after j are entered only through j.
- U^β_j is the share of the browsing β·v done by the stages before j, and U^{α_ℓ}_j is the same share for α_ℓ.
- ε_ℓ is the elasticity of the fecundity in Z_ℓ, and η_ℓ < 0 is the elasticity of Z_ℓ in α_ℓ·x.
- E = −Σ ε_ℓ η_ℓ, and w_ℓ = ε_ℓ η_ℓ / Σ_m ε_m η_m.

**Theorem 1 (Claim).** Suppose the equilibrium is stable, and the herbivore equilibrium at fixed saplings S is
stable as well. Then a small extra mortality on stage j lowers the saplings if and only if

U^β_j − Σ_ℓ w_ℓ U^{α_ℓ}_j > 1/E.

*Proof sketch.* Extra mortality on stage j multiplies the residence times after j by a factor λ < 1 and leaves
those before j unchanged. At fixed S, the condition R_0 = λ F(Z) = 1 and the regulator equations
d log Z_ℓ = η_ℓ (d log B + (1 − U^{α_ℓ}_j) d log λ) give d log B / d log λ = 1/E − (1 − Σ w_ℓ U^{α_ℓ}_j). Here B is
the birth rate, so d log(β·x) / d log λ = 1/E + Σ w_ℓ U^{α_ℓ}_j − U^β_j. The browsing pressure rises with the cull
exactly when this is negative. Write x̂(s) for the herbivore equilibrium at fixed S = s and Φ(s) = s − σ(β·x̂(s)) for
the scalar equilibrium function, so dS/dh = −Φ_h/Φ_s. The Jacobian J of the full system factors as
det J = det H_x · Φ_s, with H_x the Jacobian at fixed S (a Schur complement). Both are stable, so det J and det H_x
have the sign (−1)^n, hence Φ_s > 0 and the feedback of S keeps the sign. ∎

**Special cases.**
- Culling newborns: U = 0, so the saplings never fall.
- Saplings as the only regulator (α ∝ β): U^β = U^α, so the saplings never fall.
- One logistic forage G with fecundity linear in G: 1/E = G*/(K_G − G*). Reversal needs a heavily depleted forage
  and a cull that separates the browsing stages (before it) from the forage-depleting stages (after it).

**Small noise.** Write the annual map as x_{t+1} = F(x_t) + (ξ_t − 1) g(x_t) with ξ_t lognormal of mean 1 and log
standard deviation σ, and let A = DF at a stable fixed point x*.

**Proposition 1 (Claim).** E[x] = x* + σ² (I − A)⁻¹ · ½ Σ_k e_k tr(H_k C) + O(σ³), where H_k is the Hessian of F_k and C
solves C = A C Aᵀ + g gᵀ. Since S is linear in x, E[S] = S* + σ² S₂ + O(σ³), and a cull with response dS* in a
constant environment changes the sign of its effect on E[S] near σ_c² = −dS*/dS₂.

In the model of Observation 1, dS* = +0.0064 and dS₂ = −0.205, so σ_c = 0.177.

**Hydra effect.** Let the stage rates not depend on S, and let the regulators act on fecundity as in Theorem 1.

**Corollary 1.** A small extra mortality on a cut stage j raises the weighted density ω·x, for stage weights ω ≥ 0,
if and only if U^ω_j − Σ_ℓ w_ℓ U^{α_ℓ}_j > 1/E, where U^ω_j is the share of ω·v done by the stages before j.
For ω = 1 (total density), U^ω_j is the share of the expected lifetime spent before stage j.

*Proof.* The computation at fixed S in the proof of Theorem 1, with β replaced by ω; there is no feedback of S. ∎

**Several herbivore species.** Species s = 1, ..., m share the regulators Z_ℓ = g_ℓ(Σ_s α_{ℓs}·x_s), and the saplings
depend on the total browsing Σ_s β_s·x_s. Write
- ω_s for the share of species s in the browsing, and θ_{ℓs} for its share in the load of regulator ℓ (matrix Θ);
- ε_{sℓ} for the elasticity of the fecundity of species s in Z_ℓ, η_ℓ as before, K_{sℓ} = −ε_{sℓ} η_ℓ and M = KΘ;
- U_ℓ and U^β for the upstream shares of the culled species s₀ at its cut stage j, as in Theorem 1.

**Theorem 2 (Claim).** Suppose the equilibrium and the herbivore equilibrium at fixed S are stable, and M is
invertible. Then a small extra mortality on the cut stage j of species s₀ lowers the saplings if and only if

ωᵀ M⁻¹ e_{s₀} + ωᵀ M⁻¹ K (θ_{·s₀} ∘ U) − ω_{s₀} U^β < 0.

The first term is the press response of the unstructured web. A cull of the entry stage has U = 0 and keeps the
unstructured sign. For m = 1 the condition is that of Theorem 1.

*Proof sketch.* At fixed S, the conditions R_{0,s} = 1 and the regulator equations are linear in the changes of
log B_s, and their matrix is M. Solving gives d log B = M⁻¹(e_{s₀} − K c) d log λ with c_ℓ = θ_{ℓs₀}(1 − U_ℓ), and the
browsing changes by Σ_s ω_s d log B_s + ω_{s₀}(1 − U^β) d log λ. Rearranging gives the three terms. The factorization
of det J carries over, so the feedback of S keeps the sign. ∎

## Scope

- Theorem 1 is a first-order (small cull) statement at a regular equilibrium. For a predator with a linear numerical
  response, the prey stage densities are pinned instead of the mortality rate, and the same sign holds near the
  invasion threshold of the predator.
- The stability hypotheses enter only through the sign of Φ_s. At unstable equilibria the criterion can fail.
- Observation 1 is numerical, for one model and one parameter set: the sign changes smoothly between σ = 0.1 and
  σ = 0.2.

## Scripts

- `sim/stage_cascade.py`: one regulating resource. Calf, adult and mixed predation always raise the saplings.
- `sim/two_resource.py`: summer forage regulates reproduction. Adult predation can lower the saplings, calf
  predation never does.
- `sim/nstage_cull.py`, `sim/criterion.py`: n = 2 to 5 stages, one regulator. `criterion.py` asserts that
  Theorem 1 gives the computed sign.
- `sim/criterion2.py`: two regulators, stable equilibria, with the same assertion. It also asserts det J = det H_x · Φ_s
  and Φ_s > 0.
- `sim/noise_expand.py`: the expansion of Proposition 1, compared with Monte Carlo. It asserts the agreement and
  0.1 < σ_c < 0.2.
- `sim/hydra.py`: Corollary 1 for three stages and three choices of ω. It asserts the criterion against the exact
  equilibria.
- `sim/web.py`: two species with two stages each and two shared regulators. It asserts that Theorem 2 gives the
  computed sign.
- `sim/noise_sign.py`, `sim/noise_flip.py`: the annual model with weather noise. `noise_flip.py` asserts the sign
  change.

## Lean

`lean/StageCascade/Core.lean`, built against Mathlib, standard axioms only (`lean/axioms.txt`):
- `one_species_response`: from the linearized conditions of one species with any number of regulators, the browsing
  response is 1/E + Σ w_ℓ U_ℓ − U^β (Theorem 1).
- `M_mulVec`, `web_response`: for m species and r regulators, M b = e_{s₀} − K c, and the browsing response is the
  three-term formula of Theorem 2, for any invertible M.
- `browsing_rises_iff`: a cull (d log λ < 0) raises the browsing pressure exactly when the response is negative.
- `det_factor`: det(H + u βᵀ) = det H · (1 + β·H⁻¹u), the factorization det J = det H_x · Φ_s.
- `slope_pos`: det(−J) > 0 and det(−H_x) > 0 give Φ_s > 0. Both determinant signs hold for stable matrices (the
  determinant of −J is the product of the negated eigenvalues), which enters as the hypothesis.
- Non-vacuity: the linearized conditions have a solution, the criterion takes both signs, and the hypotheses of
  `slope_pos` hold for a concrete matrix.

Not formalized: the reduction of the dynamical model to the linearized conditions (residence times, elasticities),
and Proposition 1.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check
proofs, to write the scripts, and to draft the text.

## References

1. A. M. de Roos, T. Schellekens, T. van Kooten, K. van de Wolfshaar, D. Claessen, L. Persson. Food-dependent
   growth leads to overcompensation in stage-specific biomass when mortality increases: the influence of maturation
   versus reproduction regulation. Am. Nat. 170 (2007).
2. A. M. de Roos, L. Persson. Population and Community Ecology of Ontogenetic Development. Princeton University
   Press, 2013.
3. E. A. Bender, T. J. Case, M. E. Gilpin. Perturbation experiments in community ecology: theory and practice.
   Ecology (1984).
5. M. H. Cortez, P. A. Abrams. Hydra effects in stable communities and their implications for system dynamics.
   Ecology (2016). doi:10.1890/15-0648.1.
6. A. M. de Roos. When individual life history matters: conditions for juvenile-adult stage structure effects on
   population dynamics. Theor. Ecol. (2018). doi:10.1007/s12080-018-0374-3.

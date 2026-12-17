# The browsing trap: collapse and recovery densities of browsers for tree regeneration

Written 25 Nov 2026.

**Setting.** A tree species has canopy share C and saplings in k height classes. Seeds fall on the free space
1 − C and enter class 1. Saplings advance at rate g, die at the background rate m, and escape from class k into the
canopy (efficiency e). The canopy dies at rate m_C. Browsers at density D have a Type II functional response, so the
per-sapling browse rate is φ = aD/(1 + a h N), with N the browsable saplings. Browsed saplings die at rate μφ. With
several tree species, each species has its own rates and a palatability π_i, and the browsers share their time over
all saplings.

Satiation of browsers creates an Allee effect: more saplings dilute the browsing per sapling. Allee effects driven
by satiated consumers are known [1], and a "browse trap" for plants held in small stages by browsers is described
in [2]. Here the densities at which regeneration collapses and recovers are given exactly.

## Results

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | Browser densities of collapse and recovery of a tree species with k height classes | Allee effects from consumer satiation [1]; browse trap described in [2] | The equilibria form the explicit curve D(C). Recovery from the empty state needs D < D_r = ((e f g^k/m_C)^{1/k} − g − m)/(μ a), independent of the satiation h. The established state collapses at D_c = max_C D(C). Both states are stable for D_r < D < D_c, and the gap D_c − D_r grows with h | Lean: the branch equations and the recovery density. Claim: the fold and the bistability (stability of the positive branch: numerical). Numerical: ODE runs confirm both states |
| Thm 2 | Which tree species wins under browsing, and at which browser densities the composition changes | Resource-ratio theory for competition for shared factors [3] | With t = s^{1/k} (s the free space), each species has a straight invasion line in (t, Ψ). Species j invades a monoculture of i iff (A_j − A_i) t_i > B_j − B_i. Four regimes (exclusion either way, mutual invasion, alternative compositions) with explicit switch densities D_i(1 − t*^k) | Lean: parts 1 to 3 (invasion lines, criterion, regimes). Claim: part 4. Numerical: the invasion sign matches ODE runs in all tested cases, and the outcome changes at the predicted density whenever the crossing lies on the stable part of the branch |
| Thm 3 | Invasion, composition and coexistence for N tree species on any sapling stage graph, with H browser groups | Regulating factors, impact and sensitivity determinants, at most as many species as factors [5] | The invasion number is s R_i P_i(Ψ), with P_i the Laplace transform of the browse exposure of escaping saplings, so log P_i is convex with gradient −L̄_i. A change dΨ shifts the balance of j against i by −⟨L̄_j − L̄_i, dΨ⟩, free of the free space. A two-species coexistence point needs (L̄_1 − L̄_2)(f_1 b_1 − f_2 b_2) < 0, exactly from det J of the full model; it is stable for a slow canopy iff the 2×2 reduced matrix is | Lean: the determinant of the reduced matrix and the sign condition. Claim: the rest (written proof). Numerical: all parts against random stage graphs and full Jacobians |
| Cor. 2 | Which cull class of a stage-structured herbivore shifts the tree composition towards which species | Sign of the cull effect on the total browsing (stage-cascade folder) | With the herbivore stages as browser groups, a small cull on the cut stage j favours tree species j' over i iff Δ (1/E + Σ_ℓ w_ℓ U^{α_ℓ}_j) > Δ_up, where Δ_c = (L̄_{j'c} − L̄_{ic}) Ψ_c is the exposure difference to herbivore stage c and Δ_up its sum over the stages before j | Claim. Numerical: sign and value match finite differences on random stage graphs |
| Cor. 3 | The same question when the herbivore also feeds on the saplings | Corollary 2 | The criterion of Corollary 2 with the upstream share of the total regulation elasticity, including the sapling forage through the tree equilibrium; this forage elasticity is explicit and can be positive when the canopy covers more than half of the stand | Claim. Numerical: sign and value match finite differences of the closed-loop equilibrium |
| Prop. 1 | Effect of browsing that varies over decades at the same mean browser density | Fluctuation-dependent competition through nonlinear responses [4] | The species with the larger R_i E[P_i(D)] wins; the escape probability P_i is convex in D, and variability favours the species with the larger browsing share of its exit rate. In an example, constant browsing gives an unpalatable canopy and two-state browsing with the same mean a palatable one | Claim (time-scale limit). Numerical: ODE runs confirm the predicted winner in all tested cases |
| Obs. 1 | Composition with several tree species | | At the same browser density the final canopy can be a palatable species alone or an unpalatable species alone, depending on the initial state | Numerical |

## Statement

Write κ = m_C/(e f g^k) and O*(C) = ((1 − C)/κ)^{1/k}.

**Theorem 1 (Claim).** The positive equilibria are exactly the points (C, D(C)) with O*(C) ≥ g + m, where

D(C) = φ(C)(1 + a h N(C))/a,  φ(C) = (O*(C) − g − m)/μ,  N(C) = f C (1 − C)/O*(C) · Σ_{c=0}^{k−1} (g/O*(C))^c.

The empty state is stable for D > D_r = D(0+), and the positive branch exists up to D_c = max D(C). When D(C)
rises from C = 0, the branch folds back, so for D in (D_r, D_c) the stable empty state coexists with a positive
equilibrium. In the ODE runs this positive equilibrium is stable.

*Proof sketch.* At equilibrium each class has the same exit rate O = g + m + μφ. So n_c = n_1 (g/O)^{c−1}, and
n_1 = fC(1 − C)/O. Recruitment balance e g n_k = m_C C gives O = O*(C). Given C, this fixes φ, then N, and
then D from the functional response. The empty state has invasion rate e f g^k / (g + m + μ a D)^k − m_C, whose sign
change gives D_r. ∎

**Reading.** A species lost at browser density D_c returns only below D_r. Satiation (large h) does not change D_r,
but it raises D_c. The return of a lost species therefore needs a much lower browser density than the density at
which it was lost.

**Several species.** Let all species have k height classes, and write s = 1 − Σ C_i for the free space, t = s^{1/k}, and
Ψ = a D/(1 + a h Σ_j π_j N_j) for the satiated browse level, so that φ_i = π_i Ψ. Put

A_i = (e f_i g_i^k / m_{C,i})^{1/k} / π_i,  B_i = (g_i + m)/π_i.

**Theorem 2 (Claim).**
1. A rare species i grows exactly when A_i t − B_i > μ Ψ. A monoculture of species i lies on its own line,
   μ Ψ = A_i t_i − B_i. So species j invades it if and only if (A_j − A_i) t_i > B_j − B_i.
2. Two lines cross at most once, at t* = (B_j − B_i)/(A_j − A_i). Generically no three lines meet, so no three
   species have a common equilibrium.
3. Let A_j > A_i and 0 < t* < 1. Then j invades i iff t_i > t*, and i invades j iff t_j < t*. This gives four regimes:
   j excludes i (t_i, t_j > t*), i excludes j (t_i, t_j < t*), mutual invasion (t_i > t* > t_j), and alternative
   compositions decided by the initial state (t_i < t* < t_j).
4. On the part of the branch of species i where D(C) decreases, t_i increases with D. Its invasion status therefore
   changes exactly at the switch density D_i(1 − t*^k), with D_i the branch function of Theorem 1 for species i.

*Proof sketch.* A rare species does not change Ψ or s. Its reproduction number is e f_i g_i^k s/(m_{C,i} O_i^k) with
O_i = g_i + m + μ π_i Ψ, as in Theorem 1. It exceeds 1 iff O_i < (s/κ_i)^{1/k}, which is the line inequality. The rest
is the geometry of two lines. ∎

**Reading.** The species with the steeper line (more recruitment per unit palatability) wins where the canopy is
open, which is where browsing is heavy. The other species wins under a closed canopy. Between the switch densities,
two species can coexist, or the same browser density can hold either species.

**Variable browsing.** Let the browser density D vary on a time scale that is long against the sapling passage
time and short against the canopy lifetime, with no satiation (h = 0). Each cohort then escapes with probability
P_i(D) = (g_i/(g_i + m + μ a π_i D))^k, and the canopy averages over cohorts.

**Proposition 1 (Claim).** In this limit the species with the larger R_i E[P_i(D)], R_i = e f_i/m_{C,i}, excludes the
other. To second order in the variance of D,

E[P_i(D)] = P_i(D̄) (1 + ½ k(k + 1) (μ a π_i/O_i)² Var D),  O_i = g_i + m + μ a π_i D̄,

so variable browsing at the same mean favours the species with the larger browsing share μ a π_i/O_i of its exit
rate, which is the more palatable one at equal growth.

In the example of `sim/variability.py`, constant browsing at D̄ = 0.6 gives a canopy of the unpalatable species, and
browsing that alternates between 0 and 2D̄ every 40 years gives a canopy of the palatable species.

## General stage graphs

Let the saplings of species i move on any finite stage graph: a browse-free sub-generator Q_i (growth, stasis,
skipping), entry distribution α_i, background death m_i, escape to the canopy at rates r_i, and death by browsing
at rate Σ_h Ψ_h π_{ih}(c) in stage c, for H browser groups (a group can be one age class of one browser species).
Write G_i(Ψ) for the full sub-generator, N_i = (−G_i)^{-1} and Π_{ih} = diag π_{ih}. Let L_{ih} be the exposure to group h
along a sapling path, the time spent weighted by π_{ih}.

**Theorem 3 (Claim).**
1. *Exposure form.* P_i(Ψ) = α_i N_i r_i = E[exp(−⟨Ψ, L_i⟩); escape]. A rare species grows iff
   R0_i = s R_i P_i(Ψ) > 1, R_i = e_i f_i/m_{C,i}. The function log P_i is convex and nonincreasing, with
   ∂ log P_i/∂Ψ_h = −L̄_{ih}, L̄_{ih} = α N Π_h N r/(α N r), the mean exposure of the saplings that escape, and
   Hessian the covariance of the exposure of escaping saplings.
2. *Composition shift.* For any change dΨ, d log(R0_j/R0_i) = −⟨L̄_j − L̄_i, dΨ⟩, and s cancels. A monoculture of i
   is invaded by j iff R_j P_j(Ψ^i) > R_i P_i(Ψ^i). Without satiation, a cull of group h moves the balance towards
   the species whose escaping saplings are more exposed to group h, at every canopy state.
3. *Coexistence, one browser group.* At a two-species coexistence point the free space and Ψ do not depend on
   the browser density D, and only the composition moves. With b_i = α_i N_i π_i, the full Jacobian satisfies
   det J = det J_nn · det S, sign det J_nn = (−1)^K (K the number of sapling stages), and
   det S = −(a h Ψ/F_Ψ) m_{C,1} m_{C,2} C_1 C_2 (L̄_1 − L̄_2)(f_1 b_1 − f_2 b_2), F_Ψ ≥ 1.
   So a stable coexistence point needs (L̄_1 − L̄_2)(f_1 b_1 − f_2 b_2) < 0: the species whose escaping saplings are
   more exposed keeps less browsable sapling stock per unit of canopy. Otherwise the point is a saddle. Then more
   browsers lower the share of the more exposed species. For a slow canopy the point is stable iff in addition
   Σ_i m_{C,i} C_i (1/s + L̄_i Ψ_{C_i}) > 0, with Ψ_{C_i} the change of Ψ with C_i along the sapling equilibrium.
4. *Count.* Generically at most 1 + H species coexist at a positive equilibrium.
5. *One species.* Along the branch of Theorem 1 on any stage graph, the equilibrium has a positive real eigenvalue
   where D(C) increases, and is stable for a slow canopy where it decreases.
6. *Sapling layer.* For any number H of satiating browser groups, the sapling block J_nn is stable at every state,
   and the browse levels Ψ(C, D) of the sapling equilibrium are unique. The spectral radius of the H×H feedback
   matrix is at most max_h a_h h_h B_h/(1 + a_h h_h B_h) < 1, with B_h the browsable stock of group h.
7. *Satiation.* Along the branch of one species, dΨ/dD = −1/(s L̄ D′(C)). So on the stable part of the branch a
   cull lowers the browse level, and by part 2 it favours the invasion of every species whose escaping saplings
   are more exposed than those of the resident.

*Proof sketch.* Part 1 is the Feynman-Kac formula for the browse-free chain, killed at rate ⟨Ψ, π⟩: P_i is the
Laplace transform of the exposure measure of escaping paths. Part 2 follows from part 1 and s R_i P_i(Ψ^i) = 1 at
the monoculture. For part 3 the sapling block is J_nn = 𝒢 + q u vᵀ, a rank-one perturbation of a block-diagonal
generator, and −J_nn is a nonsingular M-matrix because q vᵀ(−𝒢)^{-1}u = 1 − κ < 1. The Schur complement
S = −M_C − E J_nn^{-1} A follows from the Sherman–Morrison formula, and the equilibrium identities reduce it to
S_{ij} = m_{C,i} C_i (−1/s − L̄_i Ψ_{C_j}). For a slow canopy the two slow eigenvalues are those of S, scaled. Part 4 is
Sard's theorem applied to the conditions log s + log R_i + log P_i(Ψ) = 0, and part 5 is part 3 with N = 1. For
part 6, the kill probabilities over all groups sum to at most one from every stage, which gives a positive left
vector y with yᵀW ≤ θ_max yᵀ; uniqueness follows from the Gale-Nikaido theorem. Part 7 differentiates
s R P(Ψ) = 1 along the branch. ∎

**Proposition 3 (Claim; one sapling stage per species, equal sapling turnover and equal canopy mortality).** The
characteristic polynomial of the full model at a two-species coexistence point is an explicit quartic, and its
Routh-Hurwitz condition gives the boundary of oscillatory instability. If the canopy covers at least half of the
stand (s ≤ 1/2), the condition of part 3 alone gives stability for every ratio of canopy and sapling time scales.
Outside the slow-canopy limit, the conditions det S > 0 and tr S < 0 do not suffice in general: in the example of
`sim/general2_hopf.py` the point is stable for a slow and for a fast canopy and oscillates at an intermediate ratio.

**Reading.** The species that wins under a cull is decided by one number per species and browser group: how long
its successful saplings stayed exposed to that group. A tree that waits a long time in the browsing zone, such as
shade-tolerant advance regeneration, has a large exposure even at a low browsing rate per year.

On general stage graphs the balance between two species can switch more than once along the browsing level. For
example, a species whose seeds mostly enter a heavily browsed stage, with a few entering an unbrowsed one, can win
at low and at high browsing and lose in between. The single crossing of Theorem 2 is a property of the chain.

**Culls of a stage-structured herbivore.** Let the browser groups be the stages c of one herbivore, with browse
levels Ψ_c = q_c x_c (no satiation), and let the herbivore be regulated through its fecundity as in Theorem 1 of the
stage-cascade folder, by resources that the saplings do not affect. Use the notation of that theorem: a cut stage j,
the regulation strength E, the weights w_ℓ and the upstream shares U^{α_ℓ}_j. Put Δ_c = (L̄_{j'c} − L̄_{ic}) Ψ_c, Δ = Σ_c Δ_c,
and Δ_up = Σ_{c before j} Δ_c.

**Corollary 2 (Claim).** A small extra mortality on the cut stage j raises R0_{j'}/R0_i, so it shifts the balance
towards tree species j', if and only if

Δ (1/E + Σ_ℓ w_ℓ U^{α_ℓ}_j) > Δ_up.

*Proof.* The cull multiplies the residence times after j by λ and leaves those before j unchanged, so
d log x_c = d log B for c before j and d log B + d log λ after it, with d log B/d log λ = 1/E − 1 + Σ w_ℓ U^{α_ℓ}_j from
the proof of the stage-cascade theorem. Theorem 3, part 2, gives
d log(R0_{j'}/R0_i) = −Σ_c Δ_c d log x_c = −d log λ (Δ (1/E + Σ w_ℓ U^{α_ℓ}_j) − Δ_up), and d log λ < 0. ∎

**Reading.** If every herbivore stage browses alike, Δ_up/Δ is the upstream share of the browsing and the condition
says that the total browsing falls and the more exposed species gains. When the young stages browse the trees that
the adults avoid, a cull of adults can shift the balance towards the less exposed species, because the extra
recruits browse more. With several herbivore species, d log B comes from Theorem 2 of the stage-cascade folder.

**Closed loop.** Let the herbivore also feed on the saplings of a resident tree species i, with regulators
Z_ℓ that may depend on the stage densities in any smooth way, for example the sapling forage Z_S, which depends
on the browse levels through the tree equilibrium. Write η_{ℓc} = ∂ log Z_ℓ/∂ log x_c for the stage elasticities,
E_c = −Σ_ℓ ε_ℓ η_{ℓc}, E = Σ_c E_c > 0, and U^E_j = Σ_{c before j} E_c/E for the share of the regulation carried by
the stages before the cut stage j.

**Corollary 3 (Claim).** A small cull on the cut stage j favours the invasion of tree species j' into the
monoculture of i iff Δ (1/E + U^E_j) > Δ_up, with Δ_c as in Corollary 2. For the sapling forage of the resident,
Z_S = κ·n, on its branch s R_i P_i(Ψ) = 1,

η_{S,c} = Ψ_c (L̄_{ic}(1 − s/C) − L̄^κ_{ic}),

with L̄^κ_{ic} the mean exposure to stage c of the forage weighted by κ. When the canopy covers more than half of the
stand (C > s), more browsing frees space for seedlings, and the forage can rise with the browsing.

*Proof.* As for Corollary 2, with the linearized condition Σ_ℓ ε_ℓ d log Z_ℓ = −d log λ and
d log Z_ℓ = Σ_c η_{ℓc} d log x_c, which gives d log B/d log λ = 1/E − 1 + U^E_j. On the branch, log s = −log R_i − log P_i,
so ∂ log s/∂Ψ_c = L̄_{ic} and ∂ log C/∂Ψ_c = −(s/C) L̄_{ic}, and n = f C s N_iᵀα_i. ∎

**Proposition 2 (Claim, time-scale limit).** For browsing that varies slowly against the sapling passage and fast
against the canopy turnover, with h = 0, the species with the larger R_i E[P_i(Ψ)] excludes the other, and
E[P_i(Ψ)] = P_i(Ψ̄)(1 + ½ tr(Cov(Ψ) · Ẽ[L_i L_iᵀ]) + o(Var Ψ)), Ẽ the law of escaping saplings at Ψ̄. For the
k-stage chain this is Proposition 1. Variability favours the species whose escaping saplings have the larger second
moment of exposure. This uses that browsing kills. When browsing sets saplings back by a stage instead, P_i need not
be log-convex: for P = 0.9/(1 + 0.2Ψ + 0.1Ψ²) variability lowers the mean escape.

## Scope

- One canopy compartment per species, a fixed browser density, and no seed input from outside the stand.
- The parameters in the scripts are illustrative and not calibrated to a forest.

## Scripts

- `sim/trap.py`: the ODE model for any number of tree species.
- `sim/branch.py`: the curve D(C), D_r and D_c for k = 1, 2, 4, 8 and three satiation levels. It asserts both stable
  states at a density between D_r and D_c.
- `sim/ratio.py`: two species with random parameters. It asserts the invasion criterion of Theorem 2 against ODE
  runs, and the change of outcome at the switch density.
- `sim/variability.py`: Proposition 1. It asserts the reversal of the winner in the example and the predicted
  winner for random pairs, against ODE runs with two-state browsing.
- `sim/general_model.py`, `sim/general_abc.py`: Theorem 3, parts 1 and 2, and Proposition 2 on random stage graphs,
  against matrix formulas, finite differences, Monte Carlo paths and an ODE run with a winner reversal.
- `sim/general_stability.py`: Theorem 3, parts 3 and 5. It asserts the determinant identity and the slow-canopy
  criterion against the eigenvalues of the full Jacobian.
- `sim/cull_composition.py`: Corollary 2 for a three-stage herbivore and two tree species on random stage graphs.
  It asserts the sign and the value of the shift against finite differences.
- `sim/general2_sapling.py`, `sim/general2_satiation.py`: Theorem 3, parts 6 and 7, on random stage graphs and
  browser groups.
- `sim/general2_hopf.py`: Proposition 3, the quartic against the eigenvalues of the full model, and the example.
- `sim/closed_loop.py`: Corollary 3 for a three-stage herbivore that feeds on the saplings of the resident tree
  species and on summer forage. It asserts the sign and the value against finite differences.
- `sim/general_setback.py`: setback in place of killing, with the example of Proposition 2.
- `sim/multi.py`: three species of different palatability. It asserts the two compositions at the same density.

## Lean

`lean/BrowsingTrap/Branch.lean`, built against Mathlib, standard axioms only (`lean/axioms.txt`):
- `class_formula`: at equilibrium, n_c = f C (1 − C) g^c / O^{c+1} for every height class c < k.
- `branch_exit_rate`: for C > 0, e f g^k (1 − C) = m_C O^k, so the exit rate is O*(C).
- `branch_saplings`: N = f C (1 − C)/O · Σ_{c<k} (g/O)^c.
- `branch_density`: φ = (O − g − m)/μ and D = φ (1 + a h N)/a.
- `recovery_threshold`: the invasion rate of the empty state is negative exactly when D > D_r, for every k ≥ 1; the
  satiation h does not enter.
`lean/BrowsingTrap/Ratio.lean` (Theorem 2, parts 1 to 3):
- `grows_iff`, `grows_iff_line`: a rare species grows exactly when its exit rate is below the k-th root of R s,
  which is the line inequality.
- `invades_iff`: invasion of a monoculture iff (A_j − A_i) t_i > B_j − B_i.
- `regimes`, `crossing_unique`: the two invasion conditions in terms of t*, and at most one crossing of two lines.
- Non-vacuity: an equilibrium exists for concrete parameters, the recovery threshold is crossed in both directions,
  and both invasion regimes occur.
`lean/BrowsingTrap/Coexist.lean` (Theorem 3, the algebra of parts 2 and 3):
- `reduced_det`, `reduced_det_stock`: the determinant of the reduced 2×2 matrix S, in both forms of Theorem 3, part 3.
- `stable_needs`, `det_pos_of`: det S > 0 if and only if (L̄_1 − L̄_2)(f_1 b_1 − f_2 b_2) < 0.
- `shift_free_of_space`: the free space cancels in the ratio of invasion numbers.
- Non-vacuity: the hypotheses hold for concrete values, and det S takes both signs.
`lean/BrowsingTrap/Feedback.lean` (Theorem 3, the bound of part 6):
- `feedback_le_stock`: when the kill probabilities over all groups sum to at most one, the browse-weighted
  feedback into group k is at most its browsable stock.
- `eig_le`: a nonnegative matrix W with a positive left vector y, yᵀW ≤ θ yᵀ, has every complex eigenvalue of
  modulus at most θ.
- `sapling_feedback`: every eigenvalue of the feedback matrix of the sapling layer has modulus at most
  max_h a_h h_h B_h/(1 + a_h h_h B_h).
- Non-vacuity: the hypotheses hold for concrete values with one and with two groups.

Not formalized: the fold of D(C), the stability of the two states, Theorem 3 beyond the algebra above
(the exposure form, the Schur reduction of the full Jacobian, the slow-canopy limit, and the M-matrix step of part 6), Corollaries 2 and 3, Propositions 1 to 3, and
Observation 1.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check
proofs, to write the scripts, and to draft the text.

## References

1. J. C. Gascoigne, R. N. Lipcius. Allee effects driven by predation. J. Appl. Ecol. (2004).
   doi:10.1111/j.0021-8901.2004.00944.x.
2. A. Palmerlee, K. Vaughn, T. Young. Escaping the browse trap: patterns of natural blue oak regeneration in grazed
   landscapes. Rangeland Ecol. Manage. (2025). doi:10.1016/j.rama.2024.11.005.
3. D. Tilman. Resource Competition and Community Structure. Princeton University Press (1982).
4. P. Chesson. Multispecies competition in variable environments. Theor. Popul. Biol. (1994).
5. G. Meszéna, M. Gyllenberg, L. Pásztor, J. A. J. Metz. Competitive exclusion and limiting similarity: a unified
   theory. Theor. Popul. Biol. (2006).

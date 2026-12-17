# Dispersal-induced growth in seasonal patch models: growth-rate bounds, long and fast limits

Written 30 Nov 2026.

**Setting.** A population lives in n patches. The year has K seasons of relative lengths σ_k, and in season k
patch i has growth rate r_{k,i} and individuals migrate at rate m along a migration generator L_k (Metzler, zero
column sums). With period T the densities follow x' = (R_k + m L_k) x in season k, and the growth rate is
Λ(m, T) = (1/T) log ρ(Φ(T)), with Φ(T) the product of the season exponentials. Dispersal-induced growth means
Λ > 0 although every patch is a sink on average.

For reducible migration, explicit three-patch, three-season systems were studied in [1], with conjectures on Λ
and its limits for a long period (T → ∞) and for fast migration (m → ∞). For two sinks with continuous periodic
profiles, the growth region in the plane of the dispersal rate m and the frequency ω = 1/T is
{ω < ω_c(m)} [2], and the shape of the curve ω_c was raised as a question there.

For system (38) the upper limit of Λ, which decides whether dispersal-induced growth occurs, was stated as an open
problem in [3], and the large-period asymptotics without a stability hypothesis on the Perron vectors of the frozen seasons were
stated as an open question in [1], for piecewise-continuous seasons. Theorem B settles the case of piecewise-constant
seasons.

## Results

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm A | Upper bound on the growth rate for all m and T | Conjectured for system (38) of [1]: Λ(m, T) ≤ (a + b)/2; the upper limit of Λ stated as open in [3] | Λ(m, T) ≤ μ(U) for all m, T > 0, with μ(U) the max-plus cycle mean of the season reachability matrices. For system (38), Λ(m, T) ≤ (a + b)/2, so growth occurs there iff a + b > 0 | Lean: the itinerary count of Corollary A (no two consecutive favourable seasons give at most n(a + b)/2). Claim: the analytic step from itineraries to Λ. Numerical: random systems with 2 to 4 patches and seasons |
| Thm B | Growth rate for a long period, any migration graph | Limits under a stability hypothesis on the Perron vectors of the frozen seasons [1, Theorem 7]; conjectured values for systems (39) and (41) | lim_{T→∞} Λ(m, T) = μ(V), the max-plus cycle mean of matrices built from the principal eigenvalues of the strongly connected classes in each season, with error O(log T/T). For (39) the limit is max((a + b − m)/2, b), so the conjectured value (a + b − m)/2 holds exactly for m ≤ a − b. For (41) it is max(a − m, b), as conjectured for m ≥ a − b | Claim (written proof). Numerical: closed forms and random systems at T = 10^6 |
| Thm C | Growth rate for fast migration | Limits under a simple-eigenvalue hypothesis [1, Theorem 12]; conjectured value b for (39) and (41) | For one-way migration out of a set of patches, lim_{m→∞} Λ(m, T) = (1/T) log ρ(Π_k diag(e^{σ_k T r_k}) Q_k) with explicit stochastic matrices Q_k. For (39) and (41) the limit is b for every T | Claim (written proof). Numerical: random one-way systems at m = 10^8 |
| Thm D | Critical dispersal rate for a long period: how small can migration be and still cause growth | Growth for m ≥ e^{−αT} along a circuit with positive growth index [6]; its growth bound gives α = G_c/J_c per closed itinerary; the asymptotics of the critical curve near the origin stated as open in [1] | With m = e^{−κT}, Λ(m, T) = μ(V^κ) + O(log T/T) uniformly, with V^κ the season matrices of Theorem A minus κ per migration step. The critical rate satisfies m_c = e^{−(κ* + o(1))T}, with κ* the largest growth per migration step over closed itineraries. κ* = (a_1 + a_2)/4 for system (37) of [1], (a + b)/3 for (38) and (39), a/3 for (41) | Claim (written proof). Numerical: random systems at T = 10^4, and −log(m_c)/T against κ* |
| Thm E | The critical curve near m*, the dispersal rate where the long-period growth rate vanishes | Asymptotics at m = m* stated as open in [1] | Λ(m, T) = μ + c_1/T + O(e^{−δT}/T), with μ = Σ_k σ_k λ_k and c_1 = log Π_k u_{k+1}ᵀ v_k (season Perron vectors), whenever the season eigenvalues are simple and the dominant itinerary is feasible. Hence T_c(m) |m − m*| → |c_1(m*)/μ′(m*)|: for Fig. 5 of [1], T_c ≈ log(25/3)/(m − 5/4); for Fig. 3, T_c ≈ log 6/(1/2 − m); at the corner of Λ(·, ∞) of system (33) the law is T_c ≈ (2/(m − m*)) log(G(m)/(m − m*)). Near the origin, m_c ≈ ((a_1 − b_1)(a_2 − b_2))^{1/2} e^{−χT/2} for systems (33) and (37) | Claim (written proof). Numerical: T_c by bisection at |m − m*| down to 10^{−4} |
| Thm F | Growth rate for slow random seasons: environments switch as a Markov chain, slowed down by the factor T | lim_{T→∞} Λ^T = Σ_k π_k λ_max(A_k) when every A_k is irreducible [7]; the reducible case under Hypothesis 3 stated as open in [1], for general ergodic environments | For any Metzler A_k, Λ^T = γ + O(log T/T), with γ the max-plus Lyapunov exponent of the random product of the sojourn-scaled season matrices τ_n W_{k_n}. Under Hypothesis 3 of [1] read for Markov switching (finitely many environments), γ = Σ_k π_k λ_max(A_k). For system (38) with random seasons and equal exit rates, γ = (2a + b)/3, above the periodic value (a + b)/2 | Claim (written proof). Numerical: long simulations at T up to 1000 against γ, closed forms for (38) and (41) |
| Thm G | Growth rate for slow general ergodic environments (the setting of [7]: a uniquely ergodic Feller process on a compact space) | lim_{T→∞} Λ^T = ∫ λ_max(A(s)) μ(ds) when every A(s) is irreducible [7]; the reducible case stated as open in [1] | limsup Λ^T ≤ ∫ λ_max dμ for every such environment. The formula holds, for any such environment including diffusions, if at every state of the support of μ the eigenvalue λ_max(A(s)) is simple and its class can be reached from every patch; A(s) may be reducible. With one-way migration the limit is max(∫ r_1 dμ − m, ∫ r_2 dμ), below the formula whenever the dominant patch changes | Claim (written proof). Numerical: an environment on the circle with random direction, T up to 160, against the same-path predictions |
| Prop. 2 | The critical curve for fast migration and fast seasons | | With m = s/T and T → 0, Λ → c(s), the time average of the growth rate along the periodic law of the lineage chain. For system (37) the curve satisfies ν_c ≈ m/s* with tanh(s*/4)/(s*/4) = 2χ/(χ − σ̄) | Claim (written proof). Numerical: m T_c(m) at m up to 10^4 |
| Prop. 1 | Shape of the critical curve ω_c(m) for two sinks | Numerical figures in [2] | ω_c need not be concave: for an explicit continuous profile, ω_c(m₂) < (ω_c(m₁) + ω_c(m₃))/2 at m₂ = (m₁ + m₃)/2, so the growth region is not convex | Numerical with interval arithmetic (certified signs of Λ at three points) |

## Statements

**Notation.** For a matrix W over the max-plus semiring (entries in ℝ ∪ {−∞}, sum = max, product = +), μ(W) is
its maximal cycle mean. In season k write i ⇝ j if j can be reached from i in the migration graph.

**Theorem A (Claim).** Put U_k(j, i) = σ_k max{ r_{k,l} : i ⇝ l ⇝ j } (−∞ if i does not reach j) and
U = U_K ⊗ ··· ⊗ U_1. Then Λ(m, T) ≤ μ(U) for all m > 0 and T > 0.

*Proof sketch.* By the Lie-Trotter formula, entry (j, i) of exp(s(R_k + m L_k)) is at most e^{s U_k(j,i)/σ_k} times
entry (j, i) of the column-stochastic matrix exp(s m L_k). This is the Feynman-Kac formula: a lineage that moves
along the migration graph collects at most the best rate it can reach. Products over N periods and
ρ(Φ)^N ≤ ‖Φ^N‖_1 give the bound. ∎

**Corollary A.** In system (38) of [1], patch k has rate a and is isolated in season k, and the other two patches
have rate b and exchange individuals at rate m. A lineage at the favourable patch of one season is at a
patch with rate b in the next season, so no two consecutive seasons have rate a. Hence Λ(m, T) ≤ (a + b)/2 for
all m, T > 0, and the constant is attained as T → ∞. So sup Λ = (a + b)/2, and for a > 0 > b with a + 2b < 0
dispersal-induced growth occurs exactly when a + b > 0.

**Theorem B (Claim).** For a Metzler matrix A let w_A(j, i) be the largest principal eigenvalue of a strongly
connected class C with i ⇝ C ⇝ j. Put V = W_K ⊗ ··· ⊗ W_1 with W_k = σ_k w_{A_k}, A_k = R_k + m L_k. Then for every
fixed m > 0,

lim_{T→∞} Λ(m, T) = μ(V),  |Λ(m, T) − μ(V)| = O(log T / T).

*Proof sketch.* The entries of exp(s A_k) are between c e^{s w(j,i)} and C (1 + s)^{n−1} e^{s w(j,i)}. Products of
nonnegative matrices have no cancellation, so the entries of Φ(T) are e^{T V(j,i)} up to polynomial factors, and the
spectral radius of a nonnegative n × n matrix lies between the maximal geometric cycle mean of its entries and n
times it. These are classical facts on reducible nonnegative matrices and on max-plus asymptotics of Perron roots
[4, 5]; their combination gives the limit without any hypothesis on the seasons. ∎

**Corollary B.** For system (38) with a ≥ b, lim Λ = (a + b)/2. For system (39), lim Λ = max((a + b − m)/2, b): a lineage
either stays through a favourable season, at rate a − m, and then has rate b, or leaves the favourable patch at
once and keeps rate b. For system (41), lim Λ = max(a − m, b).

**Theorem C (Claim).** Suppose that in each season migration goes only from a set D_k of patches to patches
outside D_k, with rates ℓ_{ji}. Let Q_k(j, i) = ℓ_{ji}/Σ_j ℓ_{ji} for i ∈ D_k, Q_k(j, j) = 1 for j ∉ D_k, and 0 otherwise.
Then for every T > 0

lim_{m→∞} Λ(m, T) = (1/T) log ρ(Π_k diag(e^{σ_k T r_k}) Q_k).

If all patches outside D_k have rate b in every season, the limit is b. This applies to systems (39) and (41).

*Proof sketch.* Each season exponential converges to diag(e^{σ_k T r_k}) Q_k: the emigrating patches empty at once
into their targets. The spectral radius is continuous, and a product of column-stochastic matrices has spectral
radius 1. ∎

**Theorem D (Claim).** Let V^κ_k(j, i) = max_l [σ_k r_{k,l} − κ (d_k(i, l) + d_k(l, j))], with d_k the number of
migration steps in season k, and μ(κ) the max-plus cycle mean of V^κ = V^κ_K ⊗ ··· ⊗ V^κ_1. For m = e^{−κT} ≤ 1/T,
|Λ(m, T) − μ(κ)| ≤ C (1 + log T)/T, uniformly in κ. The function μ is convex, piecewise linear and nonincreasing.
If every patch is a sink on average and μ(0) > 0, μ has a unique zero κ*, and every zero m_c(T) ≤ 1/T of Λ(·, T)
satisfies (1/T) log m_c(T) → −κ*. Here

κ* = max { G_c / J_c : c a closed itinerary with J_c ≥ 1 migration steps and total growth G_c }.

*Proof sketch.* In the Dyson series of exp(s(R + mL)), a lineage path with J migration steps carries the factor
m^J = e^{−κJT}, and the integral over the jump times is e^{T(σ r* + o(1))} for the best rate r* on the path. The
best path uses at most 2n − 2 steps, which gives matching bounds for each season, and the rest is as in
Theorem B. ∎

The lower bound on the growth of [6] along a circuit with positive growth index already gives growth for
m ≥ e^{−(G_c/J_c − o(1))T} for each closed itinerary c. Theorem D adds the matching decay side, so the exponent is
exactly the maximum of G_c/J_c, and expresses it as the root of a max-plus cycle mean.

**Theorem E (Claim).** Suppose each season matrix A_k = R_k + m L_k has a simple dominant eigenvalue λ_k with
right and left eigenvectors v_k, u_k (u_kᵀ v_k = 1), and p = Π_k u_{k+1}ᵀ v_k > 0 (indices cyclic). Then

Λ(m, T) = Σ_k σ_k λ_k + (log p)/T + O(e^{−δT}/T),

uniformly in m on compact sets where the assumptions hold. If μ(m*) = Σ_k σ_k λ_k(m*) = 0 with μ′(m*) ≠ 0 and
c_1(m*) = log p(m*) ≠ 0, then for T ≥ T_0 the zeros of Λ(·, T) near m* lie on one side of m* and satisfy T_c(m) (m − m*) → −c_1(m*)/μ′(m*).
For system (33) of [1] with 0 < χ < min(a_1 − b_1, a_2 − b_2) and g(χ) ≠ 1 this gives T_c(m) |m − m*| → |log g(χ)|, g(χ) = χ²/((a_1 − b_1 − χ)(a_2 − b_2 − χ)):
log(25/3) at m* = 5/4 (Fig. 5 of [1], m ↓ m*) and log 6 at m* = 1/2 (Fig. 3 of [1], m ↑ m*). At the corner
χ = a_1 − b_1 < a_2 − b_2 of system (33), where the season eigenvalue is double, the law changes to a logarithmic correction,
T_c = (2/(m − m*)) log(G(m)/(m − m*)) to leading order, with G(m) = m²/(a_2 − b_2 − m). Near the origin, with negative
average rates r̄_1, r̄_2 < 0, the zeros satisfy T(χ − m) + log g(m) = O(e^{−cT}) for system (33) and
χT = log[(a_1 − b_1 + m)(a_2 − b_2 + m)/m²] + O(e^{−cT}) for system (37), so in both cases m_c ≈ ((a_1 − b_1)(a_2 − b_2))^{1/2} e^{−χT/2};
this is the prefactor of Theorem D for these systems.

*Proof sketch.* With simple dominant eigenvalues, exp(σ_k T A_k) = e^{σ_k T λ_k}(v_k u_kᵀ + O(e^{−σ_k g_k T})), so
the monodromy matrix is e^{Tμ} p times a rank-one matrix plus an exponentially smaller term. ∎

**Theorem F (Claim).** Let the environment ω_t be an irreducible Markov chain on finitely many states k with
stationary law π, and let the population follow x′ = A_{ω(t/T)} x with Metzler matrices A_k = R_k + m L_k, none of
them assumed irreducible, and let Λ^T be the almost sure limit of (1/t) log |x(t)|_1 for x(0) with positive
entries. Let τ_1, τ_2, ... be the sojourn times of the chain and τ̄ their mean, with the jump chain started in its
stationary law ν, and let W_k be the
season matrix of Section B for A_k (W_k(j, i) the largest class eigenvalue on a path i ⇝ j, −∞ if there is none).
The limit

γ = lim_N (1/(τ_1 + ··· + τ_N)) max_{i,j} (τ_N W_{k_N} ⊗ ··· ⊗ τ_1 W_{k_1})(j, i)

exists almost surely and is deterministic, by the subadditive ergodic theorem, and for every T ≥ 1

|Λ^T − γ| ≤ [log n + a_0 + (n − 1)(log(1 + T) + ℓ)]/(T τ̄),  ℓ = E[log(1 + τ_1) + log^−(τ_1)],

with a_0 depending only on the A_k. If every A_k has a unique Perron vector v_k in the simplex that is asymptotically
stable for its projected flow, and the flow of A_{k′} started at v_k converges to v_{k′} whenever the chain can jump
from k to k′ (Hypothesis 3 of [1] read for Markov switching), then γ = Σ_k π_k λ_max(A_k), the formula of [7]. This reading of Hypothesis 3 is ours: [1] states the hypothesis
for periodic seasons and asks the question for general ergodic environments, of which finite-state Markov switching
is one case.
Without this hypothesis the formula can fail: for system (38) of [1] with the three seasons as states and a > b,
γ = b + (a − b) Σ_k π_k p_k with p the solution of a 3 × 3 linear system; with equal exit rates p_k = 2/3 and
γ = (2a + b)/3. For system (41) with random season lengths in the cyclic order, γ = max(a − m, b). The same bound
holds with m = e^{−κT}, with the season matrices of Theorem D.

*Proof sketch.* The bound |log exp(sA)(j, i) − s W(j, i)| ≤ a_0 + (n − 1)(log(1 + s) + log^− s) holds for all s > 0, so
a short sojourn costs at most a polynomial factor. Summing over the sojourns of one realization compares
log Π^T_N with T M_N up to N times this constant, and dividing by T S_N gives the bound. Passing from sums of
exponentials to a max-plus product in this way is the standard mechanism of max-plus asymptotics [5]. ∎

**Theorem G (Claim).** Let ω be a Feller process with càdlàg paths on a compact metric space, uniquely ergodic with
invariant law μ, let A(s) be Metzler and continuous in s, and let x′ = A(ω(t/T)) x with x(0) of positive entries.

(a) For every such environment, limsup_{T→∞} limsup_{t→∞} (1/t) log |x(t)|_1 ≤ ∫ λ_max(A(s)) μ(ds).

(b) Suppose that for every s in the support K of μ, λ_max(A(s)) is a simple eigenvalue whose class can be reached
from every patch in the graph of A(s), so that its left eigenvector u(s) has positive entries. Then
lim_{T→∞} lim_{t→∞} (1/t) log |x(t)|_1 = ∫ λ_max(A(s)) μ(ds). A(s) may be reducible on a set of positive measure, and no
condition on the paths of ω is needed beyond càdlàg. With all A(s) irreducible this is the formula of [7].

(c) For two patches with one-way migration 1 → 2 at rate m, the limit is max(∫ r_1 dμ − m, ∫ r_2 dμ), strictly below
∫ λ_max dμ whenever each patch is the dominant one with positive probability.

*Proof sketch.* (a) On a block of T-length L where A(ω) varies by at most δ, cooperative comparison bounds the
propagator by e^{L(A_0 + δ𝟙)}, whose norm is at most C (1 + L)^{n−1} e^{L(λ_max(A_0) + o(1))}; the fraction of blocks
with larger variation tends to 0 as T → ∞ by right continuity of the paths and the ergodic theorem. (b) On a block where A(ω) varies by at most δ,
u_0ᵀ y grows by the factor e^{Lλ_0} up to a relative error that is small for δ small, and u_0ᵀ y ≥ c_u |y|_1 for every
y ≥ 0, with c_u > 0 the smallest entry of u over K. So |y| grows by at least e^{Lλ_0} c_u/2 on such a block, whatever
happened before, and blocks with larger variation have vanishing frequency. (c) Variation of constants and
sup_{r ≤ U} |∫_0^r f(ω) − r ∫ f dμ| = o(U). ∎

**Proposition 2 (Claim).** If the product of the season migration exponentials exp(σ_k s L_k) has 1 as a simple
eigenvalue, then lim_{T→0} Λ(s/T, T) = c(s), the time average of the growth rate along the periodic law of the
lineage chain with generators s L_k. For system (37) of [1], c(s) = χ − (χ − σ̄) tanh(s/4)/(s/2), with χ the growth index and σ̄ = (b_1 + b_2)/2 the
mean of the two unfavourable rates, so the zeros with mT bounded satisfy ν_c ≈ m/s* for large m, with s* = 6.46976 in the
example of [1, Fig. 4]; the same law with the same s* holds for system (33) of [1, Fig. 5].

**Proposition 1.** Take two sinks with L = [[−1, 1], [1, −1]] and the continuous profile of
`sim/katriel_certify.py` (seven seasons joined by linear ramps of width 1.5·10⁻⁵). At three equally spaced
dispersal rates, interval arithmetic certifies Λ > 0 at the frequencies ω_c(m₁) − d/4 and ω_c(m₃) − d/4 and
Λ < 0 at their mean, with d the second difference of ω_c. A ramp changes Λ by at most the time average of the
largest change of the rates (comparison of Metzler systems), which is below the certified margins. So
ω_c(m₂) < (ω_c(m₁) + ω_c(m₃))/2, and the growth region is not convex.

## Scope

- Piecewise-constant seasons in Theorems A to C. Theorem B fixes m and gives no uniformity in m.
- Theorem C covers one-way migration out of a set of patches. It does not cover system (38), where the
  migration within a season is two-way.
- Strict inequality in Corollary A at finite T is not stated.
- Theorem F covers finitely many environments switching as a Markov chain, under a Hypothesis-3-type condition.
  For general environments, Theorem G(b) needs the stronger condition that the dominant class is reachable from
  every patch at every state.
- Theorem D gives the exponent of the critical curve near the origin; its prefactor is known for systems (33) and (37)
  (Theorem E). Theorem E needs simple season eigenvalues and c_1(m*) ≠ 0, apart from the corner case of system (33).
- Proposition 1 shows one profile with a non-concave critical curve; it gives no characterization of the shape.

## Scripts

- `sim/proof_common.py`: growth rate in the log domain and max-plus cycle means.
- `sim/proof_systems.py`: Corollaries A and B and Theorem C for systems (38), (39) and (41). It asserts the bound
  of Corollary A on random parameters, the limits at T = 10⁶, the value −0.80 against (a + b − m)/2 = −1.15 at
  a = 1, b = −0.8, m = 2.5 in (39), and the fast-migration limit b.
- `sim/proof_random.py`: Theorems A to C on random seasonal systems with 2 to 4 patches and seasons, including
  reducible migration graphs.
- `sim/proof_small_m.py`: Theorem D and Proposition 2. It asserts the scaling limit on random systems, the
  closed forms of κ*, the critical rates at T = 10^4 and the large-m curve of system (37).
- `sim/proof_mstar.py`: Theorem E. It asserts the 1/T correction, T_c (m − m*) against the constants for
  Figs. 3 and 5 and the system of Proposition 23 of [1], the corner law and the prefactor at the origin.
- `sim/proof_stoch.py`: Theorem F. It compares Λ^T from long simulations with γ on random reducible systems
  (with common random numbers), checks γ = Σ_k π_k λ_max(A_k) under the hypothesis, and the closed forms for (38) and (41).
- `sim/proof_ergodic.py`: Theorem G. A phase on the circle moving with random direction drives two patches;
  it compares the growth rate at T = 10, 40, 160 with the same-path predictions, for dispersal into the better
  patch (reducible two thirds of the time) and for one-way migration.
- `sim/concavity_scan.py`: critical curves ω_c(m) for random piecewise-constant profiles.
- `sim/katriel_certify.py`: Proposition 1, with interval arithmetic.

## Lean

`lean/DispersalGrowth/Itinerary.lean`, built against Mathlib, standard axioms only (`lean/axioms.txt`):
- `card_le_half`: positions on a cycle with no two consecutive elements fill at most half of it.
- `cycle_sum_le`: with b ≤ a, a closed itinerary with no two consecutive favourable steps has total rate at most
  n(a + b)/2.
- `type_succ_ne`, `itinerary_bound`: on a cycle of 3N seasons, a lineage that stays at the favourable patch
  during its season is never favourable in the next one, so the bound of Corollary A holds for every itinerary.
- Non-vacuity: an itinerary that is favourable in every other season meets the hypotheses and attains the bound.

`lean/DispersalGrowth/Cycle.lean`:
- `count_41`: on a closed itinerary of system (41) with n steps and J migration steps, the number N of steps at
  the favourable patch satisfies 3N = n + 2J.
- `value_41`: with n = 3ℓ steps of weight a/3 or b/3, the total weight minus κJ equals
  ℓ(a + 2b)/3 + J(2(a − b)/9 − κ), the combinatorial core of κ* = a/3 in Theorem D.
- Non-vacuity: the itinerary without jumps and the one that jumps at every step meet the hypotheses.

Not formalized: Lemma A1, the passage from itineraries to Λ and from itinerary values to κ*, Theorems B to G, and Propositions 1 and 2.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check
proofs, to write the scripts, and to draft the text.

## References

1. M. Benaïm, C. Lobry, T. Sari, E. Strickler. Dispersal-induced growth or decay in a time-periodic environment.
   The case of reducible migration matrices. arXiv:2407.07553 (2025).
2. G. Katriel. Dispersal-induced growth in a time-periodic environment. J. Math. Biol. (2022). arXiv:2104.01589.
3. M. Benaïm, C. Lobry, T. Sari, E. Strickler. When can a population spreading across sink habitats persist?
   arXiv:2311.04706 (2023).
4. S. Friedland. Limit eigenvalues of nonnegative matrices. Linear Algebra Appl. (1986).
5. M. Akian, R. Bapat, S. Gaubert. Max-plus algebra. In: Handbook of Linear Algebra. Chapman & Hall/CRC (2007).
6. M. Benaïm, C. Lobry, T. Sari, E. Strickler. Sufficient condition for dispersal-induced growth on dynamic networks.
   arXiv:2411.07821 (2024).
7. M. Benaïm, C. Lobry, T. Sari, E. Strickler. A note on the top Lyapunov exponent of linear cooperative systems.
   arXiv:2302.05874 (2023).

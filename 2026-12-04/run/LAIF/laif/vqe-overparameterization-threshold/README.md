# Over-parameterization threshold for variational eigensolvers with random layers

30 November 2026

## Problem

A variational quantum eigensolver prepares ψ(θ) = U(θ)Φ on C^d and minimizes L(θ) = ⟨ψ(θ)|M|ψ(θ)⟩ for a Hermitian M with eigenvalues λ_1 < λ_2 ≤ … ≤ λ_d and ground state Ψ*. The partially trainable ansatz of [1] is

U(θ) = U_p e^{−iθ_p H} ⋯ U_1 e^{−iθ_1 H} U_0,

with U_0, …, U_p independent Haar-random unitaries and a fixed nonzero traceless Hermitian generator H. Training is gradient flow θ' = −η ∇L(θ) with η = 1/(pZ), Z = tr H²/(d² − 1). Write g = λ_2 − λ_1 for the spectral gap, κ = (λ_d − λ_1)/g for the spectral ratio, and ρ = ‖H‖²/(dZ). The generator is a free choice, and ρ is close to 1 for H with eigenvalues ±1.

It was shown in [1, Theorem 3.6] that p = O(κ⁴ d⁴ Z^{−3} log d) parameters suffice for convergence to the ground state with constant probability. Its proof normalizes ‖H‖ = 1, and in this normalization Z ≤ d/(d² − 1), so the threshold is at least of order κ⁴ d⁷ log d; written in the scale-invariant quantity ρ it reads κ⁴ ρ³ d⁷ log d. Whether the threshold is tight, and how it compares with a lower bound, is left open in [1, Section 1.4].

## Result

**Theorem 1.** There is an absolute constant C such that the following holds for d ≥ 2, c ∈ (0, 1/2] and β ∈ (0, 1). Let K ≥ 128 κ d (ρ/c)^{1/2} ln(4d/c) and

p ≥ C K ρ² (κd/c) (d + ln(K/β)),

which is p = O(ρ^{5/2} κ² d² (d + log κ) log d) for constant c and β, and O(ρ^{5/2} κ² d³ log d) when log κ ≤ d. Fix any initial parameters θ(0). With probability at least 1 − c − β over U_0, …, U_p, the overlap h(t) = |⟨ψ(t)|Ψ*⟩|² is nondecreasing, and

1 − h(t) ≤ (d/c) e^{−g t} for all t ≥ 0.

So error ε is reached at time ln(d/(cε))/g, and the parameter count does not depend on ε.

**Proposition 2 (dimension count).** Suppose e^{−iTH} is a multiple of the identity for some T > 0, for example when H has eigenvalues ±1. If p < 2d − 2, then almost surely sup_θ |⟨Ψ*|U(θ)Φ⟩|² < 1, so no training method reaches the ground state.

| Quantity | Previous best bound | This folder |
|---|---|---|
| Parameters sufficient for convergence | O(κ⁴ d⁴ Z^{−3} log d) [1] with ‖H‖ = 1, that is κ⁴ ρ³ d⁷ log d | O(ρ^{5/2} κ² d² (d + log κ) log d) (Theorem 1) |
| Time to error ε | O((log d / g) log(1/ε)) [1] | ln(d/(cε))/g |
| Parameters necessary for exact convergence, periodic H | none stated in [1] | p ≥ 2d − 2 (Proposition 2) |

## Proof sketch

*Exact identities.* Let Q_l = U_p e^{−iθ_p H} ⋯ U_{l+1} e^{−iθ_{l+1} H} U_l and H_l = Q_l H Q_l^†, so that ∂U/∂θ_l = −iH_l U. With A = i[M, ψψ^†] and B = i[Ψ*Ψ*^†, ψψ^†], both traceless of rank at most 2, the flow gives θ_k' = −η tr(H_k A), and

h' = −η Σ_k tr(H_k A) tr(H_k B) = 2h(L − λ_1) − Dev,  Dev = η Σ_k tr(H_k A) tr(H_k B) − tr(AB).

Here 2h(L − λ_1) is the Riemannian gradient flow on the sphere. The frames move by Q_l' = −iG_l Q_l with G_l = Σ_{k>l} θ_k' H_k.

*Restricted isometry at the start.* At t = 0 the frames H_l are independent Haar rotations of H, and E tr(H_l X)² = Z ‖X − tr(X) I/d‖²_F. Split the layers into K consecutive blocks. Concentration of the Haar measure on the unitary group, a net over matrices of rank at most 4, and a union bound over the blocks give, with probability 1 − β and for every block, a restricted isometry of the empirical quadratic form with distortion δ = O(ρ ((d + ln(K/β))K/p)^{1/2}). Because the bound is uniform over low-rank matrices, the data-dependent matrices met later are covered.

*Frames during training.* Rotate each block by its own generator: R_b' = −iG_{l_b} R_b, with l_b the first layer of the block. Then H_l(t) = R_b Y_l H_l(0) Y_l^† R_b^†, where ‖Y_l − I‖ ≤ ε_b(t) is bounded by the time integral of ‖G_l − G_{l_b}‖. This partial sum runs over one block only, and by the Cauchy-Schwarz inequality and the block isometry it has norm at most 2‖A‖_F/K. Conjugating every frame of a block by the same unitary R_b keeps a rank-2 test matrix rank 2, so the isometry still applies. The small rotations Y_l change the form by at most 4√2 (ρd)^{1/2} ε ‖A‖_F ‖B‖_F up to second-order terms.

*Closing the argument.* Since ‖A‖²_F ≤ 2(λ_d − λ_1)(L − λ_1), ‖B‖²_F = 2h(1 − h) and L − λ_1 ≥ g(1 − h), the bound |Dev| ≤ (L − λ_1)h holds as soon as the relative distortion is at most (h/(4κ))^{1/2}. Then h' ≥ g h(1 − h). Along such a flow, ∫‖A‖_F dt ≤ (2κ)^{1/2} ln(4/h(0)), which bounds the rotations by O(κ^{1/2} log d / K). A random initial state has h(0) ≥ c/d with probability at least 1 − c. A continuity argument over t shows that the condition never fails once K and p satisfy the bounds of Theorem 1.

*Dimension count.* For periodic H, θ ↦ [U(θ)Φ] maps a torus of dimension p smoothly to the projective space of real dimension 2d − 2. For p < 2d − 2 the image is a compact null set, and the independent Haar state U_0Φ avoids the preimage of Ψ* almost surely. The underlying rank count is standard [2].

## Simulations

`sim/flow.py` runs the gradient flow for H = diag(±1) and a spectrum with κ = 2. The success rate (fidelity at least 0.99) reaches 0.9 or more at p = 8 for d = 4, p = 16 for d = 8 and p = 40 for d = 16 (0.83 at p = 32). `sim/check_block.py` checks the exact identities of the proof along trajectories: the formula for h', the bound ‖Y_l − I‖ ≤ ε_b(t), the path-length bound and the block partial sums. The simulations cover d ≤ 16.

## Lean

`lean/` (Lean 4, Mathlib revision d875a8de) checks the deterministic scalar steps of the proof of Theorem 1 with only the standard axioms (`lean/axioms.txt`). Here a = L − λ_1 is the energy above the ground energy.

- `dev_le`: if the relative distortion η is at most (h/(4κ))^{1/2} and a ≥ g(1 − h), then η · 2 (κ g a h(1 − h))^{1/2} ≤ a h, the step that keeps h' ≥ a h.
- `rel_chain`: δ + 4√2 (1 + δ)^{1/2} x + 8x² ≤ τ for δ ≤ min(τ/2, 1/4), 0 ≤ x ≤ τ/16, τ ≤ 1, the distortion budget.
- `block_const`: ((1 + δ)^{1/2} + 2√2 x)((1 + δ)^{1/2} + 2x)(1 + 1/m) ≤ 2 for δ ≤ 1/4, x ≤ 1/16, m ≥ 5, the constant of the block partial sums.
- `path_pointwise`, `path_endpoint`: a^{1/2} ≤ (h'/h)/(g(1 − h))^{1/2} when g(1 − h) ≤ a ≤ h'/h, and (1 + s)/(1 − s) ≤ 4/h_0 for s = (1 − h_0)^{1/2}, the two steps of the path-length bound.
- `logistic_ode`: if h is differentiable on [0, T] with 0 < h < 1 and h' ≥ g h(1 − h), then 1 − h(t) ≤ e^{−gt}/h(0).
- `K_requirement`: the bound on K makes the rotation budget strict.
- `overlap_tail`: 1 − (1 − c/d)^{d−1} ≤ c, the probability that a random initial state has overlap below c/d.
- Non-vacuity: `dev_le_hyps_sat`, `K_requirement_hyps_sat` and `logistic_ode_hyps_sat` (the logistic curve) give instances that satisfy every hypothesis, and `dev_le_can_fail` shows that the conclusion of `dev_le` fails for η = 1.

Not formalized: the exact identities of the flow (checked numerically by `sim/check_block.py`), the restricted isometry of Lemma 1, the integration of the path-length bound and Proposition 2.

## Scope

Claim: the proof is written; its scalar steps are machine-checked (see Lean). The concentration of the Haar measure on the unitary group and the covering bound for low-rank matrices are classical and enter with absolute constants. The model is the one of [1]: gradient flow on the partially trainable ansatz with Haar-random fixed layers and a fixed initial θ(0). Proposition 2 concerns exact convergence for periodic generators; approximate convergence to a fixed fidelity below 1 can occur with fewer parameters.

## References

1. X. You, S. Chakrabarti, X. Wu. A convergence theory for over-parameterized variational quantum eigensolvers. arXiv:2205.12481.
2. M. Larocca, N. Ju, D. García-Martín, P. J. Coles, M. Cerezo. Theory of overparametrization in quantum neural networks. arXiv:2109.11676.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).

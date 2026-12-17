# Copy complexity of sample-based linear systems

2026-11-30

In a sample-based quantum algorithm the operator is not given as a circuit or a block encoding but as copies of a quantum state σ. Density matrix exponentiation turns copies of σ into the evolution e^{−iσt}, with Θ(t²/ε) copies [1], and such evolutions are the input of quantum linear system solvers and of the Krylov-sampling solver of [2]. This folder bounds the number of copies of σ that a protocol needs to prepare the solution state σ^{−1}|b⟩ of the linear system σx = b. For qubits the answer is Θ(1/(λ_min δ)) copies at high accuracy, reached by a protocol that combines tomography with weak one-copy exchange steps, and in any fixed dimension that protocol uses O(d/(λ_min δ)) copies.

## Setting

K(d, λ_min, λ_max) is the set of density matrices on C^d with all eigenvalues in [λ_min, λ_max], and κ = λ_max/λ_min. The vector |b⟩ is known. A protocol is any quantum channel T from n copies, (C^d)^{⊗n}, to C^d, including joint measurements, adaptive steps and any workspace. Its error is

  δ = sup over σ in K of 1 − ⟨x_σ| T(σ^{⊗n}) |x_σ⟩,  x_σ = σ^{−1}b / ‖σ^{−1}b‖.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Copies needed to prepare σ^{−1}\|b⟩ to infidelity δ, any dimension d ≥ 2 | to our knowledge, no lower bound stated | **n ≥ 0.0154/(λ_min δ)** (Corollary 2) |
| The same when the class admits κ + 1 ≤ d′ ≤ d below | | **n ≥ 0.0102·λ_max/(λ_min² δ)** (Corollary 3) |
| Copies that suffice, qubits, δ ≤ 6.98·10⁻⁴ λ_min² | to our knowledge none stated; estimate-and-prepare gives O(1/(λ_min² δ)) | **n = 6⌈0.85/(λ_min δ)⌉**, so Θ(1/(λ_min δ)) with Corollary 2 (Corollary 6) |
| Copies that suffice, fixed d, n ≥ 8000d⁵/λ_min³ | | **δ ≤ 6(d − 1)/(λ_min n)** (Corollary 7) |
| Copies needed, qubits, δ < 0.0083, λ_min ≤ 0.1 | | **n > 0.2/λ_min²** (Proposition 8) |
| Copies needed, qubits, every δ, λ_min ≤ 0.1 | | **n ≥ (0.107/λ_min²)·ln(1/(11.66δ))** (Proposition 9) |
| Copies that suffice, qubits, every δ ≤ 1/2 | O(1/(λ_min δ) + 1/(λ_min²√δ)) (Corollary 6) | **n = 80/(λ_min δ) + 145 ln(1/δ)/λ_min²** (Theorem 12) |
| Qubit copy complexity, λ_min ≤ 1/4, δ ≤ 0.0075 | | **Θ(1/(λ_min δ) + ln(1/δ)/λ_min²)** (Corollary 13) |

**Theorem 1.** Let κ ≥ 3, and let 2 ≤ d′ ≤ d be an integer with (d − 1)λ_min + λ_max ≤ 1 ≤ (d′ − 1)λ_min + (d − d′ + 1)λ_max. Write w = (d′ − 1)λ_min + λ_max and C₀ = 8192/132651 ≈ 0.06176.
(i) If nw ≥ (64/9)(d′ − 1)(κ − 2), every n-copy protocol has error δ ≥ C₀(d′ − 1)(κ − 2)/(nw).
(ii) Every protocol with error δ ≤ 0.0075 uses

  n ≥ C₀ (d′ − 1)(κ − 2) / ((d′ − 1 + κ) λ_min δ)

copies.

**Corollary 2 (any d).** For d′ = 2 the hypothesis says only that λ_min and λ_max both occur in the class. Then n ≥ C₀(κ − 2)/((κ + 1)λ_min δ) ≥ (C₀/4)/(λ_min δ) ≥ 0.0154/(λ_min δ) for δ ≤ 0.0075 and κ ≥ 3.

**Corollary 3.** Since ab/(a + b) ≥ min(a, b)/2, Theorem 1 gives n ≥ (C₀/2) min(d′ − 1, κ)(1 − 2/κ)/(λ_min δ). If some admissible d′ has d′ − 1 ≥ κ, then n ≥ (C₀/2)(λ_max − 2λ_min)/(λ_min² δ) ≥ (C₀/6)λ_max/(λ_min² δ). For example, λ_max = 1/2 and d − 1 = 1/(2λ_min) with d′ = d give n ≥ (C₀/4)(1 − 4λ_min)/(λ_min² δ).

**Proposition 4 (qubits, every n).** For d = d′ = 2, λ = λ_min = 1/(1 + κ) and κ ≥ 3, every n-copy protocol has

  δ ≥ max over ε > 0 of (min(a², 1)/(1 + a²)) (1 − √(1 − BC(ε)^{2n})),  a = (κ − 1)ε/(1 + κε²),

with BC(ε) the Bhattacharyya coefficient of the two densities q_u, q_{u′} of the proof below (an explicit one-dimensional integral). For the real rotation family σ_θ = R(θ) diag(1 − λ, λ) R(θ)ᵀ with b = |0⟩, the exact optimum over all protocols, a semidefinite program after the Schur-Weyl reduction, lies above both bounds:

| κ | n | Exact optimum | Proposition 4 | Theorem 1(i) |
|---|---|---|---|---|
| 4 | 16 | 0.0750 | 0.0220 | 0.0077 |
| 4 | 24 | 0.0570 | 0.0154 | 0.0051 |
| 4 | 40 | 0.0405 | 0.0096 | 0.0031 |
| 4 | 56 | 0.0320 | 0.0070 | 0.0022 |
| 9 | 16 | 0.1480 | 0.0645 | |
| 9 | 40 | 0.0790 | 0.0303 | |

## Proof

**Lemma 1 (a classical experiment).** Let σ_s = E_{z∼Q_s} ω_z for a fixed family of states ω_z and probability measures Q_s on one space. For every n-copy channel T, T(σ_s^{⊗n}) = E_{z∼Q_s^{⊗n}} ρ(z) with ρ(z_1, ..., z_n) = T(ω_{z_1} ⊗ ··· ⊗ ω_{z_n}). This is multilinearity and the linearity of T. Since the loss L(s, ρ) = 1 − ⟨x_s|ρ|x_s⟩ is linear in ρ, the error of T on σ_s is the risk of the state-valued decision rule ρ(·) in the classical experiment {Q_s^{⊗n}}, so classical minimax bounds apply to every quantum protocol. Mixedness enters here, and the purity of the target enters through L: one output cannot be close to two different pure targets.

**The family.** Put λ′ = 1/(d′ − 1 + κ) and μ′ = κλ′. For ε > 0 and s ∈ {±1}^{d′−1} let u_s ∝ e_1 + ε Σ_{k=2}^{d′} s_k e_k be a unit vector, σ′_s = λ′I + (μ′ − λ′)|u_s⟩⟨u_s| on span(e_1, ..., e_{d′}), and σ_s = wσ′_s ⊕ ((1 − w)/(d − d′))I on the remaining coordinates, with b = e_1. Its eigenvalues are λ_max once, λ_min (d′ − 1) times and (1 − w)/(d − d′), which lies in [λ_min, λ_max] exactly by the hypothesis, and the trace is 1. The target is x_s ∝ e_1 − a Σ_k s_k e_k with a = (κ − 1)ε/(1 + κ(d′ − 1)ε²).

**Loss split.** The vectors v_k(s_k) ∝ a s_k e_1 + e_k, k = 2, ..., d′, are orthogonal to x_s, and their Gram matrix has largest eigenvalue 1, so 1 − |x_s⟩⟨x_s| ≥ Σ_k |v_k⟩⟨v_k| and L(s, ρ) ≥ Σ_k ℓ_k(s_k, ρ), where ℓ_k depends on s only through s_k and ℓ_k(+, ρ) + ℓ_k(−, ρ) ≥ 2c_0²a²ρ_{11}, c_0² = 1/(1 + (d′ − 1)a²). With A = (d′ − 1)a² ≤ 1/16, an output with ρ_{11} ≤ 1/2 has fidelity at most 1/2 + √A/(1 + A) to every target (Cauchy-Schwarz on the e_1 component), so its loss is at least 1/4. Replacing ℓ_k by 1/(4(d′ − 1)) on such outputs keeps L ≥ Σ_k ℓ̃_k and gives ℓ̃_k(+, ρ) + ℓ̃_k(−, ρ) ≥ c_0²a² for every ρ.

**The ensemble.** Let p = (κ − 1)/2 ≥ 1 and let q_u be the density proportional to |⟨u, z⟩|^{2p} on the real unit sphere of R^{d′}. A Gaussian computation gives E_{q_u}|z⟩⟨z| = λ′I + (μ′ − λ′)|u⟩⟨u|, so σ_s is the mixture of the pure states |z⟩⟨z|, z ∼ q_{u_s}, with weight w, and of the fixed state on the remaining coordinates. For unit vectors at angle ψ, with t = sin²(ψ/2),

  BC(q_u, q_{u′}) = ∫_0^π |cos²f − t|^p df / ∫_0^π cos^{2p} f df ≥ 1 − (I/2) t,  I = (κ − 1)²/(κ − 2),

by convexity of t ↦ |c − t|^p for p ≥ 1. Neighbours s, s′ (one coordinate apart) have t ≤ ε², so the n-fold experiments satisfy TV(Q_s^{⊗n}, Q_{s′}^{⊗n}) ≤ √(nwI)·ε.

**Assouad step.** Take ε = 2/(3√(nwI)). Under the condition of (i), A ≤ 1/16 and a ≥ (16/17)(κ − 1)ε. Averaging over s and pairing neighbours in each coordinate,

  δ ≥ (d′ − 1)(c_0²a²/2)(1 − √(nwI)ε) = (d′ − 1)c_0²a²/6 ≥ (8/51)(1024/2601)(d′ − 1)(κ − 2)/(nw),

which is (i). For (ii), discarding copies turns a protocol into one with more copies and the same error, and at the smallest admissible n of (i) the bound already exceeds 0.0075. Proposition 4 is Le Cam's two-point bound for the two targets of the qubit family, with L(+, ρ) + L(−, ρ) ≥ 1 − |⟨x_+|x_−⟩|. ∎

## Upper bounds

Write L = λ_min and F(σ, b) = tr σ^{−1} − ⟨x_σ|σ^{−1}|x_σ⟩, which is at most (d − 1)/L.

**The protocol.** Stage 1 measures n_1 copies, forms an estimate and projects it onto the set of density matrices with spectrum at least L (for qubits: the Bloch vector is shortened to length at most 1 − 2L), which contains σ, so the distance to σ does not grow. Write σ̂ for the result, x̂ = x(σ̂), P = |x̂⟩⟨x̂| and P^⊥ = 1 − P. Stage 2 prepares a register Q in x̂ and repeats N times: apply U = exp(−iH) to Q and a fresh copy of σ, with

  Z = SWAP·(P ⊗ P^⊥σ̂^{−1}),  H = (i/N)(Z† − Z),

and discard the copy. The output is Q. The protocol uses n = n_1 + N copies, is deterministic and has no postselection. For qubits, Z exchanges one excitation between the copy and Q: it is a weak partial swap toward the direction P^⊥σ̂^{−1}x̂.

**Theorem 5 (stage 2, any d).** If ω = ‖σ − σ̂‖/L ≤ 1/2 and N ≥ 2.5/L, the output ρ satisfies

  √(1 − ⟨x_σ|ρ|x_σ⟩) ≤ √(F(σ̂, b)/N + (d − 1)ω/(LN)) + 2.5ω/(L√N) + 1.9765/(L^{3/2}N) + 2.34375/(L²N) + 4.75ω².

**Corollary 6 (qubits).** Let n be a multiple of 6, measure each Pauli axis on n/6 copies and run stage 2 with N = n/2. For n ≥ 5/L,

  δ ≤ 4/(Ln) + 8.49/(L²n^{3/2}) + 7268/(L⁴n²) + 125.12/(L³n²).

In particular δ ≤ 5.1/(Ln) for n ≥ 7300/L³, so n = 6⌈0.85/(Lδ)⌉ copies suffice whenever δ ≤ 6.98·10⁻⁴ L². For every δ, n = O(1/(Lδ) + 1/(L²√δ)) copies suffice.

For d = 2 the class is effectively {spectrum (μ, 1 − μ), λ_min ≤ μ ≤ 1/2} with λ_min + λ_max = 1, which is the hypothesis of Corollary 2. So for κ ≥ 3 and δ ≤ 6.98·10⁻⁴ λ_min², the qubit copy complexity lies between 0.0154/(λ_min δ) and 6⌈0.85/(λ_min δ)⌉.

**Corollary 7 (fixed d).** Measure an orthonormal basis of traceless Hermitian matrices, each on the same number of copies, n/2 copies in all (n a multiple of 2(d² − 1)), and run stage 2 with N = n/2. Then δ ≤ 6(d − 1)/(Ln) for n ≥ 8000d⁵/L³. With n^{3/4} copies for stage 1 instead, limsup_{n→∞} n·δ_n ≤ sup_σ F(σ, b) ≤ (d − 1)/L for fixed d and L.

**Proposition 8 (qubits, moderate accuracy).** If λ_min ≤ 0.1 and λ_max ≥ 1 − λ_min, every protocol with error δ < 0.0083 uses n > 0.2/λ_min² copies.

**Proposition 9 (qubits, every δ).** If λ_min ≤ 0.1 and λ_max ≥ 1 − λ_min, every protocol with error δ uses

  n ≥ (0.107/λ_min²)·ln(1/(11.66δ))

copies; the constant 0.107 improves to 0.177 for λ_min ≤ 0.05 and to 0.235 for λ_min ≤ 0.01. More precisely, for every t > 0 with γ = (1 − 2λ)√t/(λ + (1 − λ)t) ≥ 1, where λ = λ_min, every n-copy protocol satisfies ((1 − t/γ²)/(1 + t))ⁿ ≤ (1 + γ²)δ + (2/γ)√((1 + γ²)δ).

So no bound of the form n = O(1/(λ_min δ) + 1/λ_min²) holds for all δ (take δ = λ_min), and for moderate δ the qubit copy complexity is at least max(0.0154/(λ_min δ), (0.107/λ_min²) ln(1/(11.66δ))) and at most 80/(λ_min δ) + 145 ln(1/δ)/λ_min² (Theorem 12).

**A collective protocol for qubits.** For qubits σ^{−1} = (1 − σ)/det σ, so x_σ ∝ (1 − σ)b = s·b − c·b⊥ with s = ⟨b⊥|σ|b⊥⟩ ≥ L and c = ⟨b⊥|σ|b⟩; the target is x_σ ∝ b + τb⊥ with τ = −c/s. Stage 1 measures n_1 copies in the basis (b, b⊥) and sets ŝ = max(k/n_1, L), where k counts the outcomes b⊥. Stage 2 acts on N further copies jointly. Let J_− = Σ_i |b⟩⟨b⊥|_i and T = −J_−/(Nŝ). In the Schur basis |j, m⟩ of the b axis (b⊥ up), T|j, m⟩ = t_m|j, m − 1⟩ with u_m = t_m² = (j + m)(j − m + 1)/(Nŝ)². For a positive weight p(j, m), with P = p(J², J_z) and 𝒩 = P + T†PT = diag(n_m), n_m = p_m + u_m p_{m−1}, the map

  W = (|b⟩ ⊗ P^{1/2} + |b⊥⟩ ⊗ P^{1/2}T)𝒩^{−1/2}

is an isometry from the N copies to a qubit Q times the copies, and the output is Q. Order 0 uses p_m = 1/(1 + u_m); order k uses the iterates p^{(k)}_m = 1/(1 + u_m p^{(k−1)}_{m−1}/p^{(k−1)}_m). The protocol uses only b, L and ŝ.

**Theorem 10 (qubits, order 0).** With n_1 = N = n/2 and n ≥ max(8/L², 32/L), the collective protocol has

  δ ≤ 58/(Ln) + 304/(L⁸n⁴),

for every σ with spectrum in [L, 1 − L] and every b. Hence n = O(1/(Lδ) + 1/(L²δ^{1/4})), and with Corollary 2 the qubit copy complexity is Θ(1/(L δ)) for all δ ≤ cL^{4/3}, an absolute constant c > 0. The bound has content for n > 58/L.

**Theorem 11 (qubits, order k).** For every fixed k ≥ 0 there are constants c_k, C_k > 0, depending only on k, such that the order-k protocol with n_1 = N = n/2 has δ ≤ c_k/(Ln) + c_k/(L²n)^{2k+4} for n ≥ C_k/L². Hence n = O_k(1/(Lδ) + 1/(L²δ^{1/(2k+4)})) for every fixed k. The constants c_k, C_k are not computed for k ≥ 1.

**Theorem 12 (qubits, every δ).** Let the order of the collective protocol depend on the stage-1 outcome, k = ⌊(0.3/g − 1)/5.0047⌋ with g = 1/(Nŝ²). With n_1 = N = n/2 and n ≥ 100/L²,

  δ ≤ 40/(Ln) + 0.14 exp(−nL²/14),

for every σ with spectrum in [L, 1 − L] and every b. Hence n = 80/(Lδ) + 145 ln(1/δ)/L² copies (rounded up to an even integer) suffice for every δ ≤ 1/2.

**Corollary 13 (qubit copy complexity).** For λ_min ≤ 1/4 (κ ≥ 3) and δ ≤ 0.0075, the number of copies needed for qubits is Θ(1/(λ_min δ) + ln(1/δ)/λ_min²): Theorem 12 gives the upper bound, Corollary 2 and Proposition 9 the lower bound (for 0.1 < λ_min ≤ 1/4 the first term dominates and Corollary 2 suffices).

**Proof of Theorems 10 and 11.** Let g = 1/(Nŝ²) and a_P = sup √(p_m/n_{m+1}), ε_P = sup_{m<j} √p_m |n_{m+1}^{−1/2} − n_m^{−1/2}|.
(A) For every state Σ of the N copies, √(1 − ⟨x|ρ|x⟩) ≤ (a_P‖(T − τ)Σ^{1/2}‖_2 + |τ|ε_P)/√(1 + |τ|²). Indeed ⟨x⊥|W = P^{1/2}(T − τ)𝒩^{−1/2}/√(1 + |τ|²), and since T lowers m by one, P^{1/2}(T − τ)𝒩^{−1/2} = P^{1/2}𝒩_+^{−1/2}(T − τ) + τP^{1/2}(𝒩_+^{−1/2} − 𝒩^{−1/2}) with 𝒩_+ = n(J_z + 1).
(B) For Σ = σ^{⊗N}, ‖(T − τ)Σ^{1/2}‖_2² = (s − |c|²)/(Nŝ²) + |c|²(1/ŝ − 1/s)², and after division by 1 + |τ|², using s/(s² + |c|²) ≤ 1/L, this is at most (s/ŝ)²/(LN) + (s/ŝ − 1)².
(C) For order 0 and g < 1: |n_m − 1| ≤ g, a_P ≤ (1 − g)^{−1/2} and ε_P ≤ 2g²(1 − g)^{−3/2}, from n_m − 1 = q_m d_m w_m with q_m = u_m/(1 + u_m), d_m = u_m − u_{m−1}, w_m = 1/(1 + u_{m−1}) and their differences in m.
(D) For n_1 ≥ 16/L, E(s/ŝ − 1)² ≤ 7/(Ln_1): on {k/n_1 ≥ s/2} the clipping does not increase |ŝ − s| and the binomial variance gives 4/(Ln_1); the complement has probability at most exp(−n_1 s/8) by a Chernoff bound, and s² exp(−n_1 s/8) ≤ exp(−n_1 L/8) ≤ 3/(Ln_1).
Squaring (A) with (y + z)² ≤ 2y² + 2z² and averaging over stage 1 with (B), (C), (D) gives δ ≤ 57.3/(Ln) + 8(4/3)³·16/(L⁸n⁴) for n_1 = N = n/2, n ≥ 8/L² (so g ≤ 1/4) and n ≥ 32/L. For order k, write the weights as functions of a real variable t on [−j − k − 1, j], where u has |u′| ≤ 2g, |u″| ≤ 2g² and u‴ = 0, and 1 + u ≥ 1/2 for g ≤ 1/(4k + 4). By induction p^{(k)} and its first k + 2 derivatives are bounded by constants depending only on k, and n^{(k)}_m − 1 = (1 − p^{(k)})(e^{−Δ_k} − 1) where the shift difference Δ_k of log(p^{(k)}/p^{(k−1)}) is O_k(g^{k+1}) with its derivatives. So |n_m − 1| = O_k(g^{k+1}), a_P ≤ 1 + O_k(g) and ε_P = O_k(g^{k+2}), and the same averaging gives Theorem 11. ∎

**Proof of Theorem 12.** Fix a ladder j, put M = Nŝ and continue u(t) = (j + t)(j − t + 1)/M² to complex t, with p^{(0)} = 1/(1 + u). Define h_0(t) = (1 − p^{(0)}(t))(u(t) − u(t − 1))/(1 + u(t − 1)) and h_k(t) = (1 − p^{(k)}(t))(h_{k−1}(t) − h_{k−1}(t − 1))/(1 + h_{k−1}(t − 1)). Then p^{(k+1)} = p^{(k)}/(1 + h_k) and n^{(k)} = 1 + h_k. Let Ω_r be the set of complex t within distance r of [−j, j], R = 0.3/g and r_k = R − 1 − 5.0047k. For g ≤ 1/50, Re(1 + u) ≥ 0.604 on Ω_R (only the real part of u enters, not its size, so u ≫ 1 is allowed), hence |p^{(0)}| ≤ 1/0.604 and |1 − p^{(0)}| ≤ 1 there, and |h_0| ≤ 2.649g on Ω_{r_0}. Cauchy's estimate on discs of radius 4.0047 bounds the shift difference of h_{i−1} by its supremum divided by 4.0047, which gives sup_{Ω_{r_i}} |h_i| ≤ 0.3 sup_{Ω_{r_{i−1}}} |h_{i−1}|. At the order k above, r_k ≥ 0, so on the real ladder the weights are positive, |n_m − 1| ≤ 11.24 g e^{−0.0722/g}, a_P² ≤ 1.144 and ε_P ≤ 12.69 g e^{−0.0722/g}. Inserting this into (A) and averaging over stage 1 with (B) and (D) as before, with g ≤ 1/(NL²) = 2/(nL²) ≤ 1/50, gives δ ≤ 39.6/(Ln) + 0.1352 exp(−nL²/14). Both terms are at most δ/2 once n ≥ max(100/L², 80/(Lδ), (14/L²) ln(0.28/δ)), and this maximum is at most 80/(Lδ) + 145 ln(1/δ)/L² for δ ≤ 1/2. ∎

**Proof of Theorem 5.** Write E = σ̂^{−1}(σ − σ̂), so ‖E‖ ≤ ω, and β = −P^⊥Ex̂, |β| ≤ ω. One checks Z² = 0, ‖H‖ ≤ 1/(LN), and that the partial trace H̄ = tr_C[H(1 ⊗ σ)] = (i/N)(|β⟩⟨x̂| − |x̂⟩⟨β|) generates the rotation ψ_k = e^{−ikH̄}x̂ in the plane of x̂ and β. Let H′ = H − H̄ ⊗ 1, ξ = ‖H‖ + ‖H̄‖ ≤ 1.25/(LN) ≤ 1/2, and f_k = 1 − ⟨ψ_k|ρ_k|ψ_k⟩ for the state ρ_k after k steps.
(1) Expanding W = e^{iH̄}e^{−iH} to second order, the first-order terms and the commutator terms vanish in expectation because tr_C[(1 ⊗ σ)H′] = 0, and the remainder is at most 2ξ³. So f_{k+1} ≤ f_k + D_k + 2ξ³, where D_k is the second-order (Lindblad-type) term.
(2) Splitting ρ_k into its blocks along ψ_k and its complement gives D_k ≤ N_k + 3‖H′‖²√f_k, with N_k = tr[(|ψ_k⟩⟨ψ_k| ⊗ σ)H′(Q_k ⊗ 1)H′] ≥ 0.
(3) At k = 0, N²N_0 = tr(P^⊥σ̂^{−1}σσ̂^{−1}P^⊥) − |β|² ≤ F(σ̂, b) + (d − 1)‖σ − σ̂‖/L², and moving from x̂ to ψ_k changes √N_k by at most 2‖H′‖ω.
(4) The recursion f_{k+1} ≤ f_k + c√f_k + e gives √f_k ≤ √(ke) + kc/2, which yields the first four terms.
(5) Since σ^{−1}b ∝ (1 + E)^{−1}x̂ = (1 − ⟨x̂|E|x̂⟩)x̂ + β + O(ω²), the final rotation ψ_N agrees with x_σ up to √(1 − |⟨ψ_N|x_σ⟩|²) ≤ 4.75ω² for ω ≤ 1/2.
(6) √(1 − ⟨x|ρ|x⟩) ≤ √(1 − ⟨ψ|ρ|ψ⟩) + √(1 − |⟨x|ψ⟩|²) for pure x, ψ. ∎

**Proof of Corollaries 6 and 7.** On the event ω > 1/2, charge infidelity 1, with probability at most 16M_4/L⁴ for the moments M_2 ≥ E‖σ̂ − σ‖², M_4 ≥ E‖σ̂ − σ‖⁴. On its complement, square Theorem 5 with (a + b)² ≤ (1 + ε)a² + (1 + 1/ε)b² and take expectations. For Pauli tomography with m copies per axis, the Bloch error e has E|e|² ≤ 3/m and E|e|⁴ ≤ 15/m², so M_2 = 3/(4m) and M_4 = 15/(16m²); with ε = 1, N = n/2 and m = n/6 this is Corollary 6. In dimension d the basis tomography gives E‖e‖_2² ≤ d/m and E‖e‖_2⁴ ≤ (d² + 7d)/m², which gives Corollary 7. For the limit, take n^{3/4} copies for stage 1 and use that F(·, b) is Lipschitz on the class. ∎

**Proof of Proposition 8.** Let λ = λ_min, r = 1 − 2λ, b = e_1, σ_0 = diag(1 − λ, λ) and σ_1 its rotation by the Bloch angle φ = 2λ; both lie in the class. Their root fidelity satisfies 1 − F(σ_0, σ_1) = r² sin²(φ/2)/(1 + F) ≤ λ²/2, so F^n ≥ 1 − nλ²/2 ≥ 0.9 for n ≤ 0.2/λ². The targets are at an angle Θ with tan Θ = r sin φ/(1 − r cos φ), and Θ ≥ 0.6343 for all λ ≤ 0.1 (the minimum is at λ = 0.1). The Bures angle is a metric, does not grow under channels, and equals arcsin √(infidelity) between a pure state and any state, so Θ ≤ 2 arcsin √δ + arccos(F^n). Hence arcsin √δ ≥ (0.6343 − arccos 0.9)/2 and δ ≥ 0.0083. ∎

**Proof of Proposition 9.** Let r = 1 − 2λ and σ_u = λI + r|u⟩⟨u| = Λ(|u⟩⟨u|) with the depolarizing channel Λ(ρ) = rρ + λ tr(ρ) I; σ_u has spectrum (1 − λ, λ). A protocol T with error δ gives the channel T′ = T ∘ Λ^{⊗n}, which maps |u⟩^{⊗n} to within infidelity δ of x(σ_u). Take the ring u_φ = (cos θ, e^{iφ} sin θ), t = tan²θ, and b = e_1. For qubits σ^{−1} ∝ I − σ, so x(σ_{u_φ}) ∝ e_1 − γe^{iφ}e_2 after a fixed sign change, and |u_φ⟩^{⊗n} = Σ_l √p_l e^{ilφ}D_l in the Dicke basis, p_l = C(n, l)t^l/(1 + t)ⁿ. With y_l = ⟨0|T′(|D_l⟩⟨D_l|)|0⟩ and C_s = ⟨0|T′(|D_s⟩⟨D_{s+1}|)|1⟩, averaging the fidelity over φ keeps only phase-free terms, positivity of the Choi matrix gives |C_s|² ≤ y_s(1 − y_{s+1}), and regrouping by Dicke level gives the deficit identity

  (1 + γ²)(1 − avg F) ≥ M := Σ_k p_k D_k + γ²p_n y_n,  D_k = (√(1 − y_k) − √(ρ_k y_{k−1}))²,  ρ_k = γ²p_{k−1}/p_k,

so M ≤ (1 + γ²)δ. Writing 1 − y_k = ρ_k y_{k−1} + ζ_k with |ζ_k| ≤ 2√(ρ_k D_k) + D_k, dividing by π_k = ρ_1···ρ_k and summing with alternating signs telescopes the left side. The alternating sum Σ_k (−1)^k/π_k equals (1 − t/γ²)ⁿ, and for γ ≥ 1 the remaining terms are at most (M + 2√M/γ)/p_0 by Cauchy-Schwarz. With p_0 = (1 + t)^{−n} this is the displayed inequality. For the logarithmic form take the smaller t with γ = 1, which exists for λ ≤ 0.1464, use √(2δ) ≥ L/(1 + √2) for L = ((1 − t)/(1 + t))ⁿ and ln((1 − t)/(1 + t)) ≥ −2t/(1 − t); the constant λ²(1 − t)/(4t) decreases in λ and equals 0.1078 at λ = 0.1. ∎

## Scope

- The lower bounds hold for every protocol on n copies, with joint operations and any workspace, and for every d. Theorem 1 needs κ ≥ 3 and, in form (ii), δ ≤ 0.0075; Proposition 4 holds for every n. The constants are not optimized: on the qubit family the exact optimum lies about 5 to 15 times above Theorem 1.
- The hard families use b = e_1, a fixed vector. The upper bounds hold for every b and every σ in the class, including degenerate spectra. The constants of the upper and lower bounds differ by a factor of about 330 for qubits, and for qubits the rate is settled up to constants by Corollary 13; the constants of the upper bound lie about 5200 times (first term) and 1400 to 2700 times (second term) above those of the lower bounds. Theorems 10 to 12 hold for qubits only, and their stage 2 is a joint operation on N copies (a Schur transform and a rotation in each two-level block); its gate cost is not analysed here. On the qubit family the exact worst case of the order-0 protocol is about 1.6/(λ_min n) to 1.8/(λ_min n), well below the constant 58 of Theorem 10. Proposition 9 uses complex states; the real family of Proposition 8 covers the bound n > 0.2/λ_min² with real states only. In fixed dimension d the upper bound (d − 1)/λ_min matches the lower bound min(d′ − 1, κ)/λ_min up to constants only when κ is at least of order d.
- The condition d ≥ κ + 1 is necessary for Corollary 3 but not sufficient: some admissible d′ with d′ − 1 ≥ κ must exist.
- The proofs are written out above, with the proof of Theorem 5 in condensed form (Claim). Theorem 5 is checked against an exact simulation of stage 2 in d = 2, 3, 4 (with b on eigenvectors and degenerate spectra), every step of its proof along exact trajectories, and the full qubit protocol by Monte Carlo up to n ≈ 6·10⁷, where n·δ is close to 2/λ_min. The identities of the family, the moments of the ensemble, the Bhattacharyya bound and every constant are checked numerically and in exact fractions, and the exact optimum for the qubit family and for the two-point qubit family comes from semidefinite programs in double precision. Not formalized in Lean.

## Files

- `sim/lb_check.py`: asserts for the family (spectrum, trace, target, the operator inequality of the loss split) for d up to 6, for the moments of the ensemble, for the Bhattacharyya bound, for the constants of Theorem 1, and for the comparison with the exact qubit optimum.
- `sim/check_family.py`: exact-fraction constants, the family with d′ < d, Lemma 1 on a random two-copy channel, the exact optimum on the two-point qubit family against Proposition 4 and Theorem 1(i), and the trivial protocol that outputs e_1.
- `sim/check_upper.py`: exact simulation of stage 2 in any d, asserts for every inequality of Theorem 5, the moment bounds of the tomography, the arithmetic of Corollaries 6 and 7, Proposition 8, and the full qubit protocol against the exact optimum (`check_upper.py [quick]`).
- `sim/collective_core.py`, `sim/check_collective.py`: exact evaluation of the collective protocol in the Schur basis, checked against a construction on the full 2^N space for N = 5, 6, 7; inequality (A) on more than 300 exact cases; the constants of (C) and (D); the order-k weights for k ≤ 3; and the full protocol at λ_min = 0.1, n = 800 by an exact sum over stage 1 (a few minutes on one core).
- `sim/log_consts.py`, `sim/check_log.py [--fast]`: every constant of the proof of Theorem 12 recomputed with asserts; the decay of the induction at random complex points of the domains; the bounds on the real ladders for N up to 20000; a high-precision check at order 107; and the exact infidelity in the Schur basis at λ_min = 0.1 and 0.05.
- `sim/check_ring.py`: the family and Dicke amplitudes of Proposition 9, the deficit identity, the inequality of Proposition 9 on random and optimal covariant channels, the covariant optimum against the optimum over all channels for small n, and the constants of the logarithmic form.
- `sim/qubit_sdp.py`: the exact optimal n-copy protocol for the real qubit family (`qubit_sdp.py n λ [grid]`).

## References

1. B. Go, H. Kwon, S. Park, D. Patel, M. M. Wilde, Sample-based Hamiltonian and Lindbladian simulation: non-asymptotic analysis of sample complexity, arXiv:2412.02134 (2024).
2. B. Park, K. Jeong, D. Ahn, Sample-based quantum linear solver and bounds on Krylov-state sampling, arXiv:2610.23138 (2026).

## Use of AI

The proofs, the scripts and this text were developed with Claude Opus 5.5.

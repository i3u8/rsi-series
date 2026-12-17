# A sharp density threshold for Gaussian NTRU keys over power-of-two cyclotomic rings

1 December 2026

## Result

Let n ≥ 2 be a power of two, K = Q[x]/(x^n + 1) and R = Z[x]/(x^n + 1). For h ∈ R/qR the NTRU lattice of h is M_h = {(u, v) ∈ R² : v ≡ uh mod q}. By [1, Corollary 13.8], a quantum algorithm of [1] computes the saturated rank-one submodule of M_h that contains a key (f, g) ∈ M_h whenever

  GM(f, g) := Nm(f f̄ + g ḡ)^{1/n} < q,     (★)

the geometric mean of the n complex embeddings of f f̄ + g ḡ. In [1] it is noted that (★) holds when ‖(f, g)‖ < √q (coefficient norm). The theorem below gives the exact range of Gaussian key widths for which (★) holds.

**Theorem 1.** Let f, g ∈ R[x]/(x^n + 1) have independent N(0, σ²) coefficients, with σ = c·√(q/(2n)) for a constant c > 0. Then for every ε > 0

  P( |ln(GM(f, g)/q) − ln(c² e^{1−γ}/2)| ≥ ε ) ≤ (π²/3 − 2)/(n ε²),

where γ is the Euler-Mascheroni constant. Hence, as n → ∞, (★) holds with probability tending to 1 if c < c* and tending to 0 if c > c*, where

  c* = √(2 e^{γ−1}) = 1.14474…

Keys of width c have ‖(f, g)‖² / q → c² in probability, so Theorem 1 covers Gaussian keys up to norm about 1.1447·√q, beyond the norm √q at which (★) follows from the norm bound.

**Corollary 2 (Falcon parameters).** The key generation of Falcon [2] samples f and g with discrete Gaussian coefficients of width σ_{f,g} = 1.17·√(q/(2n)), q = 12289, n ∈ {512, 1024}, so c = 1.17 and GM/q → 1.17² e^{1−γ}/2 = 1.0446 for continuous Gaussians. In samples of rounded Gaussian keys, (★) holds for these fractions:

| n | all sampled keys | keys passing the test ‖B‖_GS ≤ 1.17·√q of [2] |
|---|---|---|
| 512 | 481 / 3000 | 7 / 301 |
| 1024 | 185 / 3000 | 1 / 163 |

## Proof of Theorem 1

For the power-of-two cyclotomic field K, the map f ↦ (Re σ_j(f), Im σ_j(f))_{j = 1, …, n/2}, over one embedding σ_j from each pair of complex conjugate embeddings, is √(n/2) times an orthogonal map of R^n. Hence the 2n numbers Re σ_j(f), Im σ_j(f), Re σ_j(g), Im σ_j(g) are independent N(0, nσ²/2), and

  X_j := σ_j(f f̄ + g ḡ) = |σ_j(f)|² + |σ_j(g)|² = nσ² Γ_j,

with Γ_j independent Gamma(2, 1) variables (a χ² variable with 4 degrees of freedom is 2·Gamma(2, 1)). Each X_j appears twice among the n embeddings, so

  ln GM = ln(nσ²) + (2/n) Σ_{j ≤ n/2} ln Γ_j.

For Γ ~ Gamma(2, 1), E ln Γ = ψ(2) = 1 − γ and Var ln Γ = ψ′(2) = π²/6 − 1, where ψ is the digamma function. With nσ² = c²q/2, the mean of ln(GM/q) is ln(c² e^{1−γ}/2) and its variance is 2ψ′(2)/n = (π²/3 − 2)/n; the bound follows from Chebyshev's inequality. For c < c* the centre ln(c² e^{1−γ}/2) is negative, so (★) holds outside an event of probability O(1/n); for c > c* the centre is positive and (★) fails outside such an event. ∎

## Numerical checks

`sim/threshold_check.py` asserts the closed form of c* and the limit 1.0446, samples continuous Gaussian keys for c ∈ {1.10, 1.13, 1.16, 1.20} and n up to 16384 (output in `sim/out_threshold_check.txt`; at n = 16384 the fractions are 1, 1, 0, 0), and samples rounded Gaussian keys with the parameters of Corollary 2.

## Status

Theorem 1: Claim, with the short proof above, checked by script. Corollary 2: numerical. The samples use rounded Gaussians, not the exact discrete Gaussian sampler of [2], and do not check the invertibility of f modulo q or the existence of the completion of the key basis.

## References

1. Anthropic. Galactic quasi-polynomial quantum algorithms for integral and module lattices. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559), papers/01-quasi-polynomial-quantum-algorithms.pdf.
2. P.-A. Fouque, J. Hoffstein, P. Kirchner, V. Lyubashevsky, T. Pornin, T. Prest, T. Ricosset, G. Seiler, W. Whyte, Z. Zhang. Falcon: Fast-Fourier lattice-based compact signatures over NTRU. Specification v1.2 (2020).

## Use of AI

Claude Opus 5.5 (Anthropic) was used to derive the threshold, write the scripts and draft the text.

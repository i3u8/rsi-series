# Purity amplification: exact optimality of overhang removal for the principal eigenstate

1 Dec 2026

## Setting

Quantum purity amplification [1] maps n copies of an unknown mixed state ρ on C^d to m copies of a chosen eigenvector ψ_k of ρ. The figure of merit is the worst case over the unitary orbit of a fixed spectrum p. The all-site utility is inf Tr[ψ_k^{⊗m} T(ρ^{⊗n})], over channels T from (C^d)^{⊗n} to (C^d)^{⊗m}. The one-site utility restricts the output to the symmetric subspace and scores one output copy. By symmetry the optimal channel is covariant. It acts separately on each Schur-Weyl sector, labelled by a Young diagram s with n boxes and at most d rows. In each sector the covariant channels form a simplex whose vertices are labelled by the admissible environment diagrams μ (s/μ a horizontal strip of m boxes, with the conventions of [1]). The rule of overhang removal [1, Def. 2] picks one vertex μ\* in every sector. In [1] it is proved asymptotically optimal, exactly optimal for depolarized inputs, and sector-wise optimal under row-gap conditions. For the eigenstate with the second largest eigenvalue it can fail. For the principal eigenstate (k = 1), exact optimality for every n is expected [1, Outlook].

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Exact optimality of overhang removal, k = 1, every spectrum | depolarized spectra (every n, m, d), sectors with row gaps [1] | **every spectrum**: all-site d = 3, n ≤ 18, m ≤ 6; d = 4, n ≤ 11, m ≤ 4; d = 5, n ≤ 8, m ≤ 3; one-site d = 3, n ≤ 14, m ≤ 5; d = 4, n ≤ 9, m ≤ 4; d = 5, n ≤ 7, m ≤ 3 (Theorem 1); **d = 3, one output: every n ≤ 100**, and every sector with s_1 + s_2 − 2s_3 ≤ 100 (Theorem 3) |
| Comparison with removal from the last row, k = 1 | | **overhang removal wins in every sector, for every n, d and spectrum**: m = 1, and every m when the first row exceeds the second by at least m (Theorem 2) |

Write f_μ(s, p) for the utility of the vertex μ in sector s at spectrum p. With the target placed in coordinate d and t = p_1 its eigenvalue, f_μ = N_μ / s_s(p), where s_s is the Schur polynomial and

N_μ(p) = Σ_ν α_ν(s, μ) t^{n−|ν|} s_ν(x),  α_ν = multinom(m; m_1, ..., m_d) Π_{i: m_i>0} [Π_{j<d} (l_i − k_j)\_{(m_i)} / Π_{j≠i} (l_i − l_j − 1)\_{(m_i)}],

with x the other eigenvalues, ν running over the diagrams interlacing s with d − 1 rows, falling factorials (·)\_{(r)}, l_i = s_i − i, k_j = ν_j − j and m_i = s_i − μ_i. For the one-site utility, tracing m − 1 symmetric outputs gives the convex combination Σ_i w_i N^{(1)}_{s−e_i} of m = 1 numerators, with w_i = (1/m) Π_j (l_i − l^μ_j) / Π_{j≠i} (l_i − l_j), l^μ_j = μ_j − j [1, Lemma S2.1]. These weights sum to 1 by the residue theorem applied to Π_j (z − l^μ_j)/Π_j (z − l_j).

**Theorem 1.** For k = 1 and the ranges in the table, f_{μ\*}(s, p) ≥ f_μ(s, p) for every sector s, every admissible μ and every spectrum p with p_1 maximal, including degenerate and rank-deficient spectra. So overhang removal is exactly optimal there, for the all-site utility and for the one-site utility.

*Proof.* The utility is linear on the simplex of each sector and a covariant channel scores the same at every point of the orbit, so it suffices to compare vertices at each spectrum. Substitute t = z_0 + x_1, x_i = z_i + x_{i+1}, x_{d−1} = z_{d−1}, which maps z ≥ 0 onto the ordered cone with p_1 maximal (the Schur polynomials are symmetric in x, so the order of x is no restriction). For every pair (s, μ ≠ μ\*) in the ranges, every coefficient of N_{μ\*} − N_μ in z is a nonnegative rational, computed exactly (`sim/cert_all.py`, `sim/cert_one.py`). This covers 13,123 all-site and 4,493 one-site pairs. ∎

**Checks of the formulas.** The product formula for α_ν agrees with an orthonormal Gelfand-Tsetlin construction to 3·10⁻¹⁵ (`sim/alpha_fit.py`), with SU(2) Clebsch-Gordan coefficients for d = 2 (`sim/d2check.py`), and with a channel built directly in tensor space for d = 3, n ≤ 4, m ≤ 3, all μ, both utilities (`sim/brute_force.py`). The same code reproduces the failure window of [1] for the second eigenstate, from l = 5(7 − √7)/42 at spectrum (1 − l, 4l/5, l/5) (`sim/k2check.py`); there the certificate fails, as it should.

**Theorem 2 (every n and d).** Let k = 1 and let p_1 be maximal. (a) For m = 1, in every sector, f_{μ\*} ≥ f_{s−e_d}. (b) For the all-site utility and every m, in every sector with s_1 − s_2 ≥ m (where μ\* = s − m e_1), f_{μ\*} ≥ f_{s−m e_d}.

*Proof.* Scale t = 1, so 0 ≤ x_i ≤ 1. Then f_μ = E_{P_q}[α_ν(μ)] for the distribution P_q(ν) ∝ s_ν(x) on the box lattice I(s) = Π_i [s_{i+1}, s_i]. (1) From the product formula, α_ν(μ\*) is nonincreasing and α_ν(s − m e_d) nondecreasing in each ν_i on I(s), so c(ν) = α_ν(μ\*) − α_ν(s − m e_d) is nonincreasing. (2) At the maximally mixed point, P_1(ν) is proportional to dim ν = Π_{a<b} (ν_a − ν_b + b − a)/(b − a), which is log-supermodular, since every factor is a log-concave function of ν_a − ν_b. (3) The ratio s_ν(x)/s_ν(1) is nonincreasing in ν: with X = diag(x), 0 ≤ X ≤ 1 and the projector P from W_ν ⊗ C^{d−1} onto W_{ν+e_i}, Tr π_{ν+e_i}(X) = Tr[P(π_ν(X) ⊗ X)] ≤ Tr[P(π_ν(X) ⊗ 1)] = (dim(ν + e_i)/dim ν) Tr π_ν(X), because the partial trace of P commutes with π_ν(U) and so is a scalar. (4) Steps (2) and (3) give the condition of Holley's inequality [2], P_1(a ∨ b) P_q(a ∧ b) ≥ P_1(a) P_q(b), so P_q lies stochastically below P_1 on I(s), and E_q[c] ≥ E_1[c] = 0. The last equality holds because every covariant channel has the same utility at the maximally mixed input. ∎

For d = 2 and m = 1, Theorem 2 covers every sector, as does [1]. For d = 3 and m = 1 it leaves only the comparison of removal from the first and the second row in sectors with three distinct row lengths.

**Theorem 3 (d = 3, one output).** Let d = 3, m = 1, k = 1. Overhang removal is exactly optimal, for every spectrum, in every sector s with s_1 + s_2 − 2s_3 ≤ 100; in particular for every n ≤ 100.

*Proof.* Adding a full column, s → s + (1, 1, 1), leaves every f_μ unchanged: α_ν depends only on differences of row lengths, the diagrams ν shift by (1, 1), and both N_μ and the Schur polynomial s_s gain the factor t·x_1·x_2. So it suffices to take s = (A, B, 0). Comparisons with removal from the last row are covered by Theorem 2, and for A = B the only alternative is removal from the last row. For A > B > 0 and A + B ≤ 100, all 2,450 comparisons of removal from row 1 (the overhang choice) with removal from row 2 have nonnegative rational coefficients on the ordered cone (`sim/cert_d3_row12.py 100`). The difference vanishes at the spectrum (1/2, 1/2, 0), so the inequality is tight there. ∎

## Scope

- Theorem 1 is computer-assisted: exact rational arithmetic for the listed ranges of (d, n, m). The weights of the one-site utility are taken from [1, Lemma S2.1] and checked against an independent construction.
- Theorem 2 is a written proof; `sim/proof_check.py` checks its steps (1) to (3) in exact arithmetic on sampled sectors.
- The full statement for every n, beyond Theorems 2 and 3, is not covered; for d = 3 and one output copy it is open only in sectors with s_1 + s_2 − 2s_3 > 100.

## Files

- `sim/qpa.py`: Gelfand-Tsetlin construction of the covariant channels and their sector utilities.
- `sim/cert_all.py d nmax m1,m2,...`: certificates of Theorem 1, all-site (for example `cert_all.py 3 18 1,2,3,4,5,6`).
- `sim/cert_one.py d nmax m1,m2,...`: certificates of Theorem 1, one-site, with the closed-form weights.
- `sim/alpha_fit.py`, `sim/d2check.py`, `sim/brute_force.py`, `sim/k2check.py`: the checks of the formulas.
- `sim/cert_d3_row12.py NMAX`: the certificates of Theorem 3 (about 7 minutes for NMAX = 100).
- `sim/proof_check.py`: the steps of Theorem 2.
- `sim/scan.py`: partitions and a numerical scan over spectra.

## References

1. Z. Li, E. Theil, A. W. Harrow, I. Chuang. Quantum purity amplification for arbitrary eigenstates and multiple outputs. arXiv:2605.21570 (2026).
2. R. Holley. Remarks on the FKG inequalities. Communications in Mathematical Physics 36 (1974).

## Use of AI

The programs, the certificates, the proofs and this text were developed with Claude Opus 5.5.

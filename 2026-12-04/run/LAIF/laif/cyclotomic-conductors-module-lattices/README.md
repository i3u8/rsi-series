# Module lattices over cyclotomic rings of other conductors

Written 1 Dec 2026.

In [1], quasi-polynomial quantum algorithms are given for module lattices of polylogarithmic rank over the power-of-two cyclotomic rings Z[x]/(x^n + 1): the canonical filtration (Theorem A of [1]) and the shortest vector, shortest independent vectors and closest vector problems within factors O(kn) (Theorem B of [1]). Other cyclotomic fields are not treated in Theorems A to D of [1] ([1, Section 9.6]). Starting from the remark in [1, Section 9.2] that (Λ, ζ²) is a module lattice of half the ring degree and twice the rank, the same restriction of scalars carries Theorems A and B to every cyclotomic conductor divisible by 4 whose odd part m has small φ(m). This includes the rings x^n − x^{n/2} + 1 and the ring x^768 − x^384 + 1. Redoing Part 3 of [1] over real cyclotomic rings with a tower of subfields of small degree in place of the quadratic tower gives the same results for every conductor whose largest prime factor is polylogarithmic in n, such as the powers of 3. For a prime conductor p, the subfields of Q(ζ_p)^+, whose rings of integers have the Gaussian periods as bases, give the same results when the largest prime factor of p − 1 is polylogarithmic in p; for Z[x]/(Φ_701) the tower has steps of degree at most 7. Search Module-LWE with a uniform matrix over Z[ζ_c]/(q), Module-SIS and the dense rank-one submodule of NTRU lattices follow for the same conductors. The classical reduction from approximate search SVP on module lattices to Module-SIS of [7] holds for every conductor and every modulus. A second statement records lower bounds on the work of these algorithms at the parameter sets of ML-KEM, ML-DSA and Falcon, from the explicit sampling ranks in [1]. A different cyclotomic generalization, of a quantum sieve for coset and quantum LWE states with prime-power moduli, is given in [2].

## Results

**Setting.** For a conductor c with φ(c) = n, a module lattice of conductor c and rank k is a Euclidean lattice Λ of rank kn over Z, with rational inner products, together with an isometry ζ of Λ with Φ_c(ζ) = 0. For c = 2^a this is Definition 9.3 of [1]. The finitely generated Z[ζ_c]-submodules of K^ℓ, K = Q(ζ_c), with the canonical norm divided by √n, are examples.

**Lemma 1.** Let c = 2^a·m with a ≥ 2 and m odd, and n' = 2^{a−1}. If (Λ, ζ) is a module lattice of conductor c and rank k, then (Λ, ζ^m) is a module lattice over Z[y]/(y^{n'} + 1) of rank k·φ(m) in the sense of [1, Definition 9.3], with the same underlying Euclidean lattice. Its encoding is computed from that of (Λ, ζ) in polynomial time.

*Proof.* ζ^m is an isometry. Over C, ζ is diagonalizable (it is an isometry) and its eigenvalues are primitive c-th roots of unity. Their m-th powers are primitive 2^a-th roots of unity, so (ζ^m)^{n'} = −1. The rank over Z is kφ(c) = k n' φ(m). The matrix of ζ^m in the given basis is a power of the matrix of ζ. ∎

**Theorem 1 (conductors 2^a·m).** Let c = 2^a·m with a ≥ 2 and m odd, n = φ(c), and k' = k·φ(m). For module lattices of conductor c and rank k, the statements of Theorems A and B of [1] hold with (n', k') in place of (n, k): the canonical filtration is computed, and SVP, SIVP and CVP are solved within the approximation factors of [1, Theorem B] for rank k' and ring degree n' (these factors are O(k'n') = O(kn)). The numbers of steps are those of [1] for (n', k'), which are quasi-polynomial in n when k·φ(m) ≤ log^{O(1)} n. The terms of the canonical filtration are Z[ζ_c]-submodules.

*Proof.* Apply Theorems A and B of [1] to (Λ, ζ^m) (Lemma 1). The canonical filtration, the minima, the normalized determinants, distances and discrete Gaussians are defined by the Euclidean lattice alone ([1, Section 9.2]), so the outputs answer the questions for (Λ, ζ). The terms of the canonical filtration are fixed by every isometry of Λ, in particular by ζ. ∎

Examples (k = 1, 2, ... fixed, n growing):

| Conductor c | Ring | φ(m) | Rank used in [1] |
|---|---|---|---|
| 3·2^a | Z[x]/(x^n − x^{n/2} + 1), n = 2^a | 2 | 2k |
| 9·2^a | Z[x]/(x^n − x^{n/2} + 1), n = 3·2^a, e.g. x^768 − x^384 + 1 | 6 | 6k |
| 5·2^a, 17·2^a, 257·2^a, 65537·2^a | Φ_c, Fermat primes | 4, 16, 256, 65536 | φ(m)·k |
| 15·2^a | Φ_c | 8 | 8k |

More generally any fixed odd m, or m with φ(m) ≤ log^{O(1)} n, gives a quasi-polynomial bound. For rank one, ideals of all cyclotomic fields are covered in [1, Theorem 26.3] within n^{O(1)} times the root discriminant; Theorem 1 gives the factor O(n) for the conductors above and adds every rank k ≥ 2.

**Proposition 2 (work at standard parameter sets).** In [1, Remark 23.9], every terminating execution of the algorithm of Theorem A of [1] on a module lattice of ring degree n and rank k calls the Gaussian sampler on lattices of rank over Z greater than n^{52k²}. Writing down one vector of such a lattice takes at least that many steps. For the module lattices of rank k = d + m + 1 through which [1] treats Module-LWE of rank d with m samples ([1, Section 9.6]), and for the rank-two NTRU module lattices, this gives the following lower bounds on the work of these algorithms (implied by [1]):

| Parameter set | n | k | Steps of the algorithm of [1] at least |
|---|---|---|---|
| ML-KEM-512 | 256 | 5 | 2^10400 |
| ML-KEM-768 | 256 | 7 | 2^20384 |
| ML-KEM-1024 | 256 | 9 | 2^33696 |
| ML-DSA-44 | 256 | 9 | 2^33696 |
| ML-DSA-65 | 256 | 12 | 2^59904 |
| ML-DSA-87 | 256 | 16 | 2^106496 |
| Falcon-512 (rank-two module) | 512 | 2 | 2^1872 |
| Falcon-1024 (rank-two module) | 1024 | 2 | 2^2080 |

These are lower bounds for the algorithms of [1] only, not for other algorithms. The value for ML-KEM-512 is the one given in [1, Section 9.6]. As stated in [1, Section 9.6], the keys of Falcon and the rounded samples of ML-DSA are outside the hypotheses of the theorems of [1], and its families of ML-KEM-like and ML-DSA-like parameters have growing n.

### Smooth conductors

Theorem 1 needs a factor 4 in the conductor and charges the rank with φ(m). The following statement removes both conditions at the price of the largest prime factor of c. It redoes Part 3 of [1] over the real cyclotomic ring Z[ζ_c + ζ_c^{−1}], with the quadratic tower of [1] replaced by a tower of subfields of small degree.

**Notation.** Let c ≥ 3, n = φ(c), P(c) the largest prime factor of c, and r = P(c). Write c = d_t and choose divisors d_{i−1} = d_i/p_i with p_i a prime dividing d_i, down to d_0 ∈ {1, 2}. Put E_i = Q(ζ_{d_i})^+ and O_i = Z[ζ_{d_i} + ζ_{d_i}^{−1}], the ring of integers of E_i [5, Proposition 2.16], and drop the steps with E_i = E_{i−1}. Then E = E_t = Q(ζ_c)^+ has degree N = n/2, each E_i/E_{i−1} is Galois of degree p_i, p_i − 1 or (p_i − 1)/2, so at most r, and O_i = O_{i−1}[θ] with θ = ζ_{d_i} + ζ_{d_i}^{−1} is free over O_{i−1} with basis 1, θ, ..., θ^{r_i − 1}, r_i = [E_i : E_{i−1}]. For a field F of the chain of degree N_F put c_F = (|Δ_F|/N_F^{N_F})^{1/(2N_F)}. Lattices over O_F, metrics, degrees and slopes (normalized by N_F) are those of [1, Part 3], and Res = Res_{F/F'} is the restriction of scalars to a smaller field F' of the chain, with the form h' = (1/[F:F']) Tr_{F/F'} ∘ h as in [1, Lemma 23.1]. A module lattice of conductor c and rank k is a lattice of rank 2k over O_E, with ζ + ζ^{−1} acting as θ_1, and its canonical filtration as a Euclidean lattice is its canonical filtration over O_E (as in [1, Definition 15.6, Lemma 15.7], which use only that ζ is an isometry).

**Theorem 3 (conductors with small prime factors).** There is a constant C, which may depend on the constant c_s of [1, Definition 9.5], such that for every conductor c ≥ 3 the following holds for module lattices of conductor c and rank k, given by at most β bits, with

m* = ⌈(2n)^{C(k+r)²} · 2^{C(k+r)⁴}⌉, r = P(c).

(a) Canonical filtration. The statements (a) to (c) of [1, Theorem A] hold with this m*, except that the expected number of steps with a Gaussian sampling oracle is at most 2^{C log(2n) · log m*}(m*β)^C. Under the hypothesis (Sampler) of [1] (a consequence of [1, Corollary 1.5]) the canonical filtration is computed with zero error within 2^{C log² m*}β^C quantum steps.

(b) Decoding, SIVP, CVP and Gaussian sampling. Let ν_c = (rd_K/n)^{1/2} ≤ 1, where rd_K = |Δ_K|^{1/n} is the root discriminant of K = Q(ζ_c); it is the normalized determinant of Z[ζ_c] with the norm of the Setting. Under (Sampler), parts (a) to (d) of [1, Theorem B] hold for these module lattices (for rank r = kn over Z), with m* formed with k + 1 in place of k, and with the following changes: in (a), γ ν_c > 2 in place of γ > 2; in (b), Φ_r/ν_c in place of Φ_r; in (c), the bounds (1 + 4Φ_r²/ν_c⁴)^{1/2} L and (¼ + Φ_r²/ν_c²)^{1/2} nd_r(Λ), and 0.49 ν_c in place of 0.49; in (d), ς ≥ ς_ε(r) ηdet(Λ)/ν_c.

The bounds are quasi-polynomial in n exactly when k + P(c) ≤ log^{O(1)} n.

Examples (k ≤ log^{O(1)} n):

| Conductor c | Ring Z[ζ_c] | r = P(c) |
|---|---|---|
| 3^b | Z[x]/(x^{2·3^{b−1}} + x^{3^{b−1}} + 1) | 3 |
| 2^a·3^b, e.g. x^768 − x^384 + 1 | Z[x]/(x^n − x^{n/2} + 1) | 3 |
| 3^b·5^e | Φ_c | 5 |
| p^b, p fixed | Φ_{p^b}(x) = Φ_p(x^{p^{b−1}}) | p |
| products of the primes up to B, B ≤ log^{O(1)} n | Φ_c | B |

For c = 2^a·3^b with b growing, Theorem 1 uses the rank 2·3^{b−1}·k, while Theorem 3 uses r = 3.

The proof follows Part 3 of [1] with the lemmas below.

**Lemma 4 (restriction of scalars).** Let F' ⊂ F be fields of the chain, r' = [F : F'], and O' ⊂ O their rings of integers.

(a) For every lattice X over O_F, μ(X) = μ_Z(Res_{F/Q} X) + ln c_F, where Res_{F/Q} X carries the form (1/N_F) Σ_v h_v. In particular μ(Res M) = μ(M) + ln(c_{F'}/c_F) ≤ μ(M) + ½ ln r' for every lattice M ≠ 0 over O, and N_F^{−1/2} ≤ c_F ≤ √2.

(b) If Y is a semistable lattice over O', then Y ⊗_{O'} O, with the form h'_{v'} at every place v above v', is semistable over O and has the same slope.

(c) μmax(Res M) ≤ μmax(M) + ½ ln r' for every lattice M ≠ 0 over O.

(d) For every lattice L of rank one over O, μmin(Res L) ≥ deg L − 2 ln c_F + ln c_{F'} − ½ ln N_F ≥ deg L − ln n.

*Proof.* (a) For X = O_F with h_v = 1 the left side is 0, and Res_{F/Q} O_F has covolume |Δ_F|^{1/2} N_F^{−N_F/2} for the form (1/N_F)Tr, so the right side is −ln c_F + ln c_F = 0. Replacing X = a·e by an ideal multiple and scaling the weights changes both sides by −(1/N_F) ln Nm a − ½ mean_v ln w_v ([1, Lemma 10.5, (Index) and (Scaling)]). Every lattice has a filtration by saturated submodules with quotients of rank one, degrees are additive along it, and quotient metrics commute with Res, so (a) holds in every rank. Applied to M over O and to Res M over O' (the composite of the forms is again (1/N_F) Σ_v h_v) this gives the formula for μ(Res M), and (c_{F'}/c_F)² = r' rd_{F'}/rd_F ≤ r', as |Δ_{F'}|^{r'} divides |Δ_F|. Finally 1 ≤ rd_F ≤ rd_K, and rd_K = ∏_{p^e ∥ c} p^{e − 1/(p−1)} ≤ ∏_{p^e ∥ c} p^{e−1}(p − 1) = n = 2N, because (p/(p − 1))^{p−1} < e ≤ p for p ≥ 3; the same argument for the subfield Q(ζ_d)^+ gives rd_F ≤ 2N_F, so c_F² = rd_F/N_F ∈ [1/N_F, 2].

(b) The degree of a rank-one lattice a·e is preserved by ⊗O (Nm_F(aO) = Nm_{F'}(a)^{r'}, and the weight at v is that at v'), so slopes are preserved. The Galois group of F/F' acts semilinearly on Y ⊗ O, permutes the places above each v' and preserves the forms, so it preserves degrees. Hence the first term W of the canonical filtration of Y ⊗ O is Galois-stable. By Galois descent W ⊗ Q = W' ⊗_{F'} F for an F'-subspace W' of Y ⊗ Q, and W = (Y ∩ W') ⊗ O, since (Y ∩ W') ⊗ O is saturated in Y ⊗ O (O is projective over O') and has the same span. If W ≠ Y ⊗ O, then μ(Y ∩ W') = μ(W) > μ(Y ⊗ O) = μ(Y), which contradicts semistability.

(c) Let X1 be the first term of the canonical filtration of Res M; it is semistable. The map f: X1 ⊗ O → M, y ⊗ a ↦ a y, is O-linear and nonzero. At a place v above v' it sends y ∈ (X1)_{v'} ⊂ ⊕_{w | v'} M_w to its component y_v, and h_v(y_v, y_v) ≤ Σ_w h_w(y_w, y_w) = r' h'_{v'}(y, y), so mean_v ln‖f‖_v ≤ ½ ln r'. By (b) and the slope inequality [1, Lemma 10.6], μmax(M) ≥ μ(X1) − ½ ln r'.

(d) Write L = a·y0 with weights w, so deg L = −(1/N_F) ln Nm a − ½ mean_v ln w_v. For the form (1/N_F) Tr(w x x') the dual lattice of a is N_F w^{−1}(a D_F)^{−1}, with D_F the different. This is isometric to the rank-one lattice (a D_F)^{−1} with weights N_F²/w, of degree −deg L + ln rd_F − ln N_F = −deg L + 2 ln c_F. By (c) for F' = Q and (a), μmax_Z((Res_{F/Q} L)^∨) ≤ −deg L + 2 ln c_F + ½ ln N_F, so μmin_Z(Res_{F/Q} L) ≥ deg L − 2 ln c_F − ½ ln N_F. Every quotient of Res_{F/F'} L over O' is a quotient over Z, and by (a) its slope over O' exceeds its slope over Z by ln c_{F'}. This gives the first inequality, and the second follows from c_F ≤ √2, c_{F'} ≥ N_{F'}^{−1/2} and N_F, N_{F'} ≤ n/2. ∎

**Lemma 5 (rank-one submodules from the first term).** Let F' ⊂ F, r' = [F : F'], M a lattice of rank two over O with deg M = 0, and X1 the first term of the canonical filtration of Res M. If μ(X1) > ½ ln r', then F·X1 is a line, ℓ0 = M ∩ F·X1 is a saturated submodule of rank one, X1 ⊆ Res ℓ0, and deg ℓ0 ≥ μ(X1) − ½ ln r'.

*Proof.* Let f be the map of the proof of Lemma 4(c). By that proof μmax(M) ≥ μ(X1) − ½ ln r' > 0, so M has a saturated rank-one submodule ℓ0 of positive degree D0, and M/ℓ0 has degree −D0 < 0. The composite of f with M → M/ℓ0 obeys the same norm bound, and μ(X1) − ½ ln r' > −D0, so it is zero by [1, Lemma 10.6]. Hence X1 ⊆ Res ℓ0 and F·X1 = F·ℓ0, and [1, Lemma 10.6] for X1 ⊗ O → ℓ0 gives D0 ≥ μ(X1) − ½ ln r'. ∎

**Lemma 6 (the rank-one branch).** Let F' ⊂ F, r' = [F : F'], M a lattice of rank two over O with deg M = 0, ℓ0 ⊆ M a saturated submodule of rank one, and D0 = deg ℓ0.

(a) μmax(Res(M/ℓ0)) ≤ −D0 + ½ ln r' and μmin(Res ℓ0) ≥ D0 − ln n.

(b) If D0 > ½ ln n + ¼ ln r' + 3/16, then Res ℓ0 is a term of the canonical filtration of Res M, and the slopes of the canonical polygon of Res M on the two sides of its rank differ by more than 3/8.

(c) Let W be a chain of terms of the canonical filtration of Res M that contains every term at which the slopes differ by more than 3/8 (such as the chain returned by Approx with η = 1, [1, Theorem 14.1(a)]), Y1 its first nonzero element, and κ ≥ 0. If Y1 ≠ Res M and μ(Y1) > κ + ½ ln n + ln r' + 1, then ℓ = M ∩ F·Y1 is a saturated submodule of rank one with deg ℓ > κ.

*Proof.* (a) is Lemma 4(c) for the rank-one lattice M/ℓ0 of degree −D0 (Res commutes with quotient metrics, since h' is a mean of the h_v), and Lemma 4(d) for ℓ0. (b) By (a), μmin(Res ℓ0) − μmax(Res M/Res ℓ0) ≥ 2D0 − ln n − ½ ln r' > 3/8. A saturated submodule whose minimal slope exceeds the maximal slope of the quotient is a term of the canonical filtration ([1, Theorem 10.7]), and the two slopes of the polygon next to its rank are bounded by these two numbers. (c) Let X1 be the first term of the canonical filtration of Res M. Then μ(X1) = μmax(Res M) ≥ μ(Y1) > ½ ln r', and Lemma 5 gives ℓ0 = M ∩ F·X1 with D0 ≥ μ(Y1) − ½ ln r' > κ + ½ ln n + ½ ln r' + 1. By (b), Res ℓ0 lies in W. As Y1 is the least nonzero element of the chain W, Y1 ⊆ Res ℓ0, so F·Y1 = F·ℓ0, ℓ = ℓ0 and deg ℓ = D0 > κ. ∎

**Lemma 7 (descent of forms).** Let F' ⊂ F, r' = [F : F'], O = O'[θ] as in the notation, d the conductor of F (d = d_i for F = E_i), and b_0, ..., b_{r'−1} the basis of F dual to 1, θ, ..., θ^{r'−1} for Tr_{F/F'}. Let T' be a symmetric O'-bilinear form on Res M with values in O'. Then

T(x, y) = d² Σ_{j,l} T'(θ^j x, θ^l y) b_j b_l

is a symmetric O-bilinear form on M with values in O, and T_v = d² T'_{v'}|M_v at every place v above v'. In particular, if c1 h' ≤ T' ≤ c2 h', then (d² c1/r') h ≤ T ≤ (d² c2/r') h.

*Proof.* The relations Tr_{F/F'}(b_j θ^i) = δ_{ij} say that the matrices (σ_w(b_j)) and (σ_w(θ)^i), over the places w above v', are inverse to each other, so Σ_j σ_v(b_j) σ_w(θ)^j = δ_{vw}. For x = Σ_w x_w in (Res M)_{v'} = ⊕_{w | v'} M_w this gives Σ_j σ_v(b_j) θ^j x = x_v, hence σ_v T(x, y) = d² T'_{v'}(x_v, y_v). This formula shows that T is symmetric and O-bilinear, and, as h'_{v'}(x_v, x_v) = (1/r') h_v(x_v, x_v), it gives the bounds. The b_j lie in the inverse different D_{F/F'}^{−1} ⊆ D_{F/Q}^{−1}. The element Φ_d'(ζ_d) generates the different of Q(ζ_d) and divides d (differentiate x^d − 1 = Φ_d(x) g(x)), so d D_{F/Q}^{−1} lies in Z[ζ_d] ∩ F = O. Hence d b_j ∈ O and T has values in O. ∎

**Lemma 8 (Gaussian sums over cosets).** Let F be a totally real field of degree N_F with ring of integers O, tr(x²) = mean_v x_v², w0 ∈ F ⊗ R and s > 0. Then

Σ_{x ∈ w0 + O} exp(−π tr(x²)/s²) ≤ e^{π/(4s²)} (√2 s)^{N_F} / V(½) ≤ e^{π/(4s²)} (1.6 s (N_F/2 + 1)^{1/2})^{N_F},

where V(½) is the volume of the ball of radius ½ for tr.

*Proof.* For x ≠ x' in w0 + O the arithmetic and geometric mean give tr((x − x')²) ≥ |Nm(x − x')|^{2/N_F} ≥ 1, so the balls B(x, ½) are disjoint. For y ∈ B(x, ½), tr(x²) ≥ ½ tr(y²) − tr((x − y)²) ≥ ½ tr(y²) − ¼. Averaging over B(x, ½) and summing over x bounds the sum by e^{π/(4s²)} V(½)^{−1} ∫ exp(−π tr(y²)/(2s²)) dy = e^{π/(4s²)} (√2 s)^{N_F}/V(½). Finally 1/V(½) = Γ(N_F/2 + 1)(2/√π)^{N_F} ≤ (N_F/2 + 1)^{N_F/2}(2/√π)^{N_F}, and 2√2/√π < 1.6. ∎

**Lemma 9 (a prime of small norm).** For every c ≥ 3 there is a prime ideal p of O_E with O_E/p ≅ F_ℓ for a rational prime ℓ ≤ c^{O(1)}, and it is found deterministically in time polynomial in c.

*Proof.* By the theorem on the least prime in an arithmetic progression [3] there is a prime ℓ ≡ 1 mod c with ℓ ≤ C c^L for absolute constants C and L (one may take L = 5.2 [4]). It splits completely in Q(ζ_c), hence in E. Search the primes ℓ ≡ 1 mod c in increasing order, choose a ∈ F_ℓ^* of order c, and put α = a + a^{−1} and p = (ℓ, θ_1 − α). For c = p^b one may instead take the prime of O_E above p, which is totally ramified, of norm p. ∎

**Changes to the proof of [1].** Here F is any field of the chain, N = [F : Q], d its conductor, and r' the degree of the step below F. The proof of Theorem 3 is that of [1, Part 3] with the following changes.

1. [1, Definition 15.6, Lemma 15.7]: θ_1 acts as ζ + ζ^{−1}; the constant of (15.1) is c_E.
2. [1, Lemma 15.2(a)]: 1, θ_1, ..., θ_{N−1} with θ_j = ζ^j + ζ^{−j} is a Z-basis of O_F (not orthogonal); |θ_{j,v}| ≤ 2 still holds.
3. [1, Lemma 15.2(b)], used in Lemma 19.2, the proof of Lemma 22.9 and Proposition 25.4: d D_{F/Q}^{−1} ⊆ O_F (proof of Lemma 7). As O_F^♯ = N D_{F/Q}^{−1}, this gives d O_F^♯ ⊆ N O_F ⊆ O_F and d²(O_F^♯)² ⊆ N² O_F, on which tr = (1/N) Tr_{F/Q} takes values in N·Tr_{F/Q}(O_F) ⊆ Z. So the form d² tr ∘ ϕ of [1, Lemma 19.2(a)] has values in Z on O_F^♯ Σ, although tr(O_F) need not lie in Z. The factor 4 becomes d² and 2 becomes d. Proposition 25.4 enters only through [1, Corollaries 24.8 and 24.9].
4. [1, Lemma 15.5(a)]: the determinant of O_F^r is (|Δ_F|/N^N)^{r/2}, and nd(M) = c_F e^{−μ(M)}.
5. [1, Lemma 19.2(a), Proposition 19.3]: the sampling instance uses d² in place of 4 and S = 2⁴ d² N G; Θ0(N, m_Z) becomes (d/2)Θ0(N, m_Z). All later uses enter through ln Θ0.
6. [1, Proposition 19.7]: J = ⌈log₂ N⌉ in place of log₂ N.
7. [1, proof of Lemma 22.9]: the two Gaussian sums are bounded by Lemma 8; with d in place of 2 the final bound gains a factor e^{π/2}(C N d²)^N.
8. [1, proof of Lemma 22.13(3)]: b = d² tr ∘ (q + χ²) in place of 4 tr ∘ (q + χ²), with the widths that bound Φ from below scaled by d/2, as in item 7.
9. [1, Definition 22.2]: Δ = 2^{δ² + r²} d N log D. Every new factor (N d² in item 7, a0 in item 12) is absorbed by Θ ≃ Δ^{C_Θ}, and the order of choice of the constants in [1, Remark 23.7] is unchanged. With this, [1, Theorem 14.1] holds over O_F with ln m* ≤ Cδ²(ln(2N/η) + δ² + r²).
10. [1, Lemma 23.1(a) to (c)]: O = O'[θ] with the power basis of the notation, h' = (1/r') Tr ∘ h, and (c) is replaced by Lemma 4(a).
11. [1, Lemma 23.1(e)]: replaced by Lemma 7.
12. [1, Lemma 23.2, Construction 23.4, Proposition 23.5]: Approx runs over O' on Res Π of rank 2r'. The rank-one branch uses the threshold κ'' with e^{2κ''} the least power of two at least 8 n r'² e^{2κ} and returns M ∩ F·Y1 (Lemma 6(c)); the form branch returns T of Lemma 7, with pW(1) ≤ κ'', so that a0 ≃ C_a d² n r'² e^{C r'²} Θ0(N)⁴.
13. [1, Lemma 23.6, Remark 23.9]: the recursion has depth at most log₂ N; each level runs Approx at rank 2r' ≤ 2r, with ln m* ≤ C(r² ln 2n + r⁴).
14. [1, Lemma 15.3, Theorem 24.5, Construction 24.6]: the prime of norm 2 is replaced by the prime of Lemma 9. The number of lattices U_S is less than 4δ ℓ^{δ²/4}, and η_U = 1/(3N) < ½ ln ℓ / N.
15. [1, Appendix C, (C.1), Lemmas C.3(b) and C.4(b)]: coordinates are computed with the trace-dual basis of item 2; only bit lengths change, by factors polynomial in N.

*Proof of Theorem 3.* (a) A module lattice of conductor c and rank k is a lattice of rank δ = 2k over O_E with the same canonical filtration. The rank-two algorithms over the fields of the chain are built from the bottom: over Q by Gauss reduction ([1, Construction 23.4] for N = 1), and over E_i by item 12 with the algorithm over E_{i−1} as rank-two oracle. Their correctness is [1, Proposition 23.5(a)] with Lemmas 6 and 7. Approx over O_E is [1, Theorem 14.1] with items 1 to 9 and 15, and Find and Verify are [1, Construction 24.6] with item 14. For the bounds, item 9 gives ln m* ≤ C k²(ln 2n + k² + r²) for the outer Approx and item 13 gives ln m* ≤ C(r² ln 2n + r⁴) inside the rank-two algorithms. Both are at most C((k + r)² ln 2n + (k + r)⁴), and the rank-two algorithms are always called at rank two, so the ranks do not compound. Unrolling the recursion of item 13 as in [1, Lemma 23.6] gives the number of steps; the quantum statement follows as [1, Corollary 9.9]. (b) [1, Sections 11 and 13] use the ring only through the isometry ζ ([1, Definition 11.9 and the remark after it]), except the list decoding of [1, Corollary 11.17] for γ ≤ 2 and [1, Lemma 11.10(c)]. The embedding lattice X = (Λ × 0) + R(t, 1), with w times the norm of the Setting on the last coordinate, has X/Λ ≅ R with nd(X/Λ) = w ν_c in place of w, as the power basis is not orthonormal. So (11.3) of [1] gives nd(D)^j ≤ λ^{j+1}/(w ν_c), and the decoder of [1, Corollary 11.15] returns the list if 2ϱ < ν_c ndmin(Λ), and otherwise the list or a sublattice W ≠ 0 with nd(W) ≤ 2ϱ/ν_c. This gives part (a) of [1, Theorem B] for γ ν_c > 2. In the proof of [1, Theorem B(d)] the radius λ0 must satisfy λ0 < ν_c ndmin(Λ*), which holds for ς ≥ ς_ε(r) ηdet(Λ)/ν_c; with this width [1, Corollary 13.2] gives vectors of norm at most Φ_r λ/(κ_r ν_c), hence part (b). In the proof of [1, Theorem B(c)] take ½ κ_r^{−1/2} ν_c α_{i+1} ≤ ϱ_i < ½ ν_c α_{i+1}; then α_{i*}/κ_r ≤ 2ϱ_{i*−1}/ν_c, and Steps 4 and 5 of that proof give the bounds of part (c). The algorithms of [1, Theorem B] reduce to canonical filtrations of module lattices of conductor c and ranks k and k + 1, to which (a) applies. ∎

### Module-LWE, Module-SIS and NTRU

**Notation.** Let c ≥ 3, n = φ(c), R = Z[ζ_c], R_q = R/qR, and give R^k the norm ‖x‖² = (1/n) Σ_σ |σ(x)|², summed over the n embeddings of K = Q(ζ_c) and the k entries. With this norm R^k is a module lattice of conductor c and rank k with nd(R^k) = ν_c, where ν_c = (rd_K/n)^{1/2} ≤ 1 and rd_K = |Δ_K|^{1/n}. The coefficients of x ∈ R are its coordinates in the power basis 1, ζ, ..., ζ^{n−1}, and τ_c² is the largest eigenvalue of the Gram matrix ((1/n) Tr(ζ^{i−j}))_{0 ≤ i, j < n} of this basis, so that ‖x‖ ≤ τ_c ‖coefficients of x‖₂. For c = 2^a, τ_c = ν_c = 1. Let ν'_c = 1 if c = 2^a·m' with a ≥ 2 and m' odd, and ν'_c = ν_c otherwise. Let c̃ = lcm(2, c) (R does not change if c is replaced by c̃), and let w = w(q) be the number of primes that divide both q and c̃. Module-LWE, the lattices Λ_A and Λ_A^ω, the numbers λ_q = ω^{d/k} q^{m/k}, θ_q, t0 = 10(ln n + 2), σ, α_e, B0 and p0 are those of [1, Definitions 12.1, 12.5 and 12.8], over R, and k = d + m. The algorithm for the canonical filtration is that of Theorem 3, with m* formed with k* = k + 1, or, for c = 2^a·m' with a ≥ 2 and m' odd, that of Theorem 1, with m* formed with k*·φ(m') and the ring degree 2^{a−1}, where k* = max{k + 1, 2J − 1} as in [1, Theorem C].

**Lemma 12 (the power basis).** Let ω(c) be the number of prime factors of c. Then τ_c² ≤ 3^{ω(c)+1}, ν_c^{−2} ≤ 1.25^{ω(c)}, and τ_c/ν_c ≤ √3·2^{ω(c)}.

*Proof.* For an integer t let u = c/gcd(t, c). The trace Tr(ζ^t) is the Ramanujan sum μ(u)φ(c)/φ(u), so the entry of the Gram matrix at (i, j) has absolute value 1/φ(u) if u is squarefree and vanishes otherwise. For |t| < n ≤ c, at most 2nu/c + 1 values of t give a fixed u. Hence every row sum of the absolute values is at most Σ_u (2nu/c + 1)/φ(u) over the squarefree u | c, which is at most 2 ∏_{p | c}(1 + p/(p − 1)) + ∏_{p | c}(1 + 1/(p − 1)) ≤ 2·3^{ω(c)} + 2^{ω(c)} ≤ 3^{ω(c)+1}, and the largest eigenvalue is at most the largest row sum. Next, |Δ_K| = c^n ∏_{p | c} p^{−n/(p−1)} gives ν_c^{−2} = ∏_{p | c} (1 − 1/p) p^{1/(p−1)}. The factor is 1 for p = 2 and at most 1.20 for p = 3, 5, 7, 11. For p ≥ 13, ln((1 − 1/p) p^{1/(p−1)}) < ln p/(p − 1) ≤ (ln 13)/12 < ln 1.25. Finally 3^{ω+1}·1.25^ω = 3·3.75^ω ≤ 3·4^ω. ∎

**Lemma 13 (ideals dividing q).**

(a) The sum of Nm(a)^{−1} over the ideals a of R that divide q is at most 3 e^{2w} ln(2q).

(b) For uniform A1 ∈ R_q^{d×d}, the probability that A1 is invertible is at least e^{−4w}/(2 ln^{1/2}(2q)), and at least ½ if q is a prime that does not divide c̃.

(c) If q is prime, at most 2^n ideals of R divide q, so θ_q ≤ 2.

(d) Let q be prime and a ⊇ qR an ideal with Nm(a) ≤ q^{n/2}. In a uniform element of a/qR the coefficients of the ζ^j with 0 ≤ j < n/2 are uniform in F_q and independent, and so are those with n/2 ≤ j < n.

*Proof.* Above a prime p ∤ c̃ lie n/f primes of norm p^f, with f the order of p modulo c, and p^f ≡ 1 mod c̃. Write c̃ = p^v c' with p ∤ c'. Above a prime p | c̃ lie g = φ(c')/f primes of norm p^f, with f the order of p modulo c', each with ramification index φ(p^v) [5, Theorem 2.13]. If c' ≥ 3, then p^f ≡ 1 mod c' gives p^f > c' ≥ φ(c') ≥ g; if c' ≤ 2, then g = f = 1.
(a) The sum is at most ∏_p (1 − Nm(p)^{−1})^{−1} over the primes p of R above the primes dividing q, and (1 − y)^{−1} ≤ e^{2y} for y ≤ ½. A prime p | c̃ contributes at most exp(2g/p^f) ≤ e², or (1 − 1/p)^{−1} ≤ 2 if c' ≤ 2. The ℓ primes p | q with p ∤ c̃ give distinct numbers p^f ≡ 1 mod c̃, so the i-th smallest of them exceeds c̃ i ≥ 2ni, and contributes at most exp(2(n/f)/(2ni)) ≤ e^{1/i}, as in [1, Lemma 12.6(b)]. With ℓ ≤ ln q/ln 3 the sum is at most e^{2w} max{1, e ℓ} ≤ e^{2w} max{1, 2.48 ln q} ≤ 3 e^{2w} ln(2q).
(b) The probability is the product of the numbers 1 − Nm(p)^{−l} over 1 ≤ l ≤ d and the primes p of R dividing q. Using ln(1 − y) ≥ −2y for y ≤ ½, a prime p | c̃ with c' ≥ 3 contributes at least exp(−2g Σ_l p^{−fl}) ≥ exp(−4g/p^f) ≥ e^{−4}, and one with c' ≤ 2 at least ∏_{l ≥ 1}(1 − 2^{−l}) > e^{−4}. The primes p ∤ c̃ contribute at least ∏_{i ≤ ℓ}(1 − 1/(2i)) ≥ 1/(2√ℓ) as in the proof of [1, Theorem C(b)], and ℓ ≤ ln(2q). If q is a prime not dividing c̃, the n/f primes above it contribute at least (1 − 1/(q^f − 1))^{n/f} ≥ 1 − n/(q^f − 1) ≥ 1 − n/c̃ ≥ ½.
(c) The ideals dividing q correspond to the monic divisors of Φ_c in F_q[x], as R_q = F_q[x]/(Φ_c). If qR = ∏ p_i^{e_i} with g primes, their number is ∏(e_i + 1) ≤ 2^{Σ e_i} ≤ 2^n.
(d) As in the proof of [1, Lemma 12.9], a/qR is the ideal of F_q[x]/(Φ_c) generated by a monic divisor g of Φ_c of degree n − κ ≤ n/2, of dimension κ ≥ n/2 over F_q. An element of this ideal is congruent to 0 modulo g, so if its coefficients of x^j vanish for j ≥ n − κ, it is a multiple of g of degree less than deg g, hence 0. If its coefficients of x^j vanish for j < κ, it is x^κ w' with deg w' < n − κ, and w' is again in the ideal, as x is invertible modulo Φ_c; hence it is 0. So the coordinates at any κ consecutive positions determine the element, and the assertion follows as κ ≥ n/2. ∎

**Theorem 10 (Module-LWE over Z[ζ_c]).** Assume (Sampler). Let c ≥ 3, γ0 > 1 and 0 < η ≤ 1 be rational, and γ0 ν_c > 2 unless c = 2^a·m' with a ≥ 2. Let A ∈ R_q^{m×d} be uniform, let the kn coefficients of (s, e) ∈ R^d × R^m be independent integer-valued random variables x with E x² ≤ σ_s² for those of s and E x² ≤ σ_e² for those of e, and suppose (Large modulus) of [1, Theorem C], (q/ω)^{dm/k} ≥ θ_q t0^k.

(a) There are a quantum algorithm and a number ϱ with e^{−η/3} ν_c λ_q ≤ γ0 ϱ ≤ e^{−η/4} ν_c λ_q, as in [1, Theorem C(a)], that compute with zero error within 2^{C log² m*} β^C steps the list of all solutions (s̃, ẽ) with ‖(s̃, ẽ)‖_ω ≤ ϱ or a sublattice W ≠ 0 of Λ_A^ω with nd(W) ≤ γ0 ϱ. If

α_e ≤ ν_c q^{−d/k} / (2^η γ0 τ_c (kn)^{1/2}), (Small ratio, conductor c)

then every output other than ‘failure’ is a list of at most (1 + 2/v_J)^{J−1} pairs that contains (s, e), except with probability, over A, s and e, at most 7 e^{2w} (3/2)^k ln(2q) e^{−ηn/5} + exp(−η² kn/B0⁴) + p0; for γ0 ν'_c > 2 the list consists of (s, e) alone.

(b) Part (b) of [1, Theorem C] (arbitrary secrets) holds, with A1 invertible with probability at least e^{−4w}/(2 ln^{1/2}(2q)), and at least ½ if q is a prime not dividing c̃.

(c) Part (c) of [1, Theorem C] (rounded samples, q prime) holds with the hypothesis |x| ≤ B0 σ_s ≤ (ν_c/τ_c)(q/n)^{1/2} on the coefficients of s, and with (Small ratio, conductor c).

(d) In particular, let q be a prime with q^{dm/k} ≥ 2 (10(ln n + 2))^k and 3 τ_c σ (kn)^{1/2}/(ν_c ν'_c) ≤ q^{m/k}, and let the coefficients of (s, e) satisfy E x² ≤ σ² and |x| ≤ Bσ with B ≥ 1. Then for c and a rational γ0 with 2.1/ν'_c ≤ γ0 ≤ 2.12/ν'_c (for example γ0 = 21/10 if c = 2^a·m' with a ≥ 2) the algorithm of (a) returns (s, e), or ‘failure’ with probability at most ½, except with probability at most 8 e^{2w} (3/2)^k ln(2q) exp(−n/(10B⁴)) over A, s and e, where w ≤ 1. For m = d the two conditions on q hold if q ≥ 4·10⁴(ln n + 2)⁴ and q ≥ 18 (τ_c/(ν_c ν'_c))² d σ² n.

*Proof.* The lattice Λ_A^ω is a module lattice of conductor c and rank k with nd(Λ_A^ω) = ν_c λ_q, since Λ_A has index q^{mn} in R^k. [1, Proposition 12.7] holds over R with ν_c λ_q in place of λ_q and with the bound 7 e^{2w} (3/2)^k ln(2q) e^{−ηn} for the probability: its proof uses [1, Lemma 12.4], whose multiplicities are multiples of n because the terms of the canonical filtration are R-submodules; the fact that Ax is uniform on (a_x/qR)^m, which holds in every Dedekind domain; [1, Lemma 12.6(a)], which uses only that ideals and their duals are rank-one module lattices, hence semistable, with t0 = 10(ln n + 2); and [1, Lemma 12.6(b)], replaced by Lemma 13(a), so that the sum in Step 3 is at most (3/2)^k (6 e^{2w} ln(2q) + 1). For c = 2^a·m' with a ≥ 2, [1, Corollary 12.2 and Theorem 11.14] are applied to (Λ_A^ω, ζ^{m'}) over Z[ζ^{m'}] ≅ Z[y]/(y^{n'} + 1) (Lemma 1), of rank kφ(m'), with the embedding lattice over Z[ζ^{m'}], whose power basis is orthonormal; they hold as stated, and their queries are answered by Theorem 1. Otherwise they are applied over R with J = 1, and the queries, of rank k + 1, are answered by Theorem 3. Here X/Λ_A^ω ≅ R has nd = w ν_c (proof of Theorem 3(b)), so the decoder returns the list if 2ϱ < ν_c ndmin(Λ_A^ω), and otherwise the list or a sublattice W with nd(W) ≤ 2ϱ/ν_c < γ0 ϱ. As ndmin(Λ_A^ω) > e^{−η/5} ν_c λ_q > γ0 ϱ ≥ 2ϱ/ν_c outside the probability of [1, Proposition 12.7], the list is returned. In the proof of [1, Theorem C(a)] Hoeffding's inequality bounds the sum of the squares of the coefficients of (ωs, e) by (1 + 2^{−1/2}η) kn σ_e², so ‖(s, e)‖_ω < τ_c (1 + 2^{−1/2}η)^{1/2} (kn)^{1/2} σ_e ≤ e^{−η/3} ν_c λ_q/γ0 ≤ ϱ under (Small ratio, conductor c). Part (b) is the proof of [1, Theorem C(b)] with Lemma 13(b). In part (c), nd(a_s) ≤ ‖s_i‖ ≤ τ_c B0 σ_s n^{1/2} ≤ ν_c q^{1/2}, so Nm(a_s) = (nd(a_s)/ν_c)^n ≤ q^{n/2} and Lemma 13(d) replaces [1, Lemma 12.9]; the rest is the proof of [1, Theorem C(c)] with the factor τ_c. Part (d) follows as [1, Theorem 9.1] from (a) with η = ½, as θ_q ≤ 2 by Lemma 13(c), γ0 ν'_c ≥ 2.1 > 2 and 2^{1/2}·2.12 < 3; the probability is at most (7 e^{2w} x + 1) exp(−n/(10B⁴)) ≤ 8 e^{2w} x exp(−n/(10B⁴)) for x = (3/2)^k ln(2q). ∎

**Lemma 14 (uniqueness with bounded coefficients).** Let B_s, B_e ≥ 0 be integers with 2B_e < q and A ∈ R_q^{m×d} uniform. Except with probability at most (4B_s + 1)^{dn} ((4B_e + 1) 2B_s τ_c n^{1/2}/(ν_c q))^{mn} over A, every instance (A, u) has at most one solution (s, e) whose coefficients satisfy |s_j| ≤ B_s and |e_j| ≤ B_e.

*Proof.* This is the proof of [1, Lemma 12.13], with nd(a_x) ≤ ‖x_i‖ ≤ 2 τ_c B_s n^{1/2} and Nm(a_x)/q^n = (nd(a_x)/(ν_c q))^n. A vector y ≡ 0 mod q with coefficients of absolute value at most 2B_e < q is 0, because the power basis is a Z-basis of R. ∎

**Theorem 11 (Module-SIS and module lattices of rank two over Z[ζ_c]).** Assume (Sampler), and let c ≥ 3. With the algorithm for the canonical filtration of Theorem 3 (or, for c = 2^a·m', of Theorem 1), and m* formed with k + 1 (Theorem 3) or with (k + 1)φ(m') (Theorem 1), the following are computed with zero error within 2^{C log² m*} β^C steps.

(a) For integers 1 ≤ d < k, q ≥ 2 and arbitrary A ∈ R_q^{d×k}: a vector y ≠ 0 in R^k with Ay ≡ 0 mod q, ‖y‖ ≤ Φ_{kn} (ν_c/ν'_c) q^{d/k} ≤ Φ_{kn} q^{d/k}, and every coordinate of y in a fixed orthonormal basis of K_R^k at most Φ^∞_{kn} (ν_c/ν'_c) q^{d/k} in absolute value; every coefficient of y is at most μ_c Φ^∞_{kn} (ν_c/ν'_c) q^{d/k} in absolute value, where μ_c² is the largest diagonal entry of the inverse of the Gram matrix of the power basis. Here Φ_r and Φ^∞_r are those of [1, Theorems B and D].

(b) For a module lattice M of conductor c and rank two: the unique saturated rank-one submodule L with nd(L) < nd(M), if there is one, and otherwise a certificate that M is semistable.

(c) For h ∈ R_q and the NTRU lattice M_h = {(u, v) ∈ R² : v ≡ uh mod q}, which has nd(M_h) = ν_c q^{1/2}: if M_h contains (f, g) ≠ 0 with Nm(f f̄ + g ḡ)^{1/n} < q, in particular if ‖(f, g)‖ < ν_c q^{1/2}, then the canonical filtration of M_h is 0 ⊊ L ⊊ M_h with (f, g) ∈ L, and (b) computes L.

*Proof.* (a) This is the proof of [1, Theorem D(a)]. The kernel M of y ↦ Ay has index at most q^{dn} in R^k, so nd_1(M) ≤ nd(M) ≤ ν_c q^{d/k}. The lattice R^k is an orthogonal sum of rank-one module lattices, which are semistable ([1, Lemma 11.5(b)], whose proof uses only that the terms of the canonical filtration are ζ-stable), so every sublattice of R^k has normalized determinant at least ν_c, and λ = nd(X) lies in [ν_c, ν_c q^{d/k}]. This replaces the integrality of R^k in [1]; ν_c^{−2} ≤ 1.25^{ω(c)} (Lemma 12) keeps the bit lengths polynomial. The Gaussian samples are drawn by Theorem 3(b) (part (d) of [1, Theorem B]), whose width bound is ς_ε(r) λ/ν_c, so λ/ν'_c replaces λ in Steps 2 and 3 of [1]; for c = 2^a·m' they are drawn by Theorem 1 with λ. The square of a coordinate in an orthonormal basis is ⟨y, By⟩ with B ≥ 0 of trace 1, and that of a coefficient is ⟨y, By⟩ with Tr B = (G^{−1})_{jj} ≤ μ_c², where G is the Gram matrix of the power basis; [1, Lemma A.2(b)] then gives the bounds as in Step 4 of [1]. As the algorithm tests 2kn coordinates, a sample passes all tests with probability at least 1 − 3/4 − e^{−5} − 1/8 − 2^{−4} > 0.055, and Step 3 draws up to 25 samples, as 0.945^{25} < ¼. (b) This is [1, Corollary 13.6(c)], whose proof uses only [1, Theorem 10.1, Corollary 11.4(a) and Lemma 11.5], with Theorem 3(a) (or Theorem 1) for rank two. (c) M_h has index q^n in R², so nd(M_h) = ν_c q^{1/2}. For z = (f, g) and u = f f̄ + g ḡ, the Gram matrix of the vectors ζ^i z, 0 ≤ i < n, is the matrix of the form (x, y) ↦ (1/n) Tr(x ȳ u) on the power basis, whose determinant is Nm(u) |Δ_K|/n^n = Nm(u) ν_c^{2n}. So nd(L) ≤ nd(Rz) = ν_c Nm(u)^{1/(2n)} < ν_c q^{1/2} = nd(M_h) ([1, Lemma 11.5(c)]), and [1, Corollary 13.6(a), (b)] gives the filtration. Finally nd(Rz) ≤ ‖z‖. ∎

For the conductors of Theorem 3 with k + P(c) ≤ log^{O(1)} n, and for those of Theorem 1 with kφ(m') ≤ log^{O(1)} n, the bounds of Theorems 10 and 11 are quasi-polynomial in n. The factor τ_c/ν_c of the noise is at most √3·2^{ω(c)} = n^{o(1)} by Lemma 12; the values for small c are listed by sim/lwe_constants.py (for example 1.32 for c = 9 and c = 27, 1.61 for c = 15 and c = 45, 1.84 for c = 105).

**Changes to the proof of [1] for Theorems C and D.**

1. [1, Definition 12.1]: R = Z[ζ_c] with the norm of the notation; nd(Λ_A^ω) = ν_c λ_q.
2. [1, Lemma 12.4, Definition 12.5, Lemma 12.6(a)]: unchanged, with nd(a) = ν_c Nm(a)^{1/n}.
3. [1, Lemma 12.6(b)]: Lemma 13(a), 3 e^{2w} ln(2q) in place of 5 ln(2q).
4. [1, Proposition 12.7]: ν_c λ_q in place of λ_q; probability 7 e^{2w}(3/2)^k ln(2q) e^{−ηn}.
5. [1, Theorem C(a)]: canonical filtrations by Theorem 3 (γ0 ν_c > 2, as nd(X/Λ) = w ν_c for the embedding lattice over R) or by Theorem 1 (embedding over Z[ζ^{m'}]); ‖(s, e)‖_ω ≤ τ_c times the coefficient norm; (Small ratio) gains the factor ν_c/τ_c.
6. [1, Theorem C(b)]: Lemma 13(b) for the invertibility of A1.
7. [1, Lemma 12.9, Theorem C(c)]: Lemma 13(d); B0 σ_s ≤ (ν_c/τ_c)(q/n)^{1/2}.
8. [1, Lemma 12.13]: Lemma 14.
9. [1, proof of Theorem 9.1]: θ_q ≤ 2 for every prime q (Lemma 13(c)), including the primes dividing c; γ0 ∈ [2.1/ν'_c, 2.12/ν'_c] and the factor τ_c/(ν_c ν'_c).
10. [1, Theorem D(a)]: λ ≥ ν_c from the semistability of R^k; width λ/ν'_c; 25 samples; the ∞-norm in orthonormal coordinates, and in coefficients with the factor μ_c.
11. [1, Corollary 13.8]: the Gram determinant of the ζ^i z is Nm(u) ν_c^{2n}, and nd(M_h) = ν_c q^{1/2}.

### Prime conductors

For a prime conductor p, Theorem 3 uses r = p. The field Q(ζ_p)^+ has a subfield of every degree dividing (p − 1)/2, and its ring of integers has the Gaussian periods as a Z-basis. With these subfields, the tower of Theorem 3 has steps of degree at most P((p − 1)/2), so the bounds depend on the smoothness of p − 1 instead of on p.

**Notation.** Let p ≥ 5 be prime, n = p − 1, K = Q(ζ_p), E = K^+, N = n/2, and r = P(N), the largest prime factor of N. For every divisor N_F of N, K has exactly one subfield F of degree N_F, and F ⊆ E. Let g be a primitive root modulo p, H the subgroup of (Z/pZ)^* of index N_F, f = |H| = n/N_F, and η_i = Σ_{h ∈ H} ζ^{g^i h} for 0 ≤ i < N_F, the Gaussian periods of F. Choose a chain of divisors 1 = N_0 | N_1 | ... | N_t = N with prime quotients r_i = N_i/N_{i−1}, and let F_i be the subfield of degree N_i. Each F_i/F_{i−1} is cyclic of degree r_i ≤ r. Lattices, degrees, slopes, Res and c_F are as in the notation of Theorem 3.

**Lemma 16 (Gaussian periods).** Let F ⊆ E have degree N_F, and f = n/N_F.

(a) The periods η_0, ..., η_{N_F−1} are a Z-basis of O_F, with Tr_{F/Q}(η_i η_j) = p δ_{ij} − f and |σ(η_i)| ≤ f at every place σ.

(b) |Δ_F| = p^{N_F−1} and c_F² = p^{1−1/N_F}/N_F ≤ p/N_F. The basis dual to (η_i) for Tr_{F/Q} is ((η_i − f)/p)_i, so p D_F^{−1} ⊆ O_F.

(c) The ideal 𝔭 = pO_F + Σ_i (η_i − f)O_F is the prime of O_F above p, with O_F/𝔭 ≅ F_p.

(d) For F' ⊂ F in E, (c_{F'}/c_F)² = [F : F'] p^{1/N_F − 1/N_{F'}} lies between [F : F']/p and [F : F'].

*Proof.* (a) The periods are algebraic integers in F, and each is a sum of f roots of unity. As F ⊆ E, H contains −1. The trace Tr_{K/Q}(ζ^a) is −1 for p ∤ a and p − 1 for p | a. In η_i η_j there are f pairs (h, h') with g^i h + g^j h' ≡ 0 mod p if i = j, and none otherwise, so Tr_{K/Q}(η_i η_j) = p f δ_{ij} − f², and dividing by [K : F] = f gives the trace over F. The Gram matrix pI − fJ has the eigenvalues p, with multiplicity N_F − 1, and p − f N_F = 1, so the periods are independent and their lattice has discriminant p^{N_F−1}. By the conductor-discriminant formula [5, Theorem 3.11], |Δ_F| = p^{N_F−1}, since every nontrivial character of F has conductor p. So the lattice of the periods has index 1 in O_F. (b) The discriminant is that of (a), and c_F² = rd_F/N_F. The inverse of pI − fJ is (I + fJ)/p, and Σ_j η_j = Tr_{K/Q}(ζ) = −1, which gives the dual basis. (c) The prime of K above p is totally ramified with residue field F_p, so the same holds for the prime P of O_F below it. As ζ ≡ 1 modulo the prime of K, every η_i ≡ f modulo P, so 𝔭 ⊆ P ≠ O_F. As O_F is spanned by the η_i ∈ f + 𝔭, O_F = Z + 𝔭, so O_F/𝔭 is a nonzero quotient of Z/pZ, and 𝔭 = P. (d) follows from (b). ∎

**Lemma 17 (descent of forms with a Z-basis).** Let F' ⊂ F be fields of the chain, r' = [F : F'], b_0, ..., b_{N_F−1} a Z-basis of O = O_F, b*_j the dual basis for Tr_{F/Q}, and d ≥ 1 an integer with d b*_j ∈ O for all j. Let T' be a symmetric O'-bilinear form on Res M with values in O'. Then

T(x, y) = d² Σ_{j,l} T'(b_j x, b_l y) b*_j b*_l

is a symmetric O-bilinear form on M with values in O, and T_v = d² T'_{v'}|M_v at every place v of F above the place v' of F'. If c1 h' ≤ T' ≤ c2 h', then (d² c1/r') h ≤ T ≤ (d² c2/r') h. By Lemma 16(b), d = p is allowed.

*Proof.* Duality of the bases means Σ_j σ_v(b*_j) σ_w(b_j) = δ_{vw} for all places v, w of F. For x = (x_w)_{w | v'} in (Res M)_{v'} = ⊕_{w | v'} M_w the vector b_j x has the components σ_w(b_j) x_w, so Σ_j σ_v(b*_j) b_j x is the vector with the single component x_v. As T'_{v'} is bilinear on (Res M)_{v'}, σ_v T(x, y) = d² T'_{v'}(x_v, y_v). This formula gives symmetry, O-bilinearity and, with h'_{v'}(x_v, x_v) = (1/r') h_v(x_v, x_v), the bounds. The values lie in O because T'(b_j x, b_l y) ∈ O' and d b*_j ∈ O. ∎

Lemma 17 needs no basis of O over O', so it applies to every step of the chain, whether or not O_{F_i} is free over O_{F_{i−1}}.

**Theorem 15 (prime conductors).** There is a constant C, which may depend on the constant c_s of [1, Definition 9.5], such that for every prime p ≥ 5 the statements (a) and (b) of Theorem 3 hold for module lattices of conductor p and rank k, with c = p in the conditions and factors of Theorem 3(b) (so that part (a) of [1, Theorem B] needs γ ν_p > 2), and with

m* = ⌈(2n)^{C(k+r)²} · 2^{C(k+r)⁴}⌉, r = P((p − 1)/2).

These bounds are quasi-polynomial in p for the primes p with k + P(p − 1) ≤ log^{O(1)} p. The bases of Lemma 16 are used only inside the proof of part (a); the norm of Z[ζ_p], and with it ν_p, is that of the Setting, so they add no factor to the statements of Theorem 3(b).

*Proof.* The proof is that of Theorem 3, with the chain of the notation and the following changes to the list "Changes to the proof of [1]" of Theorem 3.

1. Item 2: the Z-basis of O_F is that of Lemma 16(a). Its conjugates are bounded by f ≤ n instead of 2, and its Gram matrix for Tr_{F/Q} is pI − fJ, with least eigenvalue 1 and inverse (I + fJ)/p. In items 4, 8 and 15 (rounding, [1, Lemma 22.1] and [1, Appendix C]) the rounding errors and bit lengths change by factors at most n.
2. Item 3: d = p, as p D_F^{−1} ⊆ O_F by Lemma 16(b). Here tr(η_i) = −1/N_F, so tr(O_F) = (1/N_F)Z, and the integrality of the sampling instance of [1, Lemma 19.2(a)] follows from p D_F^{−1} ⊆ O_F as in item 3 of Theorem 3.
3. Lemma 4: in (a) the bound c_F ≤ √2 is replaced by c_F² ≤ p/N_F (Lemma 16(b)), and the ratio bound (c_{F'}/c_F)² ≤ r' holds by Lemma 16(d). In (d), 2 ln c_F ≤ ln p − ln N_F and ln c_{F'} ≥ −½ ln N_{F'} give μmin(Res L) ≥ deg L − ln p. Lemmas 5 and 6 hold with ln p in place of ln n; in item 12 the threshold is the least power of two κ'' with e^{2κ''} ≥ 8 p r'² e^{2κ}.
4. Item 4 ([1, Lemma 15.5(a)]): the determinant of O_F^r is (p^{N_F−1}/N_F^{N_F})^{r/2}.
5. Item 6 ([1, Proposition 19.7]): with c_F² ≤ p/N_F the additive constant 3.5 becomes 2.8 + ln p.
6. Item 7 ([1, proof of Lemma 22.9]): with c_F² ≤ p/N_F the bound for det ℓ gains the factor (p/(2N))^{N/2}, and the final bound becomes e^{π/2}(C N p³ B e^{−2κ})^N.
7. Item 9 ([1, Definition 22.2]): Δ = 2^{δ² + r²} p n N log D. The factors of items 1, 5 and 6 are polynomial in n and are absorbed in the same way.
8. Items 10 and 11 ([1, Lemma 23.1]): no basis of O over O' is used, and Lemma 17 with d = p replaces Lemma 7. The module O_F need not be free over O_{F'}, so Res Π is encoded as in [1, Definition C.2] by a pseudo-basis of O_F² over O_{F'}: it is the pseudo-Hermite normal form over O_{F'} of the Z-basis of O_F² given by Lemma 16(a), computed in time polynomial in n and in the bit length [6]. The metric h' is given by its pseudo-Gram matrix in this pseudo-basis, and the chain and the form returned over O_{F'} are mapped back through F·Y1 and Lemma 17. Only bit lengths change, by factors polynomial in n.
9. Item 12 ([1, Construction 23.4, Proposition 23.5]): Lemma 16(d) gives (c_{F'}/c_F)² ≥ r'/p, so the form T of the form branch satisfies T ≥ (3/10)(p²/p) g ≥ (1/3) g; a0 ≃ C_a p³ r'² e^{C r'²} Θ0(N)⁴.
10. Item 14 ([1, Lemma 15.3, Theorem 24.5, Construction 24.6]): the prime 𝔭 of Lemma 16(c), of norm p, replaces the prime of Lemma 9.

The bottom of the tower is Q, with Gauss reduction, and every level runs Approx at rank 2r_i ≤ 2r over the level below, as in Theorem 3. All new factors are polynomial in n, so ln m* keeps the form C((k + r)² ln 2n + (k + r)⁴). ∎

**Theorem 18 (Module-LWE, Module-SIS and NTRU over Z[ζ_p]).** For every prime p ≥ 5, Theorems 10 and 11 hold for the conductor p, with the algorithm of Theorem 15 in place of that of Theorem 3 and with ν'_p = ν_p. In particular Theorem 10 needs γ0 ν_p > 2, and in Theorem 10(d) the prime q must satisfy 3 τ_p σ (kn)^{1/2}/ν_p² ≤ q^{m/k} and γ0 lies in [2.1/ν_p, 2.12/ν_p]; in Theorem 11(a) the factor ν_p/ν'_p is 1. Here

τ_p² = p/(p − 1), ν_p² = p^{(p−2)/(p−1)}/(p − 1), τ_p/ν_p = p^{1/(2(p−1))}, μ_p² = 2(p − 1)/p, c̃ = 2p.

*Proof.* The proofs of Theorems 10 and 11 use the conductor only through the algorithm for canonical filtrations, which Theorem 15 provides, and through Lemmas 12 to 14, which hold for every c. For c = p, Tr(ζ^t) = −1 for p ∤ t, so the Gram matrix of the power basis is (1 + 1/n)I − (1/n)J, with largest eigenvalue 1 + 1/n = p/(p − 1) and inverse (I + J)·n/(n + 1), whose diagonal entries are 2n/(n + 1). Finally ν_p² = rd_K/n with rd_K = p^{(p−2)/(p−1)}. ∎

For p = 701, ν_701 ≈ 0.99604, so Theorem 10 needs γ0 ν_701 > 2, that is γ0 > 2.00795, and τ_701/ν_701 ≈ 1.00469.

**Example (the ring Z[x]/(Φ_701)).** Here n = 700, N = 350 = 2·5²·7, the chain has the degrees 1, 2, 10, 50, 350, and r = 7. Theorem 3 applies to this ring with r = 701, whereas Theorem 15 applies with r = 7. For h ∈ Z[x]/(q, Φ_701) and the rank-two NTRU lattice M_h, Theorem 11(b), (c) with m* formed with k + 1 = 3 gives ln m* ≤ C(100 ln 1400 + 10⁴), instead of C(704² ln 1400 + 704⁴) from Theorem 3. Theorem 11(c) holds for every modulus q ≥ 2. For q = 8192, nd(M_h) = ν_701 q^{1/2} ≈ 90.15, and the algorithm returns the saturated rank-one submodule L containing (f, g) for every (f, g) ∈ M_h with Nm(f f̄ + g ḡ)^{1/700} < q; this holds in particular when the coefficient vector of (f, g) in the power basis 1, x, ..., x^{699} has Euclidean norm less than (ν_701/τ_701) q^{1/2} ≈ 90.08, for example for all f, g with coefficients in {−1, 0, 1} (coefficient norm at most 1400^{1/2} ≈ 37.42). Theorem 10(d) needs a prime modulus and does not apply to q = 8192. The bound for this ring is fixed and far beyond any practical computation; quasi-polynomial is a statement about the primes p with P(p − 1) ≤ log^{O(1)} p, of which 701 is one instance.

Examples (these four primes occur in NTRU-HPS and NTRU-HRSS parameter sets):

| Prime p | Ring | (p − 1)/2 | r |
|---|---|---|---|
| 509 | Φ_509 | 2·127 | 127 |
| 677 | Φ_677 | 2·13² | 13 |
| 701 | Φ_701 | 2·5²·7 | 7 |
| 821 | Φ_821 | 2·5·41 | 41 |
| Fermat primes 5, 17, 257, 65537 | Φ_p | 2, 2³, 2⁷, 2¹⁵ | 2 |

### List decoding for every γ > 1

Part (a) of [1, Theorem B] for γ ≤ 2 descends from Z[ζ_c] to Z through module lattices of small rank ([1, Construction 11.13]). In [1] the descent uses the subrings of index 2 spanned by subsets of the orthonormal basis (ζ^i). For other conductors the chain of cyclotomic subrings along the divisors of c takes their place; the relative degrees are at most P(c), and the subrings, which are not orthonormal, cost a factor ν_c^{1/J} in the decoding radius.

**Notation.** Let c ≥ 3, n = φ(c), r = P(c), R = Z[ζ_c] with the norm of the Setting, and ν_d = (rd_{Q(ζ_d)}/φ(d))^{1/2} for d ≥ 1 (ν_1 = ν_2 = 1). Choose d_t = c and d_{i−1} = d_i/p_i with p_i a prime dividing d_i, down to d_0 ∈ {1, 2}, put R_i = Z[ζ_{d_i}] ⊆ R and ζ_i = ζ^{c/d_i}, so that R_0 = Z. The numbers v_J are those of [1, Lemma 11.12], v_J^J = J^{1/2}(1 + 1/J)^{(J+1)/2}.

**Lemma 19 (cyclotomic subrings).**

(a) R_i is a direct summand of R. With the norm of R it is the module lattice Z[ζ_{d_i}] of conductor d_i with the norm of the Setting, of normalized determinant ν_{d_i}, and ν_{d_i} ≥ ν_c.

(b) The degree [Q(ζ_{d_i}) : Q(ζ_{d_{i−1}})] is p_i or p_i − 1, at most r.

(c) If (Y, ζ) is a module lattice of conductor c and rank k, then (Y, ζ_i) is a module lattice of conductor d_i and rank k n/φ(d_i), with the same canonical filtration.

*Proof.* (a) Z[ζ_c] = Z[ζ_{d_i}][ζ_c], and the minimal polynomial of ζ_c over Q(ζ_{d_i}) has coefficients in Z[ζ_{d_i}]; so 1, ζ_c, ..., ζ_c^{e−1}, e = n/φ(d_i), is a basis of R over R_i, and R_i is a direct summand. Every embedding of Q(ζ_{d_i}) has e extensions to K, so the norm of R restricts to (1/φ(d_i)) Σ_τ |τ(x)|², the norm of the Setting for d_i, and nd(R_i) = ν_{d_i} (Theorem 3(b)). By the discriminant formula of Lemma 12, ν_d^{−2} = ∏_{p | d} (1 − 1/p) p^{1/(p−1)}. Each factor is at least 1, with equality for p = 2, because (1 + 1/(p − 1))^{p−1} < e ≤ p for p ≥ 3; the primes dividing d_i divide c, so ν_{d_i} ≥ ν_c. (b) φ(d_i)/φ(d_{i−1}) is p_i if p_i divides d_{i−1}, and p_i − 1 otherwise. (c) ζ_i is an isometry, and its eigenvalues are the (c/d_i)-th powers of primitive c-th roots of unity, which are primitive d_i-th roots of unity. The canonical filtration is defined by the Euclidean lattice alone. ∎

**Theorem 20 (list decoding for every γ > 1).** Assume (Sampler). Let c ≥ 3, γ > 1 rational, and J the least integer with v_J < γ ν_c^{1/J}. Then part (a) of [1, Theorem B] holds for module lattices Λ of conductor c and rank k: a number ϱ ≥ ndmin(Λ)/γ with ϱ² ∈ Q and the list of all x ∈ Λ with ‖t − x‖ ≤ ϱ are computed, the list has at most (1 + 2/v_J)^{J−1} elements, and the bounds are those of Theorem 3 with m* formed with

k* = max{k + 1, (J − 1) r + 1}.

Moreover J ≤ max{J_1(γ^{1/2}), ⌈2 ln(1/ν_c)/ln γ⌉}, where J_1(x) is the least J with v_J < x (bounded in [1, Lemma 11.12(d)] for x ≤ 2), and ln(1/ν_c) ≤ 0.112 ω(c) by Lemma 12. For γ ν_c > 2, J = 1 and this is the case of Theorem 3(b). The same holds for Module-LWE: Theorem 10 holds for every rational γ0 > 1, with J the least integer with v_J < γ0 ν_c^{1/J} and k* = max{k + 1, (J − 1) r + 1}; for c = 2^a·m' with a ≥ 2 it holds with Theorem 1 and the J of [1, Theorem C].

*Proof.* Construction 11.13 of [1] is applied with the chain R_t ⊃ R_{t−1} ⊃ ... ⊃ R_0 = Z in place of the chain R_h of [1, Definition 11.9], X^{(i)} = z^{−1}(R_i) = (Λ × 0) + R_i (t, 1), and (Z, ζ_i) as the query at level i.

Step 1 of the proof of [1, Theorem 11.14] holds verbatim: the terms of the canonical filtration of the Euclidean lattice Z are ζ_i-stable, hence R_i-submodules, and they contain every vector of norm at most λ. In [1, Lemma 11.10], (a) is unchanged, (b) holds by Lemma 19(a), and in (c) the quotient X^{(i)}/Λ is R_i with the norm w‖·‖, of normalized determinant w ν_{d_i}.

Step 2: (11.3) for X^{(i)}, Λ and F gives nd(D)^j w ν_{d_i} ≤ λ^{j+1} for the rank j of D = F ∩ Λ over R_i. For j ≥ J, [1, Lemma 11.12(c)] gives nd(D)^j ≤ (v_J ϱ)^j/ν_{d_i} ≤ (v_J ϱ)^j/ν_c, so nd(D) ≤ v_J ν_c^{−1/J} ϱ. A returned sublattice therefore has nd(W) ≤ v_J ν_c^{−1/J} ϱ, and none is returned if v_J ν_c^{−1/J} ϱ < ndmin(Λ).

Step 3: if D has rank at most J − 1 over R_i, it has rank at most (J − 1) r over R_{i−1} by Lemma 19(b), and F ∩ z^{−1}(R_{i−1}) has rank at most (J − 1) r + 1 over R_{i−1}. It is a module lattice of conductor d_{i−1} by Lemma 19(c); the queries are answered by Theorem 3 for the conductor d_{i−1}, whose largest prime factor is at most r, and for d_{i−1} ≤ 2 by [1, Theorem A] for ring degree one. The lattices D and F ∩ z^{−1}(R_{i−1}) are the kernels on F of z and of the map F → R_i/R_{i−1} induced by z. As Tr(x ȳ) ∈ Z for x, y ∈ R, nR is integral, so the sublattices of R_i, and of the orthogonal projection of R_i along R_{i−1} ⊗ R, have determinants at least 2^{−n^C}; with this in place of the bound 1 for orthonormal lattices, the bit lengths stay polynomial.

Steps 4 and 5 hold verbatim: the last level is the embedding lattice over Z, and if v_J ν_c^{−1/J} ϱ < ndmin(Λ), the points of the list have mutual distances at least λ_1(Λ) ≥ ndmin(Λ) > v_J ϱ, which gives the bound (1 + 2/v_J)^{J−1}.

In [1, Corollary 11.17], J is computed by comparing the rational numbers v_j^{2jn} and γ^{2jn} |Δ_K|/n^n, the n-th powers of v_j^{2j} and γ^{2j} ν_c², for j = 1, 2, ... Their difference at j = J is a nonzero rational number of polynomial bit length, so ln(γ ν_c^{1/J}/v_J) ≥ 2^{−(Jnβ)^C}, and a number ϱ with ndmin(Λ)/γ ≤ ϱ < ndmin(Λ) ν_c^{1/J}/v_J and ϱ² ∈ Q of at most (Jnβ)^C bits is computed from an approximation of ndmin(Λ). The chain has at most log₂ c levels, so there are at most 2 + log₂ c queries, of ranks at most k*, and J + 1 ≤ 2k* ≤ ln m*.

For the bound on J: if J' ≥ J_1(γ^{1/2}) and J' ≥ 2 ln(1/ν_c)/ln γ, then v_{J'} < γ^{1/2} and ν_c^{−1/J'} ≤ γ^{1/2}, so v_{J'} ν_c^{−1/J'} < γ.

For Module-LWE the proof of Theorem 10(a) uses the decoder only through [1, Corollary 12.2 and Theorem 11.14], which hold in the form above with v_J ν_c^{−1/J} in place of v_J; as v_J ν_c^{−1/J} ϱ < γ0 ϱ, a returned sublattice has nd(W) ≤ γ0 ϱ, and the list is returned when ndmin(Λ_A^ω) > γ0 ϱ. ∎

For fixed γ, J is O(ω(c)) = O(log n/log log n), so k* and the bounds stay quasi-polynomial in n when k + P(c) ≤ log^{O(1)} n. Values from sim/listdec_constants.py: for γ = 3/2, J = 3 for c = 9 and J = 4 for c = 15 (lists of at most 5.6 and 14.9 points); for γ = 2, J = 2 for both.

**Changes to the proof of [1] for part (a) of Theorem B.**

1. [1, Definition 11.9]: the chain of cyclotomic subrings R_i = Z[ζ_{d_i}] along the divisors of c, with ζ_i = ζ^{c/d_i}, in place of the subrings of index 2.
2. [1, Lemma 11.10(b), (c)]: R_i is a direct summand of R (Lemma 19(a)); nd(X^{(i)}/Λ) = w ν_{d_i}.
3. [1, Theorem 11.14(a)]: nd(W) ≤ v_J ν_c^{−1/J} ϱ, and the list is returned if v_J ν_c^{−1/J} ϱ < ndmin(Λ).
4. [1, Theorem 11.14(b)]: queries of conductor d_i and rank at most (J − 1) r + 1; the integrality of nR replaces the orthonormal bases in the bound for the bit lengths.
5. [1, Corollary 11.17]: J is the least integer with v_J < γ ν_c^{1/J}, computed with n-th powers.
6. [1, Theorem C(a)]: the same J, with γ0 in place of γ.

### Search problems on module lattices and Module-SIS over Z[ζ_c]

In [7, Theorem 10.2], approximate search SVP on module lattices over Z[x]/(x^n + 1), n a power of two, is reduced classically to Module-SIS over this ring with a prime-power modulus. The theorem below gives the same reduction over Z[ζ_c] for every conductor c and every modulus q ≥ 2, with the same approximation factor and the same lower bound for q, for the norm of the Notation of Theorem 10. Part (c) takes a module lattice in the sense of the Setting, given by the Gram matrix of a Z-basis and the matrix of ζ. No algorithm of [1] is used.

**Notation.** Let c ≥ 3, n = φ(c), R = Z[ζ_c], K = Q(ζ_c), R_q = R/qR, w = w(q) and the norm on R^m as in the Notation before Lemma 12. A *module lattice of conductor c in Q^{nd}* is a lattice L ⊂ Q^{nd} of rank nd together with an orthogonal matrix ζ ∈ Q^{nd×nd} with Φ_c(ζ) = 0 and ζL = L. As Φ_c is irreducible, it is the minimal polynomial of ζ, so Q^{nd} is a vector space of dimension d over K, with ζ_c acting as ζ, and (L, ζ) is a module lattice of conductor c and rank d in the sense of the Setting. For c = 2^a these are the module lattices of [7, Section 10], with the coefficient embedding. For z ∈ R let M(z) be the matrix of z on R^{nd}, and for z ∈ R^m and X ∈ R^{nd} ⊗ R^m let Xz = Σ_i M(z_i)(X e_i) and Σ_z = Σ_i M(z_i) M(z_i)^T. A subspace of R^{nd} is invariant if ζ maps it onto itself.

**Module-SIS.** An instance of MSIS_{d,m,q,β} over R is a family a_1, ..., a_m ∈ R_q^d, and a solution of it is a vector z ∈ R^m \ {0} with Σ_i z_i a_i = 0 and ‖z‖ ≤ β. Random instances are uniform.

**Theorem 21 (approximate search SVP on module lattices of conductor c reduces to Module-SIS over Z[ζ_c]).** There is an absolute constant C with the following property. Let c ≥ 3, n = φ(c), let d, m ≥ 1 and q ≥ 2 be integers, β ≥ 1 with β² an integer, δ ∈ (0, 1] rational, suppose that q ≥ Cβ (nd)^{1/2} log(nd), and let ε = (δ/(ndm))^C.

(a) There is a classical probabilistic algorithm that is given these numbers, a module lattice L ⊂ Q^{nd} of conductor c by a basis and the matrix ζ, and an oracle for MSIS_{d,m,q,β} over R with success probability at least δ, and that finds, in time polynomial in the bit length of the input, m and 1/δ, and with probability at least 1 − 2^{−nd}, linearly independent vectors v_1, ..., v_{nd} ∈ L such that

  L' ⊆ span{v_i : ‖v_i‖ ≤ Cβ (nd)^{1/2} η_ε(L')} for every sublattice L' ≠ {0} of L.

Moreover, these vectors approximate the filtration by minima of L within Cβ (nd log(ndm/δ))^{1/2}.

(b) Let t ≥ τ_c² be rational, for instance t = 3^{ω(c)+1} (Lemma 12), and let β'² be the least integer with β'² ≥ tβ². An oracle that answers MSIS_{d,m,q,β} with the bound β on the Euclidean norm of the coefficient vector in the power basis is an oracle for MSIS_{d,m,q,β'}, so (a) holds for it with β' in place of β, provided q ≥ Cβ' (nd)^{1/2} log(nd).

(c) There is a classical probabilistic algorithm that is given these numbers, a module lattice (Λ, ζ) of conductor c and rank d in the sense of the Setting, by the Gram matrix of a Z-basis and the matrix of ζ in this basis, and an oracle for MSIS_{4d,m,q,β} over R with success probability at least δ, and that finds, in time polynomial in the bit length of the input, m and 1/δ, and with probability at least 1 − 2^{−nd}, linearly independent vectors v_1, ..., v_{nd} ∈ Λ with the two properties of (a), with 4C in place of C.

For c = 2^a the norm of z is the norm of its coefficient vector, and (a) is [7, Theorem 10.2] with any modulus q ≥ 2 in place of a prime power. As in [7, Section 10], an oracle for MSIS_{d,m,q,β} also serves module lattices of rank d' < d over R, with 2C in place of C.

**Lemma 22 (generators modulo q).** Let q ≥ 2, let M be a module lattice of conductor c and rank k', and let g = (g_1, ..., g_{k'}) ∈ M^{k'} be random, with coordinates in a fixed Z-basis of M that are independent and uniform in {0, ..., q − 1}.

(a) M/qM is a free R_q-module of rank k'. The determinant of the nk' × nk' matrix of the coordinates of the vectors ζ^j g_i, 0 ≤ j < n, 1 ≤ i ≤ k', is prime to q with the probability that a uniform matrix in R_q^{k'×k'} is invertible, so with probability at least e^{−4w}/(2 ln^{1/2}(2q)) by Lemma 13(b).

(b) If this determinant is prime to q, then (c_i)_i ↦ Σ_i c_i g_i induces an isomorphism of R-modules from (q^{−1}R/R)^{k'} to q^{−1}M/M.

*Proof.* The localization of R at the integers prime to q is a Dedekind domain with finitely many maximal ideals, hence a principal ideal domain, and M ⊗ Q has dimension k' over K; so M/qM is free of rank k' over R_q, and the images of the g_i in it are independent and uniform. As 1, ζ, ..., ζ^{n−1} is a Z-basis of R, the vectors ζ^j g_i span the image of φ: R^{k'} → M, (c_i) ↦ Σ c_i g_i, and the determinant is prime to q exactly when φ mod q, a map between groups of order q^{nk'}, is onto, that is, when the images of the g_i generate M/qM. In a basis of M/qM over R_q these images form a uniform matrix in R_q^{k'×k'}, and they generate M/qM exactly when this matrix is invertible. For (b), φ mod q is then an isomorphism R_q^{k'} → M/qM, and multiplication by q^{−1} identifies R_q with q^{−1}R/R and M/qM with q^{−1}M/M. ∎

**Lemma 23 (R-linear dilations).** For a ∈ R^{nd} \ {0} let Dil^R_a = Id + H_a with H_a = (1/(c‖a‖²)) Σ_{0 ≤ j < c} (ζ^j a)(ζ^j a)^T. Then Dil^R_a commutes with ζ and ‖y‖ ≤ ‖Dil^R_a y‖ ≤ 2‖y‖ for all y. Every module lattice M ⊂ Q^{nd} of conductor c with span V satisfies det(Dil^R_a M) ≥ (1 + ‖π_V a‖²/‖a‖²) det M. If W is an invariant subspace and |⟨a, w⟩| ≤ θ‖a‖‖w‖ for all w ∈ W, then ‖Dil^R_a w‖² ≤ (1 + 3θ²)‖w‖² for all w ∈ W.

*Proof.* As ζ^c = Id, conjugation by the orthogonal matrix ζ permutes the c terms of H_a, which therefore commutes with ζ. The remainder is the proof of [7, Lemma 10.4], with the average over the c powers of ζ in place of the average over n powers of x: ⟨y, H_a y⟩ = (1/c) Σ_j ⟨ζ^j a, y⟩²/‖a‖² ∈ [0, ‖y‖²], the projection π_V commutes with ζ, so tr(π_V H_a) = (1/c) Σ_j ‖π_V ζ^j a‖²/‖a‖² = ‖π_V a‖²/‖a‖², and ⟨ζ^j a, w⟩ = ⟨a, ζ^{−j} w⟩ with ζ^{−j} w ∈ W. ∎

**Lemma 24 (the action of R).** Let y ∈ R and z ∈ R^m.

(a) M(ȳ) = M(y)^T, and ‖M(y)‖ = max_σ |σ(y)| ≤ n^{1/2} ‖y‖.

(b) Σ_z = M(Σ_i z_i z̄_i) is symmetric and positive semidefinite with ‖Σ_z‖ ≤ n‖z‖², and its trace on the span of a module lattice of conductor c and rank k' contained in L is k' n ‖z‖².

(c) ‖Xz‖ ≤ n^{1/2} ‖z‖ ‖X‖_F for X ∈ R^{nd} ⊗ R^m.

*Proof.* The characteristic polynomial of ζ is Φ_c^d, and ζ is orthogonal, so C^{nd} is the orthogonal sum of the eigenspaces E_g of ζ for the eigenvalues e^{2πig/c}, (g, c) = 1, each of dimension d, and y ∈ R acts on E_g as σ_g(y). Hence M(y) is normal with eigenvalues σ_g(y), its adjoint M(y)^T acts on E_g as the complex conjugate of σ_g(y), which is σ_g(ȳ), and ‖M(y)‖ = max_g |σ_g(y)| ≤ (Σ_g |σ_g(y)|²)^{1/2} = n^{1/2}‖y‖. This gives (a). By (a), Σ_z = M(Σ_i z_i z̄_i) acts on E_g as Σ_i |σ_g(z_i)|² ∈ [0, n‖z‖²]. The span of a module lattice of rank k' is an invariant subspace whose complexification meets every E_g in dimension k', so the trace there is k' Σ_g Σ_i |σ_g(z_i)|² = k' n ‖z‖². Finally ‖Xz‖ ≤ Σ_i ‖M(z_i)‖ ‖X e_i‖ ≤ n^{1/2} Σ_i ‖z_i‖ ‖X e_i‖ ≤ n^{1/2} ‖z‖ ‖X‖_F. ∎

**Lemma 25 (four copies in Q^{4nd}).** Let (Λ, ζ) be a module lattice of conductor c and rank d with a rational Gram matrix G of a Z-basis. A probabilistic algorithm computes, in expected time polynomial in the bit length of G, a matrix S ∈ Q^{4nd×4nd} with S^T S = G ⊗ I_4. For any such S, the lattice S Z^{4nd} with the matrix S(ζ ⊗ I_4)S^{−1} is a module lattice of conductor c in Q^{4nd}, isometric to the orthogonal sum of four copies of (Λ, ζ).

*Proof.* Write G = U^T D U with U upper unitriangular and D diagonal, both rational, by Gram-Schmidt; the entries of D are quotients of leading principal minors of G, so their bit lengths are polynomial. For D_ii = a/b with coprime positive integers a, b, write ab = x_1² + x_2² + x_3² + x_4² by the algorithm of [8], and let g_i = (x_1 + x_2 i + x_3 j + x_4 k)/b, a rational quaternion of reduced norm D_ii. Identify Q^{4nd} with the quaternions H_Q^{nd}, and let S map (h_l)_l to (Σ_l U_il h_l g_i)_i. As Nm(h g) = Nm(h) Nm(g), S^T S = G ⊗ I_4. The matrix ζ ⊗ I_4 preserves the form G ⊗ I_4, so S(ζ ⊗ I_4)S^{−1} is orthogonal and rational, and Φ_c of it is S(Φ_c(ζ) ⊗ I_4)S^{−1} = 0. ∎

The lattice Z[ζ_c] with the norm of the Notation is in general not isometric to a lattice in Q^n with a rational orthogonal ζ: for c = 3 its Gram matrix has determinant 3/4, which is not a square. Lemma 25 avoids this at the price of four copies.

*Proof of Theorem 21.* (a) The proof of [7, Theorem 10.2] applies with ζ in place of x, R in place of O, n in place of N, nd in place of n, and the following changes.

1. ζ is an isometry of every module lattice, so the largest s-smooth sublattice of a module lattice is again one, which is [7, (10.1)].
2. In [7, Algorithm 10.6], the sequence is b_1, ζb_1, ..., ζ^{n−1}b_1, b_2, ..., ζ^{n−1}b_r. As Φ_c is monic with integer coefficients, the span S of these vectors is invariant, and the bound on the Gram-Schmidt norms in the proof of [7, Proposition 10.7] uses only that the ζ^j are isometries.
3. The dilations Dil^O_a are replaced by those of Lemma 23. They are formed from rational vectors and from ζ, with c ≤ 2n² terms, so their bit lengths are polynomial, and [7, Proposition 10.7] holds for module lattices of conductor c.
4. [7, Lemma 10.8] is replaced by Lemma 22. In [7, Algorithm 10.9], g is drawn with coordinates uniform modulo q until the determinant of Lemma 22 is prime to q, at most C·2e^{4w} ln^{1/2}(2q)·(nd + ln(m/δ)) times, and ι is the inverse of the isomorphism of Lemma 22(b). No factorization of q is needed, since the test is gcd(det, q) = 1. As w ≤ ω(c) + 1 ≤ log₂ c + 1 and c ≤ 2n², the number of draws is polynomial in nd, log q and log(m/δ), and no such g is found with probability at most exp(−C(nd + ln(m/δ))) ≤ 0.01, which is what the proof of [7, Proposition 10.10] uses.
5. In the proof of [7, Proposition 10.10], the facts on the action of O are those of Lemma 24: (Boundedness) follows from Lemma 24(b) and (c); in the proof of (Orthogonality), ⟨w, Xz⟩ = ⟨f, X⟩ for the matrix f with columns M(z̄_i)w, by Lemma 24(a), and ‖f‖_F² = ⟨w, Σ_z w⟩ ≤ n‖z‖²; in the proof of (Subspace avoidance), the trace of the matrix for b = 0 is computed with Lemma 24(b), and Lemma 5.6 of [7] holds for X ↦ Xz because some z_i is invertible in the field K.
6. Uniform elements of R_q are drawn by their coordinates in the power basis, and the distribution of the queries is that of [7]: ι is an isomorphism of R-modules, and the d − k' remaining entries of each a_i are uniform.

The approximation factors and the lower bound for q come from the proof of [7, Theorem A(a)] in rank nd and are unchanged. (c) Compute S by Lemma 25, stopping the algorithm of [8] after twice its expected time and repeating it up to 2nd + 1 times for each entry of D, and apply (a) to the module lattice S Z^{4nd} of rank 4d, which has rank 4nd over Z, with ε' = (δ/(4ndm))^{C'} ≥ ε for C ≥ 6C'; then also q ≥ Cβ(nd)^{1/2} log(nd) ≥ C'β(4nd)^{1/2} log(4nd), the lower bound for q of (a) in rank 4d. Let v'_1, ..., v'_{4nd} be the output, pulled back to Λ^4 by S^{−1}, ordered by norm, and let v_1, ..., v_{nd} be the projections to the first copy of Λ that are not in the span of the projections of the preceding v'_i. Projection does not increase norms, and every x in a sublattice L' of the first copy that lies in the span of {v'_i : ‖v'_i‖ ≤ T} lies in the span of their projections, hence in the span of {v_j : ‖v_j‖ ≤ T}. As η_{ε'}(L') ≤ η_ε(L'), (4nd)^{1/2} = 2(nd)^{1/2} and log(4ndm/δ) ≤ 3 log(ndm/δ), both properties of (a) hold for Λ with 4C in place of C. (b) By Lemma 12, ‖z‖ ≤ τ_c ‖coefficients of z‖₂ ≤ β' for every answer of the oracle with coefficient norm at most β. ∎

## Scope

- Theorem 1 covers Theorems A and B of [1], and Theorems 10 and 11 extend Theorems C and D of [1] to the conductors 2^a·m. The uniform matrix of Module-LWE is taken over Z[ζ_c]/(q) itself, and only the computation of canonical filtrations goes through the power-of-two subring.
- Theorem 3 covers Theorems A and B of [1], with the factors of Theorem 3(b), and Theorems 10 and 11 cover Theorems C and D of [1] for these conductors. Part (a) of [1, Theorem B] and the list decoding of Module-LWE hold for every γ > 1 and γ0 > 1 by Theorem 20, with J the least integer with v_J < γ ν_c^{1/J}; for γ ν_c > 2 (γ0 ν_c > 2 for Module-LWE) the list has a single element. The noise of Module-LWE is measured by the coefficients in the power basis, with the factor τ_c/ν_c ≤ √3·2^{ω(c)}; the parameter families of ML-KEM and ML-DSA in [1, Section 12.5] are not restated. Theorems 15 and 18 give the statements of Theorems 3, 10 and 11 for prime conductors p with r = P((p − 1)/2), with the same conditions on ν_p, for γ ν_p > 2 and γ0 ν_p > 2. For prime conductors and 1 < γ ≤ 2/ν_p, Theorem 20 applies with r = p, since the only cyclotomic subring of Z[ζ_p] is Z. The bounds grow with P(c), or with P(p − 1) for prime conductors, and are quasi-polynomial only when this number is at most polylogarithmic; for composite conductors with a large prime factor and for primes p such as 509 and 821, where p − 1 has a large prime factor, they are not quasi-polynomial. Non-cyclotomic rings such as Z[x]/(x^p − x − 1) are not covered.
- Theorem 21 gives [7, Theorem 10.2] for every conductor c ≥ 3 and every modulus q ≥ 2, with the factor and the lower bound for q of [7] for the norm of the Notation, and with the bound β' of Theorem 21(b), β'² the least integer with β'² ≥ tβ² for a rational t ≥ τ_c², in place of β for the coefficient norm. In (a) and (b) the module lattice is given in Q^{nd}, with ζ acting by a rational orthogonal matrix; in (c) it is given by its Gram matrix, and the oracle is for Module-SIS of rank 4d.
- The results are asymptotic statements about families of rings and ranks: the bounds are quasi-polynomial in n exactly when k + r ≤ log^{O(1)} n (for Theorem 1, when k·φ(m) ≤ log^{O(1)} n), with constants that are not made explicit. Like the algorithms of [1], they make no practical claim for any fixed ring or parameter set; for instance Z[x]/(Φ_701) is one member of the family of primes p with P((p − 1)/2) ≤ log^{O(1)} p, and Proposition 2 shows the scale of the work at fixed parameters. To our knowledge it is not known whether infinitely many primes p have P((p − 1)/2) ≤ log^{O(1)} p, whereas the composite conductors of Theorem 3 contain infinite families such as the powers of 3; Theorem 15 bounds the number of steps for every prime p in terms of r.
- The approximation factors are stated for the Euclidean norm of [1, Definition 9.3], that is, the canonical norm divided by √n.

## Checks

- [sim/restriction_check.py](sim/restriction_check.py): for c = 12, 20, 24, 36, 40, 48, 60, 72, 96 and 120 it checks with exact integer matrices that (ζ^m)^{n'} = −1 on Z[ζ_c], numerically that ζ^m preserves the canonical inner product, and the rank count n = n'φ(m) (asserts).
- [sim/paper_bounds.py](sim/paper_bounds.py) computes the table of Proposition 2 and asserts the value 2^10400 for ML-KEM-512 given in [1].
- [sim/conductors_check.py](sim/conductors_check.py): for E = Q(ζ_c)^+, c = 7, 9, 11 and 27, it checks that c times the trace-dual basis lies in O_E, the values of c_E, Lemma 8 on random cosets, Lemma 4(a) for O_E² with the metrics g_{ρ,t} of [1, Definition 17.7], Lemma 4(c) and Lemma 5 on candidate sublattices, Lemma 6(a) for the destabilizing line, and Lemma 7 for F' = Q and for the step Q(ζ_27)^+ over Q(ζ_9)^+ (asserts). The sublattices tested are spans of short vectors, not all sublattices.
- [sim/lwe_constants.py](sim/lwe_constants.py): the bounds of Lemma 12 for 24 conductors up to 231, and the factor of ν_c^{−2} for all primes below 10⁵; Lemma 13(a) and (b) by exact products over the primes above q, for 10 conductors and 20 moduli q each, with d = 1, 2, 4; Lemma 13(c) and (d) by factoring Φ_c modulo 8 primes for 7 conductors, over all divisors of Φ_c; and the Gram determinant in the proof of Theorem 11(c) for 5 conductors (asserts).
- [sim/embedding_constant.py](sim/embedding_constant.py): for c = 3, the normalized determinant w ν_c of the quotient of the embedding lattice, and a lattice Λ, target and radius ϱ with 2ϱ < ndmin(Λ) for which the decoder returns a sublattice D with nd(D) ≤ 2ϱ/ν_c, so that the condition 2ϱ < ν_c ndmin(Λ) of Theorem 3(b) is needed (asserts).
- [sim/modulus_instances.py](sim/modulus_instances.py): primes q that satisfy both conditions of Theorem 10(d) for d = m = 2 and σ = B = 1, with q ≤ 2^n and a failure bound below 1, for c = 3^9, 3^12, 9·2^12 and 15·2^12; the ratio τ_c/ν_c is the same along each family (asserts).
- [sim/prime_tower_check.py](sim/prime_tower_check.py): for p = 31, 61 and 101 and every subfield of Q(ζ_p)^+, it checks the trace form pI − fJ of the periods, their discriminant p^{N_F−1}, the dual basis (η_i − f)/p, integral structure constants, |η_i| ≤ f, the values of c_F and the ratio bound of Lemma 16(d), and that (p, η_0 − f) has index p. It checks Lemma 17 on the steps of degree 2, 3 and 5 of chains in fields of degree at most 30, with forms T' that mix the places above v', the bounds of Lemma 4(c) and (d) for rank one and F' = Q on LLL prefixes of Res L and of its dual (degree at most 30), Lemma 8 for degree at most 5, the chain and ratio bounds for p = 701, and the constants of Theorem 18 for p = 31, 61, 101 and 701 (asserts).
- [sim/listdec_constants.py](sim/listdec_constants.py): ν_d ≥ ν_c for all divisors d of c ≤ 400, the normalized determinant ν_d of Z[ζ_d] in the norm of Z[ζ_c] for 8 conductors, the degrees of the chain for all c ≤ 400, the exact computation of J with rational n-th powers against floating point and the bound on J for 7 conductors and 5 values of γ, and c_F > 1 for the real subfields of degree greater than one of Q(ζ_p), p = 31, 61, 101 and 701 (asserts).
- [sim/msis_constants.py](sim/msis_constants.py): Lemma 22 by sampling, for the module I ⊕ R with a prime ideal I of degree one, c = 12 and 23 and q = 6, 10 and 12, against the exact product over the primes above q and the bound of Lemma 13(b); Lemma 23 for c = 9, 12, 15, 21 and 35 in the real canonical embedding, and that the average over only n powers of ζ does not commute with ζ for odd c; Lemma 24 and ‖z‖ ≤ τ_c ‖coefficients of z‖₂ for these conductors; Lemma 25 for R^4, c = 3, 5, 9, 12 and 15, with exact rational matrices: S^T S = G ⊗ I_4, and S(ζ ⊗ I_4)S^{−1} is orthogonal and annihilated by Φ_c (asserts).

**Not formalized:** Lemma 1, Theorem 1, Proposition 2, Theorem 3, Lemmas 4 to 9, Theorems 10 and 11, Lemmas 12 to 14, Theorem 15, Lemmas 16 and 17, Theorem 18, Lemma 19 Theorem 20, Theorem 21 and Lemmas 22 to 25 are Claims. Theorems 1, 3, 10, 11, 15, 18 and 20 inherit all hypotheses and bounds of [1, Theorems A to D], and Theorem 21 all hypotheses and bounds of [7, Theorem 10.2].

## References

1. Anthropic. Galactic quasi-polynomial quantum algorithms for integral and module lattices. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (commit 487d559, papers/01).
2. M. Boucher, P.-A. Fouque, Y. Shen. Cyclotomic cosets: hidden subgroup and quantum sieving algorithm for prime-power moduli. arXiv:2609.34996 (2026).
3. U. V. Linnik. On the least prime in an arithmetic progression. I. The basic theorem. Mat. Sbornik 15 (1944).
4. T. Xylouris. On the least prime in an arithmetic progression and estimates for the zeros of Dirichlet L-functions. arXiv:0906.2749.
5. L. C. Washington. Introduction to Cyclotomic Fields. Second edition, Springer, 1997.
6. J.-F. Biasse, C. Fieker. A polynomial time algorithm for computing the HNF of a module over the integers of a number field. 2012.
7. Anthropic. Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP. November 2026. https://github.com/anthropics/formal-math/tree/main/lattices (papers/02).
8. P. Pollack, E. Treviño. Finding the four squares in Lagrange's theorem. Integers 18A (2018).

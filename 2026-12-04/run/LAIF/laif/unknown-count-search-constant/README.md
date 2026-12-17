# Zero-error search with an unknown number of marked items

2 Dec 2026

A zero-error search algorithm must halt with probability 1 and output a marked item with certainty. When the number k of marked items among N is known, the optimal expected number of queries is (π/8 + 1/4)·√(N/k)·(1 + o(1)), so the constant is 0.6427 ([zero-error-search-constant](../zero-error-search-constant)). Search with an unknown number of marked items in O(√(N/k)) expected queries goes back to [2]. The optimal leading constant for unknown k is open, and [1, Sec. 1.4] asks whether its adaptive schedule is optimal among all schedules. To our knowledge, this folder gives the first lower bounds that use the fact that k is unknown. Already for k ∈ {1, 4}, every zero-error algorithm pays at least 9% more than the known-count optimum at fixed N, and at least 7.6% more for every N ≥ 1024. For k ∈ {1, 4, 16, 64} it pays at least 24% more. The fixed-N bounds come from exact certificates, and the bound for every N ≥ 1024 from a potential in rescaled time, checked by interval arithmetic.

## Setting

There are N items and an unknown set x of marked items with |x| ∈ S, for a fixed finite set S of possible counts. The phase oracle maps |i⟩ to (−1)^{[i ∈ x]}|i⟩; a controlled version, with a value of the query register on which it acts trivially, is also allowed, which only strengthens the lower bounds. Between queries the algorithm may apply any unitary that does not depend on x, measure, and branch on the outcomes. It must halt with probability 1 and output an element of x with certainty. Its cost is

  C = max over k ∈ S of E_k[queries]·√(k/N),

where E_k is the expected number of queries on the worst input with k marked items. A random relabelling of the items, at no query cost, makes the worst case over the positions equal to the average, so the bounds below hold for both. For S = {k} the optimum tends to π/8 + 1/4 = (1/2 + 1/π)·(π/4) ≈ 0.6427.

In [1] the setting is amplitude amplification: the cost is the number of calls to the state preparation A and its inverse, two per Grover iteration, and the measurement of the flag qubit is free. There, constants are given in Grover iterations per 1/√p. In the oracle model here, one Grover iteration is one query, and a measurement of whether the current item is marked uses the oracle. The upper bound of [1] for unknown p is therefore not directly a bound in the oracle model.

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Zero-error search, k ∈ {1, 4} unknown: min over algorithms of max_k E_k √(k/N), at N = 4096 | at least 0.6427 − o(1), the known-count optimum ([zero-error-search-constant](../zero-error-search-constant)) | **at least 0.701678** (exact certificate, Theorem 1) |
| The same for k ∈ {1, 4, 16, 64}, at N = 4096 | at least 0.6427 − o(1) | **at least 0.802261** (Theorem 1) |
| k ∈ {1, 4}, every N ≥ 1024 | at least 0.6427 − o(1) | **at least 0.691832** (Theorem 2) |
| Completely unknown p, amplitude amplification model (Grover iterations per 1/√p) | at most 1.01 for the schedules of [1, Theorem 5.11] | different cost model, see Setting |
| k ∈ {1, 4}, optimum of the reduced program, numerical, N = 64 to 4096 | | 0.7280, 0.7078, 0.7035, 0.7020, levelling off near 0.700 |

**Theorem 1.** For each row of the table, every zero-error search algorithm in the setting above, with any number of queries, satisfies max over k ∈ S of E_k[queries]·√(k/N) ≥ the bound in the row.

| N | S | Lower bound | Ratio to π/8 + 1/4 | Known count, largest optimum over k ∈ S at this N (numerical) |
|---|---|---|---|---|
| 64 | {1, 4} | 0.727899 | 1.1326 | 0.6359 |
| 256 | {1, 4} | 0.707806 | 1.1013 | 0.6411 |
| 1024 | {1, 4} | 0.703432 | 1.0945 | 0.6423 |
| 4096 | {1, 4} | 0.701678 | 1.0918 | 0.6426 |
| 1024 | {1, 2} | 0.665735 | 1.0358 | 0.6423 |
| 1024 | {1, 9} | 0.730451 | 1.1365 | 0.6423 |
| 1024 | {1, 16} | 0.735132 | 1.1438 | 0.6423 |
| 4096 | {1, 16} | 0.732091 | 1.1391 | 0.6426 |
| 1024 | {1, 4, 16} | 0.758015 | 1.1794 | 0.6423 |
| 4096 | {1, 4, 16} | 0.743316 | 1.1566 | 0.6426 |
| 4096 | {1, 4, 16, 64} | 0.802261 | 1.2483 | 0.6426 |

Lower bounds are rounded down. The last column is the optimum of the same program with a single count k, over algorithms with at most T queries, maximized over k ∈ S. It lies below 0.6427 in every row, so at each listed N an unknown count in S costs strictly more than every known count in S.

## Proof

**The program.** Index the rounds by oracle calls, and keep every measurement outcome except halting coherent. Before call t the state on input x is Σ_i |i⟩|φ_{i,x}⟩ + |⊥⟩|φ_{⊥,x}⟩, with i the queried item and ⊥ the trivial query. Let C_t, Γ_t^(i) and G_t be the Gram matrices of the whole state, of the part with query value i, and of the part with ⊥, indexed by the inputs. Then C_t = Σ_i Γ_t^(i) + G_t, and after the call C′_t = Σ_i Z_i Γ_t^(i) Z_i + G_t, with Z_i the diagonal matrix of signs (−1)^{[i ∈ x]}. Halting with output z is an outcome of an x-independent isometry, so C′_t = C_{t+1} + Σ_z H_t^z with positive semidefinite H_t^z, and zero error forces H_t^z(x, y) = 0 unless z ∈ x and z ∈ y. All states agree at the start, so C_0 is the all-ones matrix, and E_x[queries] = Σ_t C_t(x, x).

**Symmetry.** After a random relabelling, C_t and G_t are invariant under all permutations of the items, and Γ^(i), H^z are images of Γ^(0), H^(0) under a permutation that maps 0 to i, with Γ^(0), H^(0) invariant under the permutations that fix item 0. Write input x as the basis state |x⟩ of N qubits, so |x| is the number of ones. By Schur-Weyl duality, (C²)^{⊗N} is the sum over l of S^{(N−l,l)} ⊗ V_{N/2−l}, with V_j the spin-j representation, and |x| = a corresponds to the weight m_a = N/2 − a. A permutation-invariant matrix on the inputs with |x| ∈ S is therefore the sum over l of I ⊗ C_l, where C_l is indexed by the counts a ∈ S with l ≤ min(a, N − a). Each block has at most |S| rows, for every N. Splitting off qubit 0 in the same way, Γ^(0) is a sum of blocks Γ_{l′} on C² ⊗ V_{(N−1)/2−l′}, indexed by labels (b, a), where b is the bit of item 0 and a ∈ S. In coordinates scaled so that the diagonal of C is Σ_l C̃_l(a, a) and Γ̂_{l′}(u, u), summed over l′, is the probability mass on the queries with label u, the program reads

  C̃_l(a, a′) = Σ_{l′ ∈ {l, l−1}} Σ_{b, b′} c_{l,l′}(a, b) c_{l,l′}(a′, b′) Γ̂_{l′}((b, a), (b′, a′)) + G̃_l(a, a′),

and the same with the extra sign (−1)^{b+b′} after the call. The halting part is the same formula with b = b′ = 1. The coefficients are Clebsch-Gordan coefficients of spin 1/2 ⊗ spin j′:

  l′ = l: c(a, 0) = √((N − l − a)/(N − 2l)), c(a, 1) = √((a − l)/(N − 2l)),
  l′ = l − 1: c(a, 0) = −√((a − l + 1)/(N − 2l + 2)), c(a, 1) = √((N − l + 1 − a)/(N − 2l + 2)).

They come from averaging over all permutations, which takes the partial trace over S^{(N−l,l)} of Γ^(0) restricted to the irreducible type l, and from S^{(N−l,l)} = S^{(N−1−l,l)} ⊕ S^{(N−l,l−1)} under the permutations that fix item 0.

**Certificates.** Fix weights λ_k ≥ 0 with Σ λ_k = 1 and stop the program after T calls, leaving C_T free, which only drops cost. Rational matrices Y_t, Ỹ_t per block, with Y_T = 0 and D_l = diag(λ_a w_a), w_a a rational lower bound of √(a/N), are a certificate if

  D − Y_t + Ỹ_{t+1} ⪰ 0, Y_{t+1} − Ỹ_{t+1} ⪰ 0, A*(D − Y_t) + A_Z*(Ỹ_{t+1}) ⪰ 0, −A_H*(Ỹ_{t+1}) ⪰ 0,

where A, A_Z and A_H are the maps above (before the call, after the call, halting) and * denotes the adjoint. Then every feasible step satisfies ⟨D, C̃_t⟩ + ⟨Y_{t+1}, C̃_{t+1}⟩ ≥ ⟨Y_t, C̃_t⟩, since the difference is a sum of pairings of positive semidefinite matrices. Summing over t gives max_k w_k E_k ≥ Σ_k λ_k w_k E_k ≥ ⟨Y_0, C̃_0⟩, the sum of the entries of the l = 0 block of Y_0. The conditions without square roots are checked by an exact LDL factorization in rational arithmetic. Those with Clebsch-Gordan coefficients are checked by 60-digit interval arithmetic with exact rational endpoints, followed by an exact LDL factorization of the midpoint matrix minus n times the largest radius. ∎

The reduced maps agree with the unreduced matrices for N = 6, 7, 8, and for a single count the program reproduces the optima of [zero-error-search-constant](../zero-error-search-constant). At N = 6 and S = {1, 2}, the unreduced program over all 21 inputs, with the worst case over inputs and no symmetry assumed, stopped after 4 calls, has optimum 0.9618. The certificate from the reduced program gives 0.961773.

## Every N ≥ 1024

**Theorem 2.** For S = {1, 4} and every N ≥ 1024, every zero-error search algorithm in the setting above satisfies max over k ∈ {1, 4} of E_k[queries]·√(k/N) ≥ 0.691832, a ratio of 1.0764 to π/8 + 1/4.

**Proof.** The certificates of Theorem 1 are replaced by one potential in rescaled time.

*A potential in rescaled time.* Let s = 1/√N and τ = t·s, and take Ỹ_t = Y_t = F(t·s) for all t ≥ 0. Here F(τ) has a 2 × 2 block for l = 0 and for l = 1 (counts 1 and 4) and a 1 × 1 block for l = 2, 3, 4 (count 4). Each of its nine entries has the form

  x_0 + Σ_{a ∈ {0.1, 1}} Σ_{k=1}^{6} x_{a,k} T_k(2ρ_a − 1), ρ_a = a/(τ + a),

with T_k the Chebyshev polynomials, so F is smooth and bounded on [0, ∞], including τ = ∞. For S = {1, 4} the weights √(k/N) are exactly s and 2s, so D = s·D̂ with D̂ = diag(λ, 2(1 − λ)) on the blocks l = 0, 1 and 2(1 − λ) on l = 2, 3, 4. The condition Y_{t+1} − Ỹ_{t+1} ⪰ 0 holds with equality. Dividing the other three by s > 0, with the divided difference dF(τ) = (F(τ + s) − F(τ))/s, they read

  D̂ + dF(τ) ⪰ 0,
  Σ_{l ∈ {l′, l′+1}} c_{l,l′}(a, b) c_{l,l′}(a′, b′) [(D̂ + dF(τ))_l(a, a′) − (2/s)·[b ≠ b′]·F_l(τ + s)(a, a′)] ⪰ 0 for each l′,
  −Σ_{l ∈ {l′, l′+1}} c_{l,l′}(a, b) c_{l,l′}(a′, b′) F_l(τ + s)(a, a′) ⪰ 0 on the labels with b = b′ = 1.

Each Clebsch-Gordan coefficient has the form ±s^e·√((n_0 + n_1 s²)/(d_0 + d_1 s²)) with integers n_i, d_i and e ∈ {0, 1}; for instance √((a − l)/(N − 2l)) = s·√(a − l)/√(1 − 2l s²). When b ≠ b′, exactly one of the two coefficients carries the factor s, so (2/s)·c·c has no pole. The divided difference has the closed form (T_k(u′) − T_k(u))/(u′ − u) · (−2ρ_a ρ′_a/a), with u = 2ρ_a(τ) − 1, u′ = 2ρ_a(τ + s) − 1 and ρ′_a = ρ_a(τ + s). So all condition matrices are continuous functions of (τ, s) on [0, ∞] × [0, 1/32]. For N ≥ 1024 the labels and formulas are those of every N ≥ 9, and at τ = t·s the matrices are the conditions of Theorem 1 divided by s.

*Infinite horizon.* With Y_T = F(T·s) in place of 0, summing the step inequality over t < T gives Σ_{t<T} ⟨D, C̃_t⟩ ≥ ⟨Y_0, C̃_0⟩ − ⟨F(T·s), C̃_T⟩. The blocks of C̃_T are positive semidefinite, and their traces add up to the sum over a ∈ S of the probability that the algorithm has not halted before call T on an input with a marked items. If some E_a is infinite there is nothing to prove. Otherwise these probabilities tend to 0, and since F is bounded the last term tends to 0 as T → ∞. Hence

  max_k √(k/N)·E_k ≥ λ s E_1 + (1 − λ)·2s E_4 ≥ ⟨F(0), C̃_0⟩ = F_0(0)_{11} + 2F_0(0)_{14} + F_0(0)_{44}.

At τ = 0, ρ_a = 1 and T_k(1) = 1, so the right side is the sum of the coefficients of the three l = 0 entries. The coefficients are multiples of 2⁻³⁰ and λ = 83655/131072, so the bound is the exact dyadic rational 371424971/536870912 = 0.6918329....

*Interval check.* Every condition matrix is shown to be positive definite on τ ∈ [0, 10⁷], s ∈ [0, 1/32] by a subdivision into boxes. On a box with centre c, M(c + Δ) = M(c) + J(c)Δ + R, with J the gradient at c and R the second-order remainder. R is enclosed by interval bounds on all second derivatives over the box, from forward-mode differentiation in interval arithmetic. The affine part takes its values in the convex hull of its values at the four corners, and the positive definite matrices form a convex cone. It therefore suffices that each of the four corner matrices, plus the enclosure of R, is positive definite. This is checked by an interval Cholesky factorization: positive pivots certify every symmetric matrix in the interval matrix. Boxes that fail are bisected along the longer side. For τ ∈ [10⁷, ∞], a single interval in τ suffices (ρ_a ≤ 10⁻⁷), with [0, 1/32] split into 16 parts. All arithmetic is IEEE 754 double precision, where +, −, ×, ÷ and √ are correctly rounded, and every result is widened outward by one unit in the last place. No other library functions are used. The check covers 1,533,962 boxes and 16 tail boxes. ∎

Taken as standard: correct rounding of the IEEE 754 operations, together with outward rounding by one unit in the last place, and the interval Cholesky criterion for positive definiteness. As a consistency check with independent code, inserting Y_t = F(t·s) into the conditions of Theorem 1, built from the reduced maps at fixed N, gives smallest eigenvalues (divided by s) of about 9·10⁻⁵ at N = 1024 and 4096 and 7.9·10⁻⁵ at N = 65536, over t < 60√N. The bound 0.691832 lies below the fixed-N bounds 0.703432 (N = 1024) and 0.701678 (N = 4096) of Theorem 1. The fit that produced F bounds its entries by 20 in absolute value on a grid in τ. Potentials of this form with larger entries reach slightly higher values numerically (about 0.6935 with entries up to 50), and the values of the program suggest a limit near 0.700.

## Numerical observations

- For S = {1, 4} the optimum of the program is 0.7280, 0.7078, 0.7035 and 0.7020 at N = 64, 256, 1024 and 4096. The differences shrink by a factor of about 3 per step, which points to a limit near 0.700, a ratio of about 1.089 to the known-count constant.
- The cost grows with the width of S: at N = 1024 the bound is 3.6% above the known-count constant for {1, 2}, 9.5% for {1, 4}, 14% for {1, 9} and {1, 16}, and 18% for {1, 4, 16}; at N = 4096 it is 25% for {1, 4, 16, 64}. Adding the middle count, S = {1, 2, 4}, gives the same value as {1, 4} up to solver accuracy (0.7037 against 0.7035 at N = 1024).
- The optimal weights λ move towards the smaller count as N grows: λ = (0.50, 0.50) at N = 64 and λ = (9/14, 5/14) at N = 4096 for S = {1, 4}.

## Scope

- Theorem 1 holds at the listed values of N and S. Theorem 2 holds for S = {1, 4} and every N ≥ 1024, so the constant for S = {1, 4} is at least 0.691832 also in the limit N → ∞. For N < 1024, S = {1, 4} is covered only at N = 64 and 256, by Theorem 1. Other sets S are covered only at the listed N, and sets S of unbounded width are not covered; the numerical values above suggest how the constant behaves there.
- The program and its derivation (normal form, symmetrization, Schur-Weyl blocks, Clebsch-Gordan maps) are proved on paper. Only the direction "every algorithm gives a feasible point" is used for the bounds.
- The bounds are computer-assisted. Theorem 1 uses rational certificates checked in exact arithmetic, with 60-digit outward-rounded interval arithmetic for the square roots of the Clebsch-Gordan coefficients. Theorem 2 uses outward-rounded double-precision interval arithmetic over boxes in (τ, s); the rescaling, the continuity of the conditions and the infinite-horizon limit are proved on paper. No Lean formalization.
- The known-count column and the numerical observations come from a semidefinite program in double precision, with values accurate to about 10⁻³ for the runs that the solver reports as optimal. The comparison with a known count also uses the converse direction: every feasible point of the single-count program is realized by an algorithm, since Gram matrices of states with the halting and zero-error conditions determine the states up to an x-independent isometry ([zero-error-search-constant](../zero-error-search-constant)). The gap between the certified bounds and that column is at least 0.059, far above the solver accuracy.

## Files

- `sim/multiw.py`: the reduced program. `multiw.py N T k1 k2 ... [--free]` prints the numerical optimum; `multiw.py selftest` compares the reduced maps with dense permutation-averaged matrices for N = 6, 7, 8.
- `sim/cert63.py`: the certificates. `cert63.py N T k1 k2 ... [--eps 1e-6]` builds a certificate from the numerical dual, rounds it to rationals, checks it and writes `cert_N<N>_S<k1-k2-...>.json`; the table uses T = 28, 40, 120, 160 for N = 64, 256, 1024, 4096 (T = 200 for S = {1, 4, 16, 64}). `cert63.py verify <file.json>` checks a stored certificate again, and `cert63.py verify <file.json> 1e-5` adds 10⁻⁵ to Y_0 and must fail. To check every certificate: `for f in sim/cert_N*.json; do python sim/cert63.py verify $f; done`.
- `sim/cert_N*_S*.json`: the eleven certificates of Theorem 1 (λ, Y_t and Ỹ_t as exact fractions, and the bound).
- `sim/densecheck.py N T k1 k2 ...`: the unreduced program over all inputs at small N, compared with the reduced program and with the certificate (`densecheck.py 6 4 1 2`, about 30 minutes).
- `sim/run2.py N T free tol k1 k2 ...`: one timed numerical solve of the reduced program (the numerical observations).
- `sim/unif63.py`: the rescaled conditions of Theorem 2 and the fit of F. `unif63.py selftest` compares the Clebsch-Gordan factors with those of `multiw.py` at N = 64 and 1024, and the rescaled condition matrices, multiplied by s, with the finite maps at N = 400 for random F. `unif63.py fititer <cert.json>` fits F on a grid in (τ, s) with cutting planes and writes a certificate rounded to dyadic coefficients.
- `sim/unifv63.py`: the interval check of Theorem 2. `unifv63.py ucert_S1-4_Nge1024.json 0.03125 6000000` recomputes the bound exactly, checks every condition on τ ∈ [0, ∞], s ∈ [0, 1/32] and prints PASS (1,533,962 boxes and 16 tail boxes, about 12 minutes on one core, under 200 MB). `unifv63.py ucert_S1-4_Nge1024.json 0.03125 6000000 --tamper 0.01` raises the bound by 0.01 and must fail; it stops after about 2 minutes at a box near τ = 3.4·10⁻⁵, s = 0 that cannot be certified.
- `sim/iv63.py`: outward-rounded interval arithmetic and second-order forward differentiation in (τ, s); `iv63.py` runs its self-tests.
- `sim/ucert_S1-4_Nge1024.json`: the certificate of Theorem 2 (λ, the 9 × 13 coefficients of F, the scales a and the exact bound).

Requirements: Python 3 with numpy, cvxpy (Clarabel and SCS) and mpmath.

## References

1. W. Fang, C. Heunen, Weakly measured loops for quantum amplitude amplification: oracle savings and adaptive search with unknown target probability, arXiv:2609.39621 (2026).
2. M. Boyer, G. Brassard, P. Høyer, A. Tapp, Tight bounds on quantum searching, Fortschritte der Physik 46, 493 (1998), arXiv:quant-ph/9605034.

## Use of AI

The programs, the certificates, the proofs and this text were developed with Claude Opus 5.5.

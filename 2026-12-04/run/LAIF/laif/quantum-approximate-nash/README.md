# Quantum payoff-query complexity of approximate Nash equilibria

Written 1 Dec 2026.

A bimatrix game (R, C) has k pure strategies per player and payoffs in [0, 1]. A payoff query (i, j) returns the pair (R_ij, C_ij). A profile (x, y) of mixed strategies is an ε-Nash equilibrium (ε-NE) if neither player gains more than ε by deviating, and an ε-well-supported Nash equilibrium (ε-WSNE) if every pure strategy in the support of x or y is an ε-best response. Classically, every deterministic algorithm for an ε-NE with ε < 1/2 needs Ω(k²) queries, even in zero-one constant-sum games [1]. A (1/2)-NE takes 2k − 1 queries (the algorithm of Theorem 1 below, run classically) and a (1 − 1/k)-NE takes none [2]. Randomized algorithms find a ((3 − √5)/2 + ε)-NE and a (2/3 + ε)-WSNE with O(k log k/ε²) and O(k log k/ε⁴) queries [1], building on [7] and [15], and a (0.6528 + ε)-WSNE with O(k log k/ε²) queries [3]. A randomized algorithm for a 1/(6k)-NE needs Ω(k²) queries [1], and the communication lower bound of [6] gives k^{2−o(1)} randomized queries for some constant ε. Quantum algorithms are known for zero-sum games [4, 5], with the lower bound Ω(√k) for constant ε [12], and for correlated equilibria of general-sum games [13]. To our knowledge, no quantum bounds for Nash equilibria of general bimatrix games have been stated.

**Model.** The oracle maps |i, j⟩|z⟩ to |i, j⟩|z ⊕ (R_ij, C_ij)⟩, with payoffs given to b bits. An algorithm must output a classical description of (x, y) that is an ε-NE (or ε-WSNE) with probability at least 2/3. The bounds count queries only. Õ hides factors polylogarithmic in k and 1/δ.

## Results

| Target | Previous best bound (classical randomized) | Quantum bound |
|---|---|---|
| ε-NE, 1/2 ≤ ε ≤ 1 − c/√k | Θ(k) [2] and Theorem 5 | Θ(√k) (Theorems 1 and 5) |
| ((3 − √5)/2 + δ)-NE | O(k log k/δ²) [1] | Õ(√k δ^{−2.5} + δ^{−3}) (Theorem 2) |
| (2/3 + δ)-WSNE | O(k log k/δ⁴) [1] | Õ(√k δ^{−2.5} + δ^{−3}) (Theorem 3) |
| (0.6528 + δ)-WSNE | O(k log k/δ²) [3] | Õ(√k δ^{−2.5} + δ^{−3}) (Theorem 4) |
| Lower bound, every constant ε < 1 | Ω(k) (Theorem 5) | Ω(√k) (Theorem 5) |
| Lower bound, ε < 1/(4k) | Ω(k²) for ε ≤ 1/(6k) [1] | Ω(k) (Theorem 6) |

At each constant threshold where a classical algorithm with O(k log k) queries is known, the quantum query complexity is Θ̃(√k) for fixed δ, and Theorem 5 shows that √k cannot be improved.

### Tools

- **Zero-sum games.** For a k × k zero-sum game with entries in [−1, 1], an η-NE with a classical description costs Q_ZS(η) = Õ(√k η^{−2.5} + η^{−3}) queries [4] (Õ(√k η^{−3}) by [5]). An entry of R, C or R − C costs one payoff query.
- **Lemma 1 (sparse strategies).** Let (x, y) be an η-NE of the zero-sum game M with entries in [−1, 1]. Draw m = ⌈2 ln(8k/p)/η²⌉ pure strategies from x and from y, and let x_s, y_s be the empirical distributions [14]. With probability 1 − p, (x_s, y_s) is a 4η-NE with supports of size O(log(k/p)/η²).
  *Proof.* By Hoeffding's inequality and a union bound, |(M y_s)_i − (M y)_i| ≤ η and |(x_s M)_j − (x M)_j| ≤ η for all i, j. Hence max_i (M y_s)_i ≤ xMy + 2η and min_j (x_s M)_j ≥ xMy − 2η, and x_s M y_s lies between the two. ∎
  The sampling needs no queries. Afterwards (Ry)_i is computable exactly with s = O(log k/η²) queries.
- **Maximum and search.** The exact maximum of k values, each computable with c queries, costs O(c√k log(1/p)) queries [9]. A search with at least one solution costs O(c√k log(1/p)) [10].
- **Expected payoffs.** xRy is estimated within η with O(log(1/p)/η²) queries, by sampling i from x and j from y.
- **Lemma 2 (pruning).** Let (x, y) be an ε'-NE of the zero-sum game (R, −R) with |supp x| = s, let M = max_i (Ry)_i, and let e_i be estimates of (Ry)_i within 1/8 for i ∈ supp x. Remove from x the rows with e_i < M − 1/2 and renormalize to x'. Then every row of supp x' has (Ry)_i ≥ M − 5/8, the removed mass μ is at most 8ε'/3, and |(x'C)_j − (xC)_j| ≤ μ/(1 − μ) for every j. The cost is O(s√k log k) queries for M and O(s log(s/p)) for the estimates.
  *Proof.* A kept row has (Ry)_i ≥ e_i − 1/8 ≥ M − 5/8. A removed row has M − (Ry)_i > 3/8. All regrets M − (Ry)_i are non-negative and their x-average is at most ε', so 3μ/8 ≤ ε'. Finally x'C − xC = (μ xC − x_B C)/(1 − μ), where x_B is the removed part, and both terms lie in [0, μ]. ∎

### Theorem 1

A 1/2-NE can be found with O(√k) quantum queries.

*Proof.* Fix row 1. Find j = argmax_j C_1j and then i' = argmax_i R_ij by quantum maximum finding. Output x = (e_1 + e_i')/2 and y = e_j. The row player gains at most (R_i'j − R_1j)/2 ≤ 1/2 by deviating. The column player gains at most (C_1j' − C_1j)/2 + (C_i'j' − C_i'j)/2 ≤ 0 + 1/2 for any column j'. ∎

### Theorem 2

For every δ > 0, a ((3 − √5)/2 + δ)-NE can be found with Õ(√k δ^{−2.5} + δ^{−3}) quantum queries.

*Algorithm.* Let α = (3 − √5)/2 and η = ε' = δ/4.
1. Compute an ε'-NE (x, y) of the zero-sum game R − C and make it sparse (Lemma 1).
2. Find a row b with (Ry)_b ≥ max_i (Ry)_i − η and an estimate ĝ_R of (Ry)_b − xRy within η. Do the same for the column player. Without loss of generality ĝ_R ≥ ĝ_C.
3. If ĝ_R ≤ α, output (x, y).
4. Otherwise let g = min(ĝ_R, 1), Δ = (1 − g)/(2 − g), let d = argmax_j C_bj, and output (e_b, (1 − Δ)y + Δe_d).

*Proof.* If ĝ_R ≤ α, the row player gains at most (Ry)_b + η − xRy ≤ ĝ_R + 2η ≤ α + 2η, and the column player likewise, since ĝ_C ≤ ĝ_R. Otherwise, against (1 − Δ)y + Δe_d the row player gains at most (1 − Δ)η + Δ ≤ Δ + η by deviating from b. Since (x, y) is an ε'-NE of R − C, (R − C)_b y ≤ x(R − C)y + ε', so C_b y ≥ (R_b y − xRy) + xCy − ε' ≥ g − η − ε'. The column player gains (1 − Δ)(C_bd − C_b y) ≤ (1 − Δ)(1 − g) + η + ε' = (1 − g)/(2 − g) + η + ε'. As (1 − g)/(2 − g) decreases in g and g > α, the profile is a (max(α, (1 − α)/(2 − α)) + 2η + ε')-NE, and both terms of the maximum equal α [7]. The cost is Q_ZS(δ/16) for step 1, Õ(√k δ^{−2}) for the maxima and Õ(δ^{−2}) for the estimates. ∎

### Theorem 3

For every δ > 0, a (2/3 + δ)-WSNE can be found with Õ(√k δ^{−2.5} + δ^{−3}) quantum queries.

*Algorithm* (the base algorithm of [3], with approximate solutions). Let η = δ/4. Compute an η-NE (x*, y*) of the zero-sum game (R, −R) and an η-NE (x̂, ŷ) of (−C, C), both sparse. Let v_r and v_c be estimates of x*Ry* and x̂Cŷ within η. Without loss of generality v_c ≤ v_r.
1. If v_r ≤ 2/3, output (x̂, y*).
2. Otherwise compute M = max_j (x*C)_j exactly. If M ≤ 2/3, output (x', y*), with x' from Lemma 2.
3. Otherwise let j* = argmax_j (x*C)_j, find a row i with R_ij* > 1/3 − 4η and C_ij* > 1/3 − 4η by quantum search, and output (i, j*).

*Proof.* Step 1: every row earns at least 0, and max_i (Ry*)_i ≤ x*Ry* + η ≤ v_r + 2η ≤ 2/3 + 2η; every column earns at least 0, and max_j (x̂C)_j ≤ v_c + 2η ≤ 2/3 + 2η. Step 2: by Lemma 2 every row of supp x' loses at most 5/8 against y*, and every column loses at most M + μ/(1 − μ) ≤ 2/3 + 4η for η ≤ 1/8. Step 3: x* secures at least v_r − 2η > 2/3 − 2η against every column (Lemma 5 of [3]). For i drawn from x*, E[1 − R_ij*] < 1/3 + 2η and E[1 − C_ij*] < 1/3, so by Markov's inequality each of R_ij* ≤ 1/3 − 4η and C_ij* ≤ 1/3 − 4η has probability below 1/2, and the search has a solution. Both players lose at most 2/3 + 4η in (i, j*). The cost is dominated by the two zero-sum games. ∎

### Theorem 4

For every δ > 0, a (0.6528 + δ)-WSNE can be found with Õ(√k δ^{−2.5} + δ^{−3}) quantum queries.

*Proof.* Run Algorithm 2 of [3] with z ≈ 0.013906, sparse approximate solutions of both zero-sum games, the thresholds 2/3 − z + η in Steps 2 and 3 as in the query version of [3], and Lemma 2 for the output of Step 3 (5/8 < 2/3 − z). Every other quantity the algorithm uses is available within the same accuracy:
- Step 3 needs max_j (x*C)_j (quantum maximum, c = s);
- Step 4 needs R_ij* for i ∈ supp x* and (x_b C)_{j*} (2s queries);
- Step 5 needs a best response j' to x_b (quantum maximum, c = s), the pure (2/3 − z)-WSNE test for the rows of supp x* in the columns j* and j', which uses max_i R_ij*, max_i R_ij' and max_j C_ij for i ∈ supp x* (O(s√k log k) queries), and the rows b and s, which lie in supp x* (2s queries).

The preconditions of Lemma 4 of [3] follow as in the query version of [3]: Conditions 1 and 3 from Lemma 5 of [3], Condition 2 from the threshold of Step 3, and Condition 4 from the explicit test. ∎

**Remark (query version of [3]).** This hints at a possible gap in the proof of Theorem 4 of [3]. Step 3 of Algorithm 2 outputs (x*, y*) as a well-supported equilibrium, which needs every row in the support of x* to be a near best response to y*. This holds for an exact solution of (R, −R), as in Theorem 3 of [3], but may fail for an ε/2-NE. For example, R = [[0.9, 0.9], [0, 0]], C ≡ 1/2, x* = (1 − ε, ε) and y* uniform give an ε-NE of (R, −R) that passes Steps 2 and 3, while row 2 loses 0.9. The bound O(k log k/ε²) of Theorem 4 of [3] holds with the following repair: in Step 3, output (x', y*) with x' from Lemma 2. With approximate payoff vectors in place of the exact maximum and estimates, the same proof applies, and the repair needs no further queries.

### Theorem 5

Let R = e_{i*}1ᵀ (row i* all ones, all other entries 0) and C = 1 − R, a zero-one constant-sum game. Then:
- an ε-NE needs Ω(√k) − O(1/(1 − ε)) quantum queries, hence Ω(√k) for ε ≤ 1 − c/√k with a suitable constant c;
- an ε-WSNE needs Ω(√k) quantum queries for every ε < 1;
- classically, the same bounds hold with k in place of √k.

*Proof.* The row player gains exactly 1 − x_{i*} by deviating, and the column player is indifferent. An ε-NE therefore has x_{i*} ≥ 1 − ε. At most ⌊1/(1 − ε)⌋ rows carry this much mass, and one query per row identifies i*. An ε-WSNE with ε < 1 has supp x = {i*}, since every other row loses 1. Finding a unique marked item among k needs Ω(√k) quantum queries [16] and Ω(k) classical queries. ∎

### Theorem 6

An ε-NE with ε < 1/(4k) needs Ω(k) quantum queries, even in zero-one constant-sum games.

*Proof.* Use the family of [1, Section 4]: in a hidden column c, C_ic = 1 for all i; every other column j has C_{r_j j} = 0 and C_ij = 1 for i ≠ r_j; and R = 1 − C. If y_c ≤ 1/2, column c pays 1, so the column player gains xRy by deviating. The uniform row earns (1 − y_c)/k ≥ 1/(2k) against y, so the row player gains at least 1/(2k) − xRy. One of the two gains is at least 1/(4k). So every ε-NE with ε < 1/(4k) has y_c > 1/2 and reveals c. Given c, a quantum search for a zero in column c (O(√k) queries) separates the instances above from the instances in which every column has exactly one zero. For this decision problem, relate each instance with one zero per column to the k instances obtained by deleting the zero of one column. Each instance has k neighbours, and each position separates an instance from at most one neighbour, so the relational adversary bound [11] gives Ω(√(k · k/(1 · 1))) = Ω(k). ∎

The bound also follows from the zero-sum lower bound Ω(√(max(m, n) · min(m, n, 1/ε))) in [zero-sum-games-precision-lower-bound](../zero-sum-games-precision-lower-bound/), after the affine map from [−1, 1] to [0, 1], which doubles ε.

## Scope

- For small constant ε the quantum query complexity lies between Ω(√k) (Theorem 5) and O(k²), while the classical randomized one is k^{2−o(1)} [6]. Below (3 − √5)/2, for example at the polynomial-time thresholds 0.3393 and 1/3 [8], no algorithm with o(k²) queries is known in either model.
- For ε < 1/(4k) the bounds are Ω(k) and O(k²).
- The exponents of 1/δ and the polylogarithmic factors are not optimized.

## Checks

- [sim/check_nash.py](sim/check_nash.py) runs the algorithms of Theorems 1 to 3 classically on 480 games (uniform, zero-one, high-payoff, coordination, permutation, transposed and common-payoff games with k ≤ 24), with zero-sum solutions from averaged multiplicative weights, optional sparse sampling, and value estimates perturbed by up to 0.05. It asserts:
  - that Theorem 1 always gives a 1/2-NE;
  - the bounds α + 2η + ε' (Theorem 2) and 2/3 + 4η (Theorem 3), with η and ε' measured exactly, in every branch of both algorithms;
  - Lemma 2 on 3000 random games: removed mass at most 8ε'/3 and column payoffs shifted by at most μ/(1 − μ);
  - the example of the remark, for the stated profile and for the output of averaged multiplicative weights;
  - the identity of Theorem 5 on random profiles, the parameters (k, k, 1, 1) of the relation of Theorem 6 by enumeration for k ≤ 4, and the bound 1/(4k) of Theorem 6 on 2000 random profiles.

**Not formalized:** Theorems 1 to 6 and Lemmas 1 and 2 are Claims. Theorem 4 uses Lemma 4 of [3] as stated there.

## References

1. J. Fearnley, R. Savani. Finding approximate Nash equilibria of bimatrix games via payoff queries. ACM Transactions on Economics and Computation. arXiv:1310.7419.
2. J. Fearnley, M. Gairing, P. W. Goldberg, R. Savani. Learning equilibria of games via payoff queries. Journal of Machine Learning Research. arXiv:1302.3116.
3. A. Czumaj, A. Deligkas, M. Fasoulakis, J. Fearnley, M. Jurdziński, R. Savani. Distributed methods for computing approximate equilibria. Algorithmica. arXiv:1512.03315.
4. A. Bouland, Y. M. Getachew, Y. Jin, A. Sidford, K. Tian. Quantum speedups for zero-sum games via improved dynamic Gibbs sampling. ICML 2023. arXiv:2301.03763.
5. J. van Apeldoorn, A. Gilyén. Quantum algorithms for zero-sum games. arXiv:1904.03180.
6. M. Göös, A. Rubinstein. Near-optimal communication lower bounds for approximate Nash equilibria. FOCS 2018. arXiv:1805.06387.
7. H. Bosse, J. Byrka, E. Markakis. New algorithms for approximate Nash equilibria in bimatrix games. Theoretical Computer Science.
8. A. Deligkas, M. Fasoulakis, E. Markakis. A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games. arXiv:2204.11525.
9. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.
10. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46, 1998. arXiv:quant-ph/9605034.
11. A. Ambainis. Quantum lower bounds by quantum arguments. Journal of Computer and System Sciences 64, 2002. arXiv:quant-ph/0002066.
12. T. Li, S. Chakrabarti, X. Wu. Sublinear quantum algorithms for training linear and kernel-based classifiers. ICML 2019.
13. T. Li, X. Wang, Y. Zhang. Near-optimal quantum algorithms for computing (coarse) correlated equilibria of general-sum games. arXiv:2510.16782.
14. R. J. Lipton, E. Markakis, A. Mehta. Playing large games using simple strategies. EC 2003.
15. S. Kontogiannis, P. Spirakis. Well supported approximate equilibria in bimatrix games. Algorithmica.
16. C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani. Strengths and weaknesses of quantum computing. SIAM Journal on Computing 26, 1997. arXiv:quant-ph/9701001.

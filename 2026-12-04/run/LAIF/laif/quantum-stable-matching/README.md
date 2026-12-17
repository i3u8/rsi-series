# Quantum query complexity of stable matching

Written 1 Dec 2026.

An instance of the stable marriage problem has n men and n women, and every agent ranks all agents of the other side in a strict order (its list). A matching is stable if no man m and woman w prefer each other to their partners; such a pair is a blocking pair. Deferred acceptance [3] finds a stable matching with at most n² proposals, and Θ(n²) queries are necessary classically: for deterministic algorithms in [1], and for randomized algorithms and communication protocols in [2]. To our knowledge, no quantum query bounds for this problem have been stated.

**Model.** The input is accessed through one or both of the following oracles, each query at unit cost:

- the list oracle L: (a, i) ↦ the i-th entry of the list of agent a;
- the rank oracle R: (a, b) ↦ the position of b in the list of agent a.

The model LR has both oracles. An algorithm must output a stable matching (any one) with probability at least 2/3. One query to L is simulated with O(√n) queries to R by Grover search [4] over the positions, and vice versa, so a lower bound in LR holds in L and in R. A master-list instance is one in which all women have the same list.

## Results

| Problem | Model | Previous best bound (classical) | Quantum bound |
|---|---|---|---|
| Find a stable matching | LR, L, R | Θ(n²) [1, 2] | Ω(n^{3/2}) (Theorem 1), O(n²) |
| Find a stable matching, master lists | L, R, LR | | Θ(n^{3/2}) up to a factor log n (Theorems 1, 2) |
| Verify a matching | R, LR | | Θ(n) (Theorem 4) |
| Verify a matching | L | | Ω(n), O(n^{3/2} log n) (Theorem 4) |

**Search primitives.** Grover search with an unknown number of marked items [4, 8] finds a marked item among N, or reports that there is none, with O(√N) queries; a returned item is checked with one more evaluation of the predicate, so errors are one sided, and O(log(1/δ)) repetitions give error δ. *Find first:* if the first position ℓ with a true predicate exists, it is found with probability at least 1 − δ using O(√ℓ log(n/δ)) queries, for lists of length at most n: search the prefixes of length 2^t for t = 0, 1, ... until one contains a true position, then halve the last interval repeatedly and search its left half; the prefix lengths and halves form geometric sums bounded by O(√ℓ), and each of the O(log n) Grover calls is run with error δ/(4 log n). Minimum finding [7] returns the minimum of N values with O(√N) queries at constant error.

**Theorem 1 (lower bound).** Every quantum algorithm that finds a stable matching with error at most 1/3 in the model LR makes at least c n^{3/2} − O(n) queries, with c = 0.005. This holds already for master-list instances with a unique stable matching. The same bound holds in L and in R.

*Proof.* Let K ≥ 2 and n = 2K. The men are m_1, ..., m_K and d_1, ..., d_K, and the women are t_1, ..., t_K and f_1, ..., f_K. An input is a pair (σ, p), where σ is a permutation of {1, ..., K} and p ∈ {1, ..., K}^K. The list of m_i is the base list (t_1, ..., t_K, f_1, ..., f_K) with the entries at positions p_i and K + σ(i) exchanged, so f_{σ(i)} stands at position p_i and t_{p_i} at position K + σ(i). The list of d_s starts with t_s and continues in a fixed order. Every woman has the list d_1 > ... > d_K > m_1 > ... > m_K. These lists do not depend on the input.

*Unique output.* With a master list, the stable matching is unique and is given by serial dictatorship in master order: by induction along the master list, the k-th man must be matched to the first woman on his list who is not matched to an earlier man, since otherwise the two form a blocking pair, and the matching so obtained is stable. Here d_s takes t_s, and then m_i takes f_{σ(i)}: all t's are taken, f_{σ(i)} is the only f at a position at most K in his list, and the women f_{σ(i)} are distinct. So every algorithm outputs σ. For odd n, a man who is last on the master list and a woman who is last on every man's list are added; serial dictatorship matches them to each other.

*Locality.* Call a query to the oracle of m_i a row query for s if it is L(m_i, s) with s ≤ K or R(m_i, t_s), and a column query for c if it is L(m_i, K + c) or R(m_i, f_c). The answer to a row query for s depends only on whether p_i = s, and on σ(i) when it does; the answer to a column query for c depends only on whether σ(i) = c, and on p_i when it does. All other queries have fixed answers.

*Adversary.* Let Γ be the 0/1 matrix on inputs with Γ[x, y] = 1 for x = (σ, p) and y = (σ ∘ (i j), p') with i ≠ j, p'_i ≠ p_i, p'_j ≠ p_j and p'_l = p_l for l ∉ {i, j}. Then Γ is symmetric, Γ[x, y] = 1 implies σ ≠ σ ∘ (i j), and every row has m = C(K, 2)(K − 1)² ones, so ‖Γ‖ = m. Fix a query q to the oracle of m_i, and let Γ_q be the restriction of Γ to pairs on which the answers to q differ. A pair (x, y) with x_q ≠ y_q moves i, so p_i ≠ p'_i and σ(i) ≠ σ'(i), and exactly one of x, y is *own* for q: it has p_i = s (row query for s) or σ(i) = c (column query for c). So Γ_q is the adjacency matrix of a bipartite graph between own and other inputs. An own input has at most (K − 1)·(K − 1)² neighbours (the choice of j, p'_i and p'_j). An other input y has at most (K − 1)² neighbours: for a row query, p''_i = s is forced and j and p''_j are free; for a column query, j is forced by σ'(j) = c and p''_i, p''_j are free. By the Schur test, ‖Γ_q‖ ≤ ((K − 1)³(K − 1)²)^{1/2} = (K − 1)^{5/2}. The spectral adversary bound [6] gives

  Q_{1/3} ≥ (1 − 2(2/9)^{1/2})/2 · m/(K − 1)^{5/2} ≥ 0.0285 · K(K − 1)^{1/2}/2,

which is at least c n^{3/2} − O(n) for K = ⌊n/2⌋. ∎

**Theorem 2 (master lists).** On master-list instances, a stable matching can be found with O(n^{3/2} log n) queries in each of the models L, R and LR. By Theorem 1 this is optimal up to the factor log n.

*Proof.* The master list is read with n queries: in L as the list of one woman, in R as the ranks R(w_1, m) of all men, sorted. Serial dictatorship then processes the men in master order. In L, the k-th man finds the first position j on his list for which L(m, j) is not yet taken (one query per evaluation). At most k − 1 women are taken, so the position is at most k, and find first with δ = n^{−2} costs O(√k log n). In R, the k-th man takes the untaken woman of minimum rank R(m, w), found by minimum finding [7] over the n women, repeated O(log n) times, at cost O(√n log n). Summing over k gives O(n^{3/2} log n) with total error at most 1/n, and the output is the unique stable matching. ∎

**Theorem 3 (quantum deferred acceptance).** In LR, for every rule that chooses which free man proposes next, a quantum version of man-proposing deferred acceptance outputs the man-optimal stable matching with probability at least 1 − 1/n using

  O(A + log n · Σ_s ℓ_s^{1/2}) ≤ O((AP)^{1/2} log n) ≤ O(n A^{1/2} log n)

queries, where the corresponding classical run has A acceptances, ℓ_s is the number of proposals in the s-th search of a man (from his current position to the first woman who accepts him), and P = Σ_s ℓ_s is the number of proposals. The same holds for woman-proposing deferred acceptance, and running both and stopping at the first that finishes costs the minimum of the two bounds.

*Proof.* Each woman w stores her current partner and his rank r_w, as classical data. A free man m resumes at the position after his last proposal and searches for the first j such that w = L(m, j) is free or R(w, m) < r_w; each evaluation takes two queries. The women he skips reject him at this moment, and since the partners of women only improve, they would reject him at any later moment as well. So the sequence of accepted proposals is a valid execution of deferred acceptance, which ends in the man-optimal stable matching [3]; every execution makes the same set of proposals, since each man proposes exactly to the women he ranks at or above his man-optimal partner. The search costs O(ℓ_s^{1/2} log n) with error n^{−3} by find first, and the update costs O(1) queries. There are A ≤ n² searches, so the total error is at most 1/n, and the Cauchy-Schwarz inequality gives Σ_s ℓ_s^{1/2} ≤ (AP)^{1/2} with P ≤ n². ∎

On master-list instances with the men in master order, A = n and P ≤ n(n + 1)/2, which gives Theorem 2 again in LR.

**Theorem 4 (verification).** Given a perfect matching μ, deciding whether μ is stable

(a) takes O(n) queries in R and in LR;

(b) needs Ω(n) queries in LR, hence in all three models;

(c) takes O(n^{3/2} log n) queries in L.

*Proof.* (a) Read r_m = R(m, μ(m)) and r_w = R(w, μ(w)) for all agents (2n queries). A pair (m, w) is blocking if and only if R(m, w) < r_m and R(w, m) < r_w, which costs 2 queries. Grover search over the n² pairs takes O(n) queries.

(c) Find the position r_a of μ(a) in the list of every agent a by Grover search over n positions, O(n^{1/2} log n) each. Then search over the triples (m, j, k) with j < r_m, w = L(m, j), k < r_w and L(w, k) = m, which exist if and only if μ has a blocking pair: O((n³)^{1/2}) = O(n^{3/2}) queries.

(b) Let n be divisible by 4, q = n/4, and μ(m_i) = w_i, indices mod n. Man i has the list w_{i+1}, ..., w_{i+q}, then w_i, then the remaining women in order of the offset; woman j has the list m_{j+1}, ..., m_{j+q}, then m_j, then the rest. A blocking pair (m_i, w_j) would need both j − i and i − j in {1, ..., q} mod n, which is impossible, so μ is stable. The candidates are the pairs (i, j) with j − i mod n in {q + 1, ..., 3q − 1}; there are n(n/2 − 1) of them. For a candidate (i, j), the flipped instance exchanges w_j with the entry at position g(j − i) in the list of m_i, and m_i with the entry at position g(i − j) in the list of w_j, where g(d) = (d − q − 1) mod q; in it, (m_i, w_j) is a blocking pair. The upper parts (offsets 1 to q) and the candidates (offsets q + 1 to 3q − 1) are disjoint, and each residue of g has at most two candidate offsets, so every L or R query has a different answer from the base instance in at most two flipped instances. The bound of [5] with X = {base}, Y = the flipped instances, m = n(n/2 − 1), m' = 1 and ℓ_max ≤ 2 gives Ω((n(n/2 − 1)/2)^{1/2}) = Ω(n). If 4 does not divide n, add up to three pairs who rank each other first and are ranked last by everyone else; they never block. ∎

**Proposition 5 (deferred acceptance on two cyclic blocks).** For h ≥ 3, let S_h be the instance with men m_0, ..., m_{h−1} and women w_0, ..., w_{h−1}, where man i has the list w_{i mod (h−1)}, w_{i+1 mod (h−1)}, ... through all of w_0, ..., w_{h−2}, followed by w_{h−1}, and woman j has the list m_{j+1}, m_{j+2}, ... (indices mod h). Let B_{2h} consist of S_h and a copy of S_h with the roles of men and women exchanged, where every agent ranks its own block first and the other block afterwards.

(a) For all h, S_h has a unique stable matching, m_0 ↦ w_{h−1} and m_i ↦ w_{i−1} for i ≥ 1. Man-proposing deferred acceptance on S_h makes h² − h + 1 proposals, and on B_{2h} the stable matching is unique.

(b) For 3 ≤ h ≤ 7, the minimum over all execution orders of the number of acceptances of man-proposing deferred acceptance on S_h is (h − 1)² + 1. For h = 3, 4, the minimum over all execution orders of the number of acceptances on B_{2h} is (h − 1)² + 1 + h, both for man-proposing and for woman-proposing deferred acceptance. Part (b) is computational.

*Proof of (a).* Let k = h − 1. If m_a with a ≥ 1 were matched to w_{h−1}, the last woman on his list, then (m_a, w_{a−1}) would block, since m_a is the first choice of w_{a−1}. So m_0 is matched to w_{h−1}. Every real woman w_j (j < k) must then hold a man she prefers to m_0, one of m_{j+1}, ..., m_k, since m_0 prefers every w_j to w_{h−1}. By induction on j from k − 1 down to 0, the men m_{j+2}, ..., m_k are already matched to w_{j+1}, ..., w_{k−1}, so w_j holds m_{j+1}. This gives m_i ↦ w_{i−1}. This matching is stable, since every real woman holds her first choice and w_{h−1} has the only proposer. Each man ends at the last real woman of his list, so he proposes to all k real women, and m_0 also to w_{h−1}: hk + 1 = h² − h + 1 proposals. In B_{2h} no pair across the blocks blocks, since both agents hold a partner of their own block, so the stable matchings are the products of those of the blocks, and each block has one. ∎

An algorithm that simulates deferred acceptance one accepted proposal at a time makes at least one query per acceptance, so on these instances its cost is at least the minima in (b), from either side.

## Scope

- In the model LR, and so also in L and R, the general bounds are Ω(n^{3/2}) and O(n²). Whether a stable matching can be found with o(n²) quantum queries, or whether Ω(n²) holds, is open. Theorem 3 gives O(n^{3/2} log n) whenever some execution order with A = O(n) acceptances is followed, from either side.
- Theorem 2 needs the promise that all women share one list. The family of Theorem 1 satisfies it, so the two theorems determine the complexity of this class up to the factor log n.
- Verification in L: Ω(n) and O(n^{3/2} log n), open in between.
- Proposition 5(b) is computational for n ≤ 8 for the two-block family and for h ≤ 7 for S_h; a proof for all h is open. It concerns executions of deferred acceptance, not the query complexity of the problem.
- The error constant of Theorem 1 follows [6]; logarithmic factors in Theorems 2 to 4 come from error reduction.

## Checks

- [sim/lb_family.py](sim/lb_family.py): for the family of Theorem 1, that the stable matching is unique and equals {d_s t_s} ∪ {m_i f_{σ(i)}} (all matchings enumerated for K ≤ 3; man-optimal equals woman-optimal for K ≤ 5); the locality of every L and R query to the main men (K ≤ 4); and the adversary ratio computed exactly for K = 2, 3, 4: max_q ‖Γ_q‖ = (K − 1)^{5/2} and ‖Γ‖/max_q ‖Γ_q‖ = K(K − 1)^{1/2}/2 (asserts).
- [sim/da_cost.py](sim/da_cost.py): for random, master-list, Theorem 1 and S_h instances up to n = 128, that every execution order gives the same matching and the same number of proposals, the bound Σ_s ℓ_s^{1/2} ≤ (AP)^{1/2}, A = n and Σ_s ℓ_s^{1/2} ≤ Σ_k k^{1/2} on master lists in master order, P = h² − h + 1 and the matching of Proposition 5(a) for h ≤ 39 and h = 64, 128, and the minima over all execution orders of Proposition 5(b) by exhaustive search (asserts).
- [sim/verify_lb.py](sim/verify_lb.py): for n = 8, 12, 16, that the base instance of Theorem 4(b) is stable, that every flipped instance has the blocking pair (m_i, w_j), and that every L or R query depends on at most two candidates (asserts).

## Lean

The library `StableMatchLB` in `lean/` (Lean v4.36.0-rc1, Mathlib d875a8de) uses only the axioms propext, Classical.choice and Quot.sound (`lean/axioms.txt`).

- Master lists: `master_unique` shows that a master list admits at most one stable matching.
- Theorem 1:
  - `target_stable`, `family_unique` and `family_determines` show that every instance `(σ, p)` of the family has the unique stable matching `d_s ↦ t_s`, `m_i ↦ f_{σ(i)}`, so that the output determines `σ`.
  - `rank_row`, `rank_col`, `list_row`, `list_col` and `list_rank` give the locality of every `R` and `L` query to a man `m_i`.
  - `c0_bounds` shows `0.02855 < (1 − 2(2/9)^{1/2})/2 < 0.0286`, `schur_value` gives `((K − 1)³(K − 1)²)^{1/2} = (K − 1)^{5/2}`, `adv_ratio` gives the ratio `K(K − 1)^{1/2}/2`, and `final_bound` gives `c0 · K(K − 1)^{1/2}/2 ≥ 0.005 n^{3/2} − n/2` with `n = 2K`.
- Theorem 4(b): `no_short_both` shows that no pair blocks the base instance, and `g_at_most_two` that each residue of `g` has at most two candidate offsets.
- Proposition 5(a) for `S_h`: `sh_stable_iff` shows that a matching is stable exactly when `w_j` holds `m_{j+1}` (indices mod `h`). So `sh_unique` gives one stable matching, `m_0 ↦ w_{h−1}` and `m_i ↦ w_{i−1}`, for every `h ≥ 2`.
- Non-vacuity:
  - `family_example_not_stable` gives a matching of the family that is not stable.
  - `sh_exists` shows that `S_h` has a stable matching.
  - `sh_refl_not_stable` shows that the identity matching of `S_h` is not stable.

**Not formalized:** Theorems 1 to 4 are Claims. Lean checks the combinatorics and the arithmetic listed above, but not the adversary bounds of [5, 6], the row counts of `Γ` and the Schur test, or the algorithms of Theorems 2 to 4. In Proposition 5(a), the number of proposals `h² − h + 1` and the statement for `B_{2h}` are proved on paper only. Proposition 5(b) is a computation.

## References

1. C. Ng, D. S. Hirschberg. Lower bounds for the stable marriage problem and its variants. SIAM Journal on Computing 19 (1990).
2. Y. A. Gonczarowski, N. Nisan, R. Ostrovsky, W. Rosenbaum. A stable marriage requires communication. SODA 2015. arXiv:1405.7709.
3. D. Gale, L. S. Shapley. College admissions and the stability of marriage. American Mathematical Monthly 69 (1962).
4. L. K. Grover. A fast quantum mechanical algorithm for database search. STOC 1996.
5. A. Ambainis. Quantum lower bounds by quantum arguments. STOC 2000; Journal of Computer and System Sciences 64 (2002).
6. P. Høyer, T. Lee, R. Špalek. Negative weights make adversaries stronger. STOC 2007.
7. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014 (1996).
8. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).

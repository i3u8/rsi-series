# Quantum one-sided unateness testing below n^{2/3}

Written 2 Dec 2026.

A Boolean function f: {0,1}^n → {0,1} is unate if in every variable it is either monotone non-decreasing or monotone non-increasing. It is ε-far from unate if it differs from every unate function on at least an ε fraction of the inputs. An edge (x, x^{(i)}) along variable i is bichromatic if f(x) ≠ f(x^{(i)}); it is monotone if x_i = f(x) and anti-monotone otherwise. A function is unate exactly when it has no edge violation, that is, no two bichromatic edges along the same variable with opposite orientations. Classically, adaptive one-sided testing takes Õ(n^{3/4}/ε²) queries [1] and Õ(n^{2/3}/ε²) queries [2], and every adaptive tester needs Ω̃(n^{2/3}) queries for constant ε [3]. For monotonicity, a quantum tester with Õ(n^{1/4} ε^{-1/2}) queries is known [4]. To our knowledge no quantum result on unateness testing has been stated.

The tester of [1] finds a violation as a collision between two independent trials. The quantum walk for element distinctness [5, 6], applied to these trials, gives a one-sided quantum tester with O(√n · polylog(n/ε) · ε^{-4/3}) queries, below the classical lower bound. An address construction reduces the collision problem to unateness testing and gives a quantum lower bound of Ω(n^{1/3}) for ε ≤ 1/(32√(log₂ n)).

**Model.** Query access to f through the oracle |x, b⟩ ↦ |x, b ⊕ f(x)⟩. A tester accepts every unate f with probability at least 2/3 and rejects every f that is ε-far from unate with probability at least 2/3. It is one-sided if it accepts every unate f with probability 1. Only queries are counted. Õ hides factors polylogarithmic in n/ε.

## Results

| Problem | Previous best bound | Ours |
|---|---|---|
| One-sided unateness testing, adaptive | Õ(n^{2/3}/ε²) classical [2]; Ω̃(n^{2/3}) for every classical adaptive tester at constant ε [3] | O(√n · log^{11} n · log²(n/ε) · ε^{-4/3}) + Õ(√n) quantum queries, one-sided (Theorem 1, under Assumption A) |
| Quantum lower bound for unateness testing, two-sided error | none known to us | Ω(n^{1/3}) queries for every ε ≤ 1/(32√(log₂ n)) (Theorem 2); Ω(ε^{-1/2}) for 2^{-n} ≤ ε ≤ 1/4 (Proposition 3) |

Theorem 1 separates quantum and classical query complexity for unateness testing at constant ε: Õ(√n) against Ω̃(n^{2/3}). The dependence on ε, ε^{-4/3} against ε^{-2}, is also smaller than in [1, 2]. The Õ(√n) term is the classical algorithm of Lemma 1 of [1] for functions of high total influence, which does not depend on ε.

## Lemma T (collisions among pre-sampled trials)

**Setting.** A classical procedure draws seeds (r_1, ..., r_N) from a distribution D without querying f; the seeds need not be independent. Trial j computes a value g_f(r_j) ∈ V with at most c adaptive queries, where the queries and the value depend only on r_j and the answers. A symmetric relation R ⊆ V × V is a certificate for a property P: if R(g_f(r_j), g_f(r_k)) holds for some j ≠ k, then f ∉ P. Let p_f be the probability over D that some j ≠ k satisfy R.

**Lemma T.** There is a quantum algorithm with O(c · N^{2/3}) queries to f that never rejects f ∈ P and rejects every f with probability at least (2/3) p_f.

*Proof.* Draw the seeds classically and fix them.
1. *Item oracle.* The map |j, v⟩ ↦ |j, v ⊕ g_f(r_j)⟩ is computed by executing the c-query computation of g_f(r_j) reversibly, with the seed table as classical data selected by j, copying the value and undoing the computation. This takes 2c queries. All coins of a trial are part of its seed, so g_f(r_j) is a deterministic function of f and the oracle is exact.
2. *Walk.* Take the Johnson graph on the s-subsets U ⊆ [N], with s = ⌈N^{2/3}⌉, and the data d(U) = {(j, g_f(r_j)) : j ∈ U}. A subset is marked if it contains j, k with R(g_f(r_j), g_f(r_k)). Setting up d(U) costs s item queries, one step of the walk (one element leaves, one enters) costs 2 item queries, and checking costs none, since the marking is a function of d(U). The walk that swaps a uniform element of U with a uniform element outside U has spectral gap δ = N/(s(N − s)) ≥ 1/s. If some pair j, k satisfies R, the uniform fraction of marked subsets is at least s(s − 1)/(N(N − 1)) ≥ (s/N)²/2 for s ≥ 2.
3. *Search.* By the search theorem of [5], a marked subset is found with probability at least 2/3 at a cost of O(S + ε_M^{-1/2}(δ^{-1/2} U + C)) with S = s, U = 2, C = 0 and ε_M ≥ (s/N)²/2. This is O(s + (N/s)√s) = O(N^{2/3}) item queries, that is O(c · N^{2/3}) queries to f. For the relation of equality this is the walk of [6].
4. *One-sided error.* The algorithm measures U and d(U), looks in d(U) for a pair with R, recomputes the two values with 2c queries and rejects only if R holds for them. Since R is a certificate, no f ∈ P is rejected.
5. *Success.* If the fixed seeds contain a pair with R, step 3 succeeds with probability at least 2/3. Averaging over D gives (2/3) p_f. ∎

For bipartiteness and expansion of bounded-degree graphs, the same combination of a classical collision tester with the element distinctness walk appears in [7].

## Theorem 1

**Assumption A.** The algorithm of [1, Section V] (Figures 5 and 6 there) and Lemmas 1 and 2 of [1] are as stated in the FOCS 2017 version of [1], with the query bound (4) there. The proofs of Lemmas 1 and 2 are given in the full version of [1].

**Theorem 1.** Under Assumption A, there is a quantum algorithm that, given ε > 0 and query access to f: {0,1}^n → {0,1}, accepts every unate f with probability 1, rejects every f that is ε-far from unate with probability at least 2/3, and makes O(√n · polylog(n/ε) · ε^{-4/3}) queries, more precisely O(√n · log^{11} n · log²(n/ε) · ε^{-4/3}) + Õ(√n), where the last term is the query bound of Lemma 1 of [1].

**The tester of [1].** It rejects only when it has found an edge violation, so it is one-sided. It has three parts.
- Lemma 1 of [1]: if the total influence I_f exceeds 6√n, a non-adaptive algorithm with Õ(√n) queries finds an edge violation with probability at least 2/3.
- For f that is ε-far from unate with I_f ≤ 6√n, Lemma 2 of [1] (the scores lemma) and the bucketing of [1, Lemma 3] give parameters t, r, H and a set I of variables. With α = |I| 2^t/n, the algorithm Alg-Case-1 of [1, Figure 5] handles α ≥ log² n and Alg-Case-2 of [1, Figure 6] handles α < log² n.
- Each of the two repeats a fixed number of iterations (O(1), or K = log³ n/α). An iteration draws a set S ⊆ [n] of size 2^t uniformly. It then runs M trials AE-Search(x, S) with x uniform, which give a set A of directions of monotone edges. It runs M′ trials AE-Search(y, T) with T ⊆ S of size 2^r and y uniform, which give a set B of directions of anti-monotone edges. It rejects if A ∩ B ≠ ∅. Lemmas 5 to 8 of [1] show that this happens with probability at least 2/3 when the parameters are right.
- The subroutine AE-Search [1, Figure 4] makes L + 2 = O(log n) queries and returns either nothing or a direction i together with the bichromatic edge (x, x^{(i)}), which it has queried [1, Fact 1].
- The parameters t, r and the bucket are not known and are tried in all combinations, O(log² n · log(n/ε)) of them. If t < r, the roles of the two orientations are exchanged by testing f(x ⊕ 1^n) instead.

**Proof of Theorem 1.**
1. Run the algorithm of Lemma 1 of [1] classically. It is one-sided and settles every f with I_f > 6√n.
2. The trial counts M, M′ and K depend on α. Run every value α′ that is a power of 2 in [ε̃²/(2√n), √n], where ε̃ is the parameter of [1, Section V] (Lemma 3 of [1] gives α ≥ ε̃²/(2√n), and α ≤ 2^t ≤ √n). Use 2α′ where a count grows with α and α′ where it shrinks. For the value α′ ≤ α < 2α′, every count is at least the one of [1], and additional trials can only add pairs. This multiplies the number of trials by O(log(n/ε)).
3. Let D be the distribution of all seeds of all trials of both cases, over all parameter values and all repetitions. A seed holds the parameter values, the iteration, the set S of that iteration, the side, the point, the set T for the second side, and the random sets and coin of AE-Search. No set is drawn with queries, so D is a distribution of pre-sampled seeds as in Lemma T. The value of a trial is "none" or the pair (i, orientation) of the edge it has found, translated back to f for the runs on f(x ⊕ 1^n), with c = L + 2.
4. Let R relate (i, σ) and (i′, σ′) when i = i′ and σ ≠ σ′. Both edges are bichromatic edges of f, so a pair with R is an edge violation, and R is a certificate for unateness. Whenever the tester of [1] rejects, its outputs contain such a pair, so p_f is at least its rejection probability, at least 2/3 for every f that is ε-far from unate with I_f ≤ 6√n.
5. By bound (4) of [1], the number of trials per value of α′ is O(n^{3/4} log^{15} n · log²(n/ε) · ε^{-2}), so N = O(n^{3/4} log^{15} n · log³(n/ε) · ε^{-2}) in total. Lemma T gives O(c · N^{2/3}) = O(√n · log^{11} n · log²(n/ε) · ε^{-4/3}) queries.
6. Both parts reject only on an edge violation, so the algorithm is one-sided. A constant number of repetitions raises the success probability to 2/3. ∎

## Theorem 2

**Theorem 2.** For every ε ≤ 1/(32√(log₂ n)), every quantum ε-tester for unateness, also with two-sided error, makes Ω(n^{1/3}) queries.

**Construction.** Let a be even, M_a = {u ∈ {0,1}^a : |u| = a/2}, m = |M_a| = C(a, a/2), φ: M_a → [m] a fixed bijection and R = ⌈3m/2⌉. For h: [m] → [R] and o: [m] → {0,1} define f_{h,o} on {0,1}^a × {0,1}^R by

  f(u, y) = 1 if |u| > a/2,  0 if |u| < a/2,  y_{h(φ(u))} ⊕ o(φ(u)) if |u| = a/2.

Here n = a + R.

**Lemma G.** (a) If h is injective, f_{h,o} is unate for every o. (b) If h is 2-to-1, call a colour c conflicting if its two regions φ^{-1}(h^{-1}(c)) carry different values of o, and let C be the number of conflicting colours. Then f_{h,o} has distance exactly C · 2^{-a-1} to unateness.

*Proof.* (a) An edge along u_j joins the layers |u| and |u| + 1. If neither is the middle layer, both ends have the same value. From the middle layer to the layer above, the value goes to 1, and from the layer below to the middle layer it comes from 0. Two points of the middle layer are never adjacent along u_j. So every bichromatic edge along u_j is monotone. The function depends on y_c only on the region of the single address u with h(φ(u)) = c, if there is one, with the orientation o(φ(u)). So each variable has one orientation, and f is unate.
(b) Let g be unate with orientation σ_c in y_c. For a conflicting colour c, one of its two regions has orientation different from σ_c. In that region, the edges along y_c form a perfect matching of 2^{n−a−1} bichromatic edges with the wrong orientation, and g differs from f at one end of each. These edges are disjoint for different colours, so g differs from f on at least C · 2^{n−a−1} points. Setting the wrong region of each conflicting colour to 0 changes exactly half of its points and gives a unate function, as in (a). ∎

*Proof of Theorem 2.* Take an instance h: [m] → [R] of the collision problem, which is promised to be injective or 2-to-1. Choose o uniformly at random, without queries. A query to f_{h,o} needs one query to h, or two when computed reversibly. If h is injective, f_{h,o} is unate by Lemma G(a). If h is 2-to-1, C has the binomial distribution with m/2 trials and mean m/4, so C ≥ m/8 except with probability e^{-m/16} [8]. Then Lemma G(b) and C(a, a/2) ≥ 2^a/√(2a) give distance at least m · 2^{-a-4} ≥ 1/(16√(2a)). From m ≤ n and 2^a ≤ m√(2a) it follows that a ≤ 2 log₂ n, so the distance is at least 1/(32√(log₂ n)) ≥ ε. Hence a tester with Q queries decides the collision problem with 2Q queries and error at most 1/3 + e^{-m/16}. Deciding whether h is injective or 2-to-1 with range at least 3m/2 needs Ω(m^{1/3}) quantum queries [9], and m ≥ (n − a)/2. For other values of n, add variables on which f does not depend. This keeps unateness and the distance to unateness, since a nearest unate function may be restricted to a fixed value of these variables. An ε-tester is also an ε′-tester for every ε′ ≥ ε, which gives the bound for all ε ≤ 1/(32√(log₂ n)). ∎

The region where f depends on y is the middle layer of the address cube. This keeps every edge along an address variable monotone, and it is the reason for the factor 1/√(log n) in ε.

**Proposition 3.** For 2^{-n} ≤ ε ≤ 1/4, every quantum ε-tester for unateness makes Ω(ε^{-1/2}) queries.

*Proof.* Let k = ⌊log₂(1/(4ε))⌋ ≤ n − 2 and K = 2^k ≥ 1/(8ε). For z ∈ {0,1}^K with at most one 1, let f_z(x) = z_{x_1...x_k} · (x_{k+1} ⊕ x_{k+2}), with x_1...x_k read as an index. For z = 0, f_z = 0 is unate. For z = e_b, every 2-dimensional face along x_{k+1}, x_{k+2} inside the subcube x_1...x_k = b is an exclusive-or square, and a unate function agrees with it on at most 3 of its 4 points, since a restriction of a unate function is unate. So the distance is at least 2^{-k-2} ≥ ε (and [x_1...x_k = b] · (x_{k+1} ∨ x_{k+2}) is unate at exactly this distance). One query to f_z needs one query to z, and deciding whether z = 0 needs Ω(√K) = Ω(ε^{-1/2}) quantum queries [10]. ∎

## Scope

- All bounds count queries to f. No bound on the number of gates is stated. The walk of Lemma T reads the pre-sampled seeds as classical data.
- Theorem 1 holds under Assumption A: the algorithm, Lemmas 1 and 2 and the query bound (4) of [1] as stated in its FOCS 2017 version. The polylogarithmic factor of the Õ(√n) term is that of Lemma 1 of [1].
- The exponents 11 and 2 of the logarithms in Theorem 1 come from the bound (4) of [1] and the enumeration of α. They are not optimized.
- Theorem 2 holds for ε ≤ 1/(32√(log₂ n)), not for constant ε. It does not match Theorem 1.

## Checks

- [sim/lemma_checks.py](sim/lemma_checks.py) checks exactly, for N ≤ 10 and every s, the spectral gap N/(s(N − s)) of the walk in Lemma T and the probability s(s − 1)/(N(N − 1)) that a uniform s-subset contains a fixed pair. It checks Lemma G(a) by testing every edge for a = 4 with injective h, and for a = 4, 6 with 2-to-1 h and one orientation per colour. It checks Lemma G(b) for a = 4, 6 with random o, with matching lower and upper bounds, and the distance 2^{-k-2} of Proposition 3 for n = 6 and every k ≤ 4.
- [sim/exactdist.py](sim/exactdist.py) computes the distance to unateness of the construction of Theorem 2 for a = 4 directly: the minimum over all orientations of the maximum matching of violated pairs, which is the distance to monotonicity of a Boolean function. It asserts C · 2^{n−a−1} points for 12 random choices of o.
- [sim/params.py](sim/params.py) checks the parameter bounds of the proof of Theorem 2, with added variables, for 12 ≤ n < 2 · 10^5: the distance at least 1/(32√(log₂ n)) and m/n bounded below.
- [sim/unate_trials.py](sim/unate_trials.py) runs the trial loop of [1] (AE-Search with L = ⌈4 log₂ n⌉ on a fixed set S) on the construction of Theorem 2 with 2000 added monotone noise variables (n = 2136). On unate instances with many same-orientation collisions, no pair of outputs is a violation. On far instances, noise edges outnumber edges along colour variables by 13 to 35 times and never complete a violation. For |S| = 128 and 256, the number of trials until the first violation is close to the birthday estimate for the same S (median ratio 1.08 and 1.55). It does not test the analysis of [1] on worst-case inputs, nor the quantum walk.

**Not formalized:** Lemma T, Theorems 1 and 2, Lemma G and Proposition 3 are Claims. The algorithm and Lemmas 1, 2, 3 and 5 to 8 of [1], the search theorem of [5], the collision lower bound of [9], the OR lower bound of [10] and the tail bound of [8] are used as stated there.

## References

1. X. Chen, E. Waingarten, J. Xie. Boolean unateness testing with Õ(n^{3/4}) adaptive queries. FOCS 2017. arXiv:1708.05786.
2. X. Chen, E. Waingarten. Testing unateness nearly optimally. STOC 2019. arXiv:1904.05309.
3. X. Chen, E. Waingarten, J. Xie. Beyond Talagrand functions: new lower bounds for testing monotonicity and unateness. arXiv:1702.06997.
4. A. Belovs, E. Blais. Quantum algorithm for monotonicity testing on the hypercube. Theory of Computing 11 (2015). arXiv:1503.02868.
5. F. Magniez, A. Nayak, J. Roland, M. Santha. Search via quantum walk. STOC 2007, pages 575-584.
6. A. Ambainis. Quantum walk algorithm for element distinctness. SIAM Journal on Computing 37 (2007).
7. A. Ambainis, A. M. Childs, Y.-K. Liu. Quantum property testing for bounded-degree graphs. arXiv:1012.3174.
8. W. Hoeffding. Probability inequalities for sums of bounded random variables. Journal of the American Statistical Association 58 (1963).
9. Y. Shi. Quantum lower bounds for the collision and the element distinctness problems. FOCS 2002, pages 513-519.
10. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001).

# Quantum one-sided testing of cycle-freeness

Written 2 Dec 2026.

A graph is cycle-free if it is a forest. In the bounded-degree model, a graph G on N vertices has maximum degree at most d and is given by neighbour queries: the query (v, i) with i ∈ [d] returns the i-th neighbour of v, or ⊥ if v has fewer than i neighbours, so the neighbours of v sit on ports 1, ..., deg(v). G is ε-far from cycle-free if at least εdN edges must be removed to make it a forest. A tester accepts every forest with probability at least 2/3 and rejects every graph that is ε-far with probability at least 2/3. It is one-sided if it accepts every forest with probability 1. A one-sided tester has to be certain before it rejects, which classically means that it has seen a cycle.

Classically, one-sided testing of cycle-freeness takes Θ̃(√N) queries for constant ε: a tester with Õ(poly(d/ε) · √N) queries is given in [1], and every one-sided tester needs Ω(√N) queries [3]. With two-sided error, poly(1/ε) queries suffice [3]. To our knowledge no quantum result on cycle-freeness testing has been stated.

The tester of [1] runs the bipartiteness tester of [2] on a random subdivision of G, and that tester rejects only when two random walks from the same start reach a vertex with paths of different parity. The quantum walk for element distinctness [6, 7], applied to these walks, gives a one-sided quantum tester with Õ(N^{1/3}) · poly(d/ε) queries, as was done for bipartiteness in [4]. The polynomial method on the random graphs of [4, 5] shows that this is optimal up to a logarithmic factor: one-sidedness forces the rejection probability to vanish on every forest, so every surviving term of its expansion counts a pattern with a cycle.

**Model.** Quantum query access to G through the oracle |v, i, z⟩ ↦ |v, i, z ⊕ O(v, i)⟩. Only queries are counted. Õ hides factors polylogarithmic in N, d and 1/ε.

## Results

| Problem | Previous best bound | Ours |
|---|---|---|
| One-sided cycle-freeness testing, degree bound d | classical Õ(poly(d/ε) · √N) [1]; Ω(√N) for every classical one-sided tester [3]; quantum: none known to us | O(N^{1/3} · d^{1/3} · (d/ε)^{34/3} · log^{19/3}(dN/ε)) + O((d/ε) · log N) quantum queries, one-sided; on rejection a cycle of length poly(ε^{-1} d log N) is output (Theorem 1) |
| One-sided testing of C_k-minor-freeness (no simple cycle of length at least k), constant k ≥ 4 | classical Õ(poly(d^k/ε) · √N) [1]; quantum: none known to us | Õ(N^{1/3}) · poly(d^k/ε) quantum queries, one-sided (Theorem 2) |
| Quantum lower bound for one-sided cycle-freeness testing | none known to us; with two-sided error, poly(1/ε) classical queries suffice [3] | Ω(N^{1/3}/log N) queries for d ≥ 3 and constant ε ≤ 0.07/d (Theorem 3, assuming Lemmas 2.10, 2.11, 2.12, 3.8, 3.11, 3.12 and 3.15 of [5]) |

Theorems 1 and 3 together give one-sided quantum query complexity Θ̃(N^{1/3}) for constant ε, against Θ̃(√N) classically. With two-sided error the quantum complexity does not depend on N (Corollary 4).

## Lemma T (collisions among pre-sampled trials)

**Setting.** A classical procedure draws seeds (r_1, ..., r_M) from a distribution D without querying the input x; the seeds need not be independent. Trial j computes a value g_x(r_j) ∈ V with at most c adaptive queries, where the queries and the value depend only on r_j and the answers. A symmetric relation R ⊆ V × V is a certificate for a property P: if R(g_x(r_j), g_x(r_k)) holds for some j ≠ k, then x ∉ P. Let p_x be the probability over D that some j ≠ k satisfy R.

**Lemma T.** There is a quantum algorithm with O(c · M^{2/3}) queries to x that never rejects x ∈ P and rejects every x with probability at least (2/3) p_x.

*Proof.* Draw the seeds classically and fix them.
1. *Item oracle.* The map |j, v⟩ ↦ |j, v ⊕ g_x(r_j)⟩ is computed by executing the c-query computation of g_x(r_j) reversibly, with the seed table as classical data selected by j, copying the value and undoing the computation. This takes 2c queries. All coins of a trial are part of its seed, so g_x(r_j) is a deterministic function of x and the oracle is exact.
2. *Walk.* Take the Johnson graph on the s-subsets U ⊆ [M], with s = ⌈M^{2/3}⌉, and the data d(U) = {(j, g_x(r_j)) : j ∈ U}. A subset is marked if it contains j, k with R(g_x(r_j), g_x(r_k)). Setting up d(U) costs s item queries, one step of the walk (one element leaves, one enters) costs 2 item queries, and checking costs none, since the marking is a function of d(U). The walk that swaps a uniform element of U with a uniform element outside U has spectral gap δ = M/(s(M − s)) ≥ 1/s. If some pair j, k satisfies R, the uniform fraction of marked subsets is at least s(s − 1)/(M(M − 1)) ≥ (s/M)²/2 for s ≥ 2.
3. *Search.* By the search theorem of [6], a marked subset is found with probability at least 2/3 at a cost of O(S + ε_M^{-1/2}(δ^{-1/2} U + C)) with S = s, U = 2, C = 0 and ε_M ≥ (s/M)²/2. This is O(s + (M/s)√s) = O(M^{2/3}) item queries, that is O(c · M^{2/3}) queries to x. For the relation of equality this is the walk of [7].
4. *One-sided error.* The algorithm measures U and d(U), looks in d(U) for a pair with R, recomputes the two values with 2c queries and rejects only if R holds for them. Since R is a certificate, no x ∈ P is rejected.
5. *Success.* If the fixed seeds contain a pair with R, step 3 succeeds with probability at least 2/3. Averaging over D gives (2/3) p_x. ∎

## Theorem 1

**Theorem 1.** There is a quantum algorithm that, given d, ε and neighbour-query access to a graph G on N vertices of degree at most d, accepts every forest with probability 1, rejects every G that is ε-far from cycle-free with probability at least 2/3, and makes

O(N^{1/3} · d^{1/3} · (d/ε)^{34/3} · log^{19/3}(dN/ε)) + O((d/ε) · log N)

queries. When it rejects, it outputs a simple cycle of G of length poly(ε^{-1} d log N).

**The tester of [1].** For τ: E → {1, 2}, let G_τ replace every edge e with τ(e) = 2 by a path of two edges through a new vertex a_e. Then G_τ has at most (d + 1)N vertices and degree at most d. By [1, Lemma 3.1], if G is a forest then G_τ is bipartite for every τ, and if G is ε-far from cycle-free with ε ≥ c_1/(dN), then for uniform τ, with probability at least 1 − exp(−c_2 εdN), G_τ is (c_3 ε/(2d))-far from bipartite, for universal constants c_1, c_2, c_3. Algorithm 3.3 of [1] draws τ and runs the bipartiteness tester of [2] on G_τ with proximity parameter c_3 ε/(2d). A uniform vertex of G_τ is drawn with O(log N) queries to G, a neighbour query to an original vertex of G_τ costs one query to G, and a neighbour query to some a_e costs none.

**The tester of [2].** It repeats T = O(1/ε) times: draw a uniform start s, perform K walks of length L from s, where each step stays at the current vertex v with probability 1 − deg(v)/(2d) and moves to each neighbour with probability 1/(2d), and reject if some vertex is reached by a walk prefix whose path has even length and by one whose path has odd length. In the analysis of [2, Section 4.6], K = O(√N · log^{1/2}(N/ε) · ε^{-4}) and L = O(log⁶(N/ε) · ε^{-8}), and the tester rejects every graph that is ε-far from bipartite with probability at least 2/3 [2, Theorem 2]. It rejects only when it has found an odd closed walk, so it never rejects a bipartite graph.

**Proof of Theorem 1.**
1. If ε < c_1/(dN), read all dN entries. This is within the bound. Otherwise set ε̃ = c_3 ε/(2d), let T, K, L be the parameters of [2] for proximity ε̃ and (d + 1)N vertices, and draw τ classically.
2. Draw T start vertices s_1, ..., s_T of G_τ classically, as in [1, Algorithm 3.3], with O(log N) queries each.
3. Trials: for t ≤ T and j ≤ K, the seed r_{t,j} holds t and the coins of walk j from s_t. The value is t together with the trace of the walk, the list of pairs (vertex of G_τ, parity of the path length so far). A step needs at most one query to G (choose i ∈ [2d]; if i ≤ d and the current vertex is original, query (v, i) and translate the answer with τ), so c = L. The starts and τ were chosen before, and Lemma T is applied with them fixed as classical data.
4. Relation: R*(a, b) holds if a and b have the same t and some vertex occurs with parity 0 and with parity 1 in the union of the two traces. It covers two walks and, with a = b, a single walk. If R* holds, G_τ has an odd closed walk, hence an odd simple cycle, and contracting the vertices a_e gives a simple cycle of G. If G is a forest, G_τ is a forest for every τ and R* never holds, so R* is a certificate.
5. The tester of [1] rejects exactly when some pair satisfies R*. So for G that is ε-far, p_G is at least its rejection probability, which is at least (1 − e^{−c_1 c_2}) · 2/3, a positive constant. Lemma T with M = TK trials rejects with a constant probability and never rejects a forest. A constant number of repetitions with fresh τ, starts and seeds gives 2/3.
6. Counting: T = O(d/ε), K = O(√(dN) · (d/ε)⁴ · log^{1/2}(dN/ε)) and L = O((d/ε)⁸ · log⁶(dN/ε)), since log((d + 1)N/ε̃) = O(log(dN/ε)). Hence (TK)^{2/3} · L = O(N^{1/3} · d^{1/3} · (d/ε)^{34/3} · log^{19/3}(dN/ε)), and step 2 adds O((d/ε) · log N).
7. Output: recompute the two walks of the found pair with 2L queries and extract the cycle as in step 4. Its length is at most 2L. ∎

The same parameters give O(√(dN) · (d/ε)^{13} · log^{13/2}(dN/ε)) queries for the classical tester of [1].

## Theorem 2

**Theorem 2.** For every constant k ≥ 4 there is a quantum algorithm that accepts every graph with no simple cycle of length at least k with probability 1, rejects every graph of degree at most d that is ε-far from this property with probability at least 2/3, makes Õ(N^{1/3}) · poly(d^k/ε) queries, and outputs a simple cycle of length at least k when it rejects.

*Proof.* Construction 5.7 of [1] defines a graph G' with one vertex per vertex of G and one per "spot" of G. The neighbours of a vertex of G' are determined by the 3k-neighbourhood of a vertex of G, so a neighbour query to G' costs d^{O(k)} queries to G, as a deterministic function of G. If this exploration meets a simple cycle of length at least k, that cycle is a certificate. G' has O(N) vertices for constant d and k and degree at most d^{k−1}, and a uniform vertex of G' is drawn classically [1, Section 5.2]. By [1, Claims 5.9 and 5.10], G' is cycle-free if G has no simple cycle of length at least k, and G' is Ω(ε)-far from cycle-free (with factors depending on d^k) if G is ε-far. Algorithm 5.8 of [1] runs Algorithm 3.3 of [1] on G'. Apply the proof of Theorem 1 to G' with c = L · d^{O(k)}. A trial whose computation meets a long cycle gets the value FAIL, and R* holds for every pair that contains FAIL. A pair with R* on G' gives a cycle in G', hence a cycle of length at least k in G. The exponent of N stays 1/3. ∎

The polynomial in d^k/ε is the one inherited from [1, Claim 5.10] and is not made explicit here.

## Theorem 3

**Theorem 3.** Let d ≥ 3 and let ε ≤ 0.07/d be a constant. Every quantum algorithm that accepts every forest with probability 1 and rejects every graph of degree at most d on N vertices that is ε-far from cycle-free with probability at least 2/3 makes Ω(N^{1/3}/log N) queries. The proof uses Lemmas 2.10, 2.11, 2.12, 3.8, 3.11, 3.12 and 3.15 of [5] as stated there.

**The distribution of [4, 5].** Let M ≥ n with 2ℓ dividing M. Split M ambient vertices into ℓ blocks of M/ℓ, draw three uniform perfect matchings in every block (one per colour), place n visible vertices in uniformly chosen blocks, and let G be the coloured multigraph induced on the visible vertices. Every colour class is a partial matching, and the query (v, j) returns the colour-j neighbour of v or ⊥. Write P_{M,ℓ} for this distribution and use the grid {1 ≤ ℓ ≤ R, |M − M_0| ≤ R^{3/2}, 2ℓ | M} with R = ⌊n^{2/3}/100⌋ and M_0 = 4⌈11n/40⌉. The facts used from [5]:
- The rejection probability of a q-query algorithm is a multilinear polynomial of degree at most 2q in the response indicators [8], written in a canonical form in which every monomial is a set of non-null responses, and a monomial of degree k has a coefficient of absolute value at most 2^k [5, Lemma 2.10].
- Expected values over P_{M,ℓ} are rational functions whose denominators divide D_q(M, ℓ) = ∏_{a ≤ 2q} (M − (2a − 1)ℓ)^{⌊2q/a⌋}, with numerators of degree O(q log q) [5, Lemma 2.11].
- For a consistent coloured pattern F with cycle rank β(F) = e(F) − v(F) + c(F), the probability W_F(M, ℓ) that all edges of F occur is ℓ^{β(F)} B_F(M, ℓ)/D_q(M, ℓ) for a polynomial B_F of degree O(q log q) [5, Lemma 3.8].
- Overflow of a block has probability exp(−Ω(n^{1/3})) on the grid, and for q ≤ c_0 n^{1/3}/log n the expectations under the process with and without overflow differ by η = o(1) [5, Lemmas 3.11 and 3.12].
- There is a polynomial A_q of degree O(q log q) with |D_q A_q − 1| ≤ 0.01 on the grid [5, Lemma 3.15].
- If |Q(X, ℓ)| ≤ 1 whenever 1 ≤ ℓ ≤ R, |X − C| ≤ R^{3/2}/2 and ℓ | X, and |Q(C, 1) − Q(C, 2)| ≥ γ for a constant γ > 0, then deg Q = Ω(√R) [5, Lemma 2.12], [4].
- At (M_0, 1) the visible graph has at least 3n − 3M_0/2 ≥ 1.3n edges [5, Section 3.1].

**Proof of Theorem 3.**
1. *Simple graphs.* For a coloured multigraph G on [n] as above, let G' on the 4n names [n] ∪ ([n] × [3]) subdivide every colour-j edge {u, w} by the vertex (min(u, w), j); unused names are isolated. G' is simple and has degree at most 3 ≤ d. Port i of an original vertex u answers (min(u, w), j) for the i-th colour j present at u, with w the colour-j neighbour; this reads the three entries of u, so 3 queries. A subdivision vertex (u, j) has the neighbours u and w on ports 1 and 2 if u < w, and none otherwise; this reads one entry. The ports of G' have no gaps. G' has the same cycle rank as G, and G' is a forest if and only if G is. If the cycle rank of G is at least 0.3n, then G' is (0.075/d)-far from cycle-free. For a graph size N that is not a multiple of 4, take n = ⌊N/4⌋ and add at most 3 isolated vertices; the distance stays at least 0.07/d for N ≥ 45. So a one-sided tester for graphs on N vertices with q queries gives an algorithm on coloured multigraphs with at most 6q queries (computing and uncomputing each answer) that accepts every coloured forest with probability 1. Let T' be three independent runs of it that rejects if one of them rejects. T' makes at most 18q queries, accepts every coloured forest with probability 1 and rejects every G of cycle rank at least 0.3n with probability at least 1 − 3^{-3} > 0.96.
2. *Only cycles remain.* Let r be the rejection probability of T', a polynomial of degree at most 36q in canonical form. Let D be the set of coloured multigraphs on [n] whose colour classes are partial matchings. On D, a monomial with consistent responses equals [F ⊆ G] for its pattern F, and a monomial with inconsistent responses is zero and has expectation zero. So r(G) = Σ_F c_F [F ⊆ G] on D. Every pattern F is itself in D and D is closed under taking subgraphs, so the functions [F ⊆ ·] form a basis of the functions on D and the c_F are unique. Forests in D are closed under taking subgraphs and r vanishes on them, so induction on the number of edges (r(F) = Σ_{F' ⊆ F} c_{F'}) gives c_F = 0 for every forest F. Hence the expectation of r under P_{M,ℓ} without the overflow condition is Σ_{β(F) ≥ 1} c_F W_F = ℓ H(M, ℓ)/D_q(M, ℓ) with deg H = O(q log q).
3. *Degree.* Suppose q ≤ c_0 n^{1/3}/log n for a small constant c_0. Let ρ(M, ℓ) ∈ [0, 1] be the expected rejection probability under P_{M,ℓ} conditioned on no overflow. Then ρ = ℓH/D_q + η with η = o(1) on the grid. Let P = H A_q/2, a polynomial of degree O(q log q). Since P = (ρ − η) D_q A_q/(2ℓ), |P| ≤ 1.01(1 + o(1))/(2ℓ) < 1 on the grid. At (M_0, 1) there is one block, so no overflow, and the cycle rank is at least 1.3n − n = 0.3n, so ρ(M_0, 1) ≥ 0.96 and P(M_0, 1) ≥ 0.96 · 0.99/2 − o(1) > 0.47. At (M_0, 2), P < 0.26. With Q(X, ℓ) = P(2X, ℓ) and C = M_0/2, Lemma 2.12 of [5] gives deg P = Ω(√R) = Ω(n^{1/3}). So q log q = Ω(n^{1/3}), which contradicts the assumption for c_0 small enough. Hence q = Ω(N^{1/3}/log N). ∎

Step 2 is where one-sidedness enters: the rejection probability is zero on every forest, which removes all forest patterns exactly. In the two-sided bounds of [5] for bipartiteness and expansion, forest patterns cancel instead in a difference of two acceptance probabilities.

## Corollary 4

**Corollary 4.** For d ≥ 3 and constant ε ≤ 0.07/d, one-sided quantum testing of cycle-freeness needs Θ̃(N^{1/3}) queries, while two-sided quantum testing needs a number of queries that depends on ε but not on N.

*Proof.* The bounds for one-sided testing are Theorems 1 and 3. The two-sided classical tester of [3, Theorem 4.2] makes poly(1/ε) queries and is also a quantum tester. ∎

So every lower bound for cycle-freeness testing that grows with N has to use one-sided error, as Theorem 3 does.

## Scope

- All bounds count queries. No bound on the number of gates is stated. The walk of Lemma T reads the pre-sampled seeds and τ as classical data.
- The exponents of d/ε and of the logarithm in Theorem 1 come from the parameters of [2, Section 4.6] and are not optimized. The polynomial in d^k/ε in Theorem 2 is not made explicit.
- Theorem 3 holds for d ≥ 3 and constant ε ≤ 0.07/d. It says nothing about the dependence on ε, and it rests on Lemmas 2.10, 2.11, 2.12, 3.8, 3.11, 3.12 and 3.15 of [5] as stated there.
- Minor-closed properties other than cycle-freeness and C_k-minor-freeness are not covered.

## Checks

- [sim/trial_loop.py](sim/trial_loop.py) runs the walks of [2] on G_τ, with τ sampled lazily, and the relation R*.
  - Forests: breadth-first spanning forests of the random graphs below and random trees of degree at most 3, with 2000 and 8000 vertices and 5 choices of τ each. G_τ is 2-coloured exactly, and the relation never holds in 20√N walks.
  - Far graphs: a Hamiltonian cycle plus a random perfect matching with random names and ports, a cubic graph with half the edges subdivided, and a cubic graph with paths of length 3, each with N from about 10³ to 2 · 10⁴ and 15 runs. Every pair found gives an odd closed walk in G_τ, from which a simple cycle of G is extracted and checked edge by edge. The median number of walks until the first pair is 0.1 to 1.03 √N.
  - The walk length ⌈log₂ N⌉² (times 9 for paths of length 3) is a practical choice, not the L of [2], so this does not test the constants of [2].
- [sim/step1_check.py](sim/step1_check.py) checks Step 1 of the proof of Theorem 3. It samples the distribution at (M_0, 1) for n = 400, 2000 and 8000, where m/n is about 1.36 and the cycle rank is about 0.36n. It asserts that G' is simple, has degree at most 3, has no port gaps, needs at most 3 lookups per answer, keeps the cycle rank, and is at distance about 0.030 for d = 3.
- [sim/mobius_patterns.py](sim/mobius_patterns.py) checks Step 2 on coloured multigraphs with 5 vertices and 2 colours, and compares the pattern probabilities ℓ/(M − ℓ)², 1/(M − ℓ)² and ℓ/(M − ℓ)³ of a double edge, a path and a triangle with an exact enumeration.
- [sim/lemma38_check.py](sim/lemma38_check.py) checks Lemma 3.8 of [5] numerically. It covers 157 random coloured patterns with at most 6 vertices and possibly several components, computed symbolically over the partitions of the components and compared with an exact enumeration at three values of (M, ℓ). In all of them the power of ℓ in the reduced numerator equals the cycle rank.

**Not formalized:** Lemma T, Theorems 1, 2 and 3 and Corollary 4 are Claims. The following are used as stated there:
- Lemma 3.1, Algorithms 3.3 and 5.8, Construction 5.7 and Claims 5.9 and 5.10 of [1];
- Theorem 2 of [2] with the parameters of its Section 4.6;
- Theorem 4.2 of [3];
- Lemmas 2.10, 2.11, 2.12, 3.8, 3.11, 3.12 and 3.15 of [5];
- the search theorem of [6] and the polynomial bound of [8].

## References

1. A. Czumaj, O. Goldreich, D. Ron, C. Seshadhri, A. Shapira, C. Sohler. Finding cycles and trees in sublinear time. Random Structures & Algorithms 45(2):139-184, 2014. ECCC TR12-035. arXiv:1007.4230.
2. O. Goldreich, D. Ron. A sublinear bipartiteness tester for bounded degree graphs. Combinatorica 19(3):335-373, 1999.
3. O. Goldreich, D. Ron. Property testing in bounded degree graphs. Algorithmica, pages 302-343, 2002.
4. A. Ambainis, A. M. Childs, Y.-K. Liu. Quantum property testing for bounded-degree graphs. APPROX/RANDOM 2011, pages 365-376. arXiv:1012.3174.
5. C. Kayal, S. Sen, D. Szabó. Near-optimal quantum query lower bounds on bipartiteness and expansion testing in the bounded-degree graph model. arXiv:2610.01752.
6. F. Magniez, A. Nayak, J. Roland, M. Santha. Search via quantum walk. STOC 2007, pages 575-584.
7. A. Ambainis. Quantum walk algorithm for element distinctness. SIAM Journal on Computing 37 (2007).
8. R. Beals, H. Buhrman, R. Cleve, M. Mosca, R. de Wolf. Quantum lower bounds by polynomials. Journal of the ACM 48 (2001).

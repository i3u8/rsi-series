# Quantum lower bounds for the discrete Fréchet distance: n^{1.5−o(1)} time under QSETH, and query bounds in high dimension

Written 26 Nov 2026, revised 28 Nov 2026.

The standard dynamic program computes the discrete Fréchet distance of two sequences of n points in time O(n²) [4]. Classically, an algorithm in time O(n^{2−ε}) would refute the Orthogonal Vectors hypothesis [3]. On the quantum side, no algorithm faster than quadratic is known, and the only conditional lower bound we know of is linear. That bound comes from the hardness of Orthogonal Vectors under the depth-2 Quantum Strong Exponential Time Hypothesis [1, Section 3.1], combined with the reduction of [3].

Two results follow:

- Theorem 1: under the depth-2 Quantum Strong Exponential Time Hypothesis of [1] and a compression-obliviousness assumption for grid reachability, the discrete Fréchet distance needs quantum time n^{1.5−o(1)} · d^{O(1)}. The hard instances have dimension d = polylog n.
- Theorem 4: unconditionally, in dimension d = 2m, two sequences of n and m ≤ n points need Ω((√n · m)^{1−ε}) quantum queries. For m = n this is n^{1.5−ε}.

## Definitions and hypotheses

Let M be a Boolean K × L matrix. REACH(M) = 1 if there is a sequence of cells from (0, 0) to (K−1, L−1) whose entries are all 1, where each step goes from (i, j) to (i+1, j), (i, j+1) or (i+1, j+1).

For a truth table t of length 2^n with n even, write M_t(a, b) = t(a, b) for a, b ∈ {0, 1}^{n/2}, in lexicographic order. REACH(M_t) is then a property of truth tables in the sense of [1, Section 2.2].

The discrete Fréchet distance of P = (P_0, …, P_{K−1}) and Q = (Q_0, …, Q_{L−1}) is at most δ iff REACH holds for the matrix [d(P_i, Q_j) ≤ δ] [4]. The input is given by query access to the coordinates of the points.

**Hypotheses.**
- (Q) DEPTH2-QSETH: [1, Conjecture 3] for the class DEPTH2 of polynomial-size depth-2 circuits with unbounded fan-in AND and OR gates.
- (H) REACH is DEPTH2-compression oblivious in the sense of [1, Section 2.2].

## Results

**Theorem 1.** Assume (Q) and (H). Then for every ε > 0 and every constant c, no bounded-error quantum algorithm decides, in time O(n^{1.5−ε} · d^c), whether two sequences of n points in {0, 1}^d have discrete Fréchet distance at most a given δ.

The metric is the Hamming metric. On {0, 1}^d this is the L₁ metric, and Euclidean distance with threshold √δ gives the same decisions.

**Theorem 4.** For every ε > 0, deciding whether two sequences of n and m points in {0, 1}^{2m}, with m ≤ n, have discrete Fréchet distance at most δ in the Hamming metric needs Ω((√n · m)^{1−ε}) bounded-error quantum queries to the coordinates.

Status: Theorem 1 is conditional on (Q) and (H), and Theorem 4 is unconditional. Lemma 3 and the matrix encoding of Theorem 4 are checked in Lean. Lemma 2 is checked by scripts.

## Before and after

| Problem | Previous best bound | This work |
|---|---|---|
| Quantum time, discrete Fréchet, dimension d = polylog n | n^{1−o(1)} under (Q), implied by [1, Section 3.1] with [3]; upper bound O(n²) [4] | n^{1.5−o(1)} d^{O(1)} under (Q) and (H) |
| Quantum queries, discrete Fréchet, n and m ≤ n points, dimension 2m | None stated, to our knowledge | Ω((√n · m)^{1−o(1)}), unconditional |

## Proof

**Lemma 2 (query complexity of REACH).** For every ε > 0 and K ≥ L ≥ 1, the bounded-error quantum query complexity of REACH on K × L matrices is Ω((√K · L)^{1−ε}).

*Proof.* By [2, Theorem 7], connectivity from (0, 0) to (n, k) in a subgraph of the directed n × k grid, n ≥ k, needs Ω((√n · k)^{1−ε}) quantum queries to the edges. The grid edges are (x, y) → (x+1, y) and (x, y) → (x, y+1).

Map the grid to cells as follows:
- vertex (x, y) goes to cell (3x, 3y), which is always 1;
- the edge (x, y) → (x+1, y) goes to the cells (3x+1, 3y) and (3x+2, 3y);
- the edge (x, y) → (x, y+1) goes to the cells (3x, 3y+1) and (3x, 3y+2).

Both cells of an edge are 1 iff the edge is present, and every other cell is 0. The 1-cells lie on the lines x ≡ 0 or y ≡ 0 (mod 3). The only diagonal steps between two of them go from the last cell of an edge to the first cell of the next edge, past a vertex cell that is always 1. So diagonal steps add no connections.

For K ≥ 3n+1 and L ≥ 3k+1, place this matrix in the corner (0, 0) of a K × L matrix. Add a monotone staircase of 1s from (3n, 3k) to (K−1, L−1), and set every other cell to 0. REACH of the result equals grid connectivity. Each cell is a function of at most one edge variable, so the query bound transfers with n = ⌊(K−1)/3⌋ and k = ⌊(L−1)/3⌋. ∎

**Lemma 3 (reduction).** Let C be a depth-2 circuit with m bottom gates on n variables, split as x = (a, b). There are vectors p_a, q_b ∈ {0, 1}^{3m} and a threshold δ such that hamming(p_a, q_b) ≤ δ iff C(a, b) = 1. Each coordinate is computed from C and a (or b) in time O(mn).

*Proof.* A literal at the top counts as a bottom gate of fan-in 1, so C is a CNF or a DNF.

For a DNF:
- Let α_t(a) = 1 if a satisfies the first-half literals of term t, and β_t(b) = 1 if b satisfies its second-half literals. Then C(a, b) = 1 iff ⟨α(a), β(b)⟩ ≥ 1.
- Pad both vectors to weight m, each side on its own block of m coordinates: p_a = (α(a), π(a), 0^m) and q_b = (β(b), 0^m, π(b)). The padded vectors have the same inner product.
- So hamming(p_a, q_b) = 2m − 2⟨α(a), β(b)⟩, and δ = 2m − 2.

For a CNF:
- Let u_c(a) = 1 if a falsifies the first-half literals of clause c, and v_c(b) = 1 if b falsifies its second-half literals. Then C(a, b) = 1 iff ⟨u(a), v(b)⟩ = 0.
- Pad as before, and complement q_b.
- So hamming(p_a, q_b) = m + 2⟨u(a), v(b)⟩, and δ = m. ∎

**Proof of Theorem 1.** Let C be a depth-2 circuit of size s = poly(n) on n variables, and let K = 2^{n/2}. Lemma 3 gives two sequences of K points in dimension d = 3s = polylog K. Their Fréchet decision equals REACH(M_tt(C)), and each coordinate query is answered from C in time poly(n).

An algorithm as excluded in Theorem 1 would decide REACH in the white-box setting of [1] in time O(K^{1.5−ε} · poly(n)). By (Q), which applies to REACH by (H), the white-box time is Ω(Q(REACH)). By Lemma 2 with K = L, that is Ω(K^{1.5−ε/2}), a contradiction. ∎

**Proof of Theorem 4.** For a K × L matrix M with K ≥ L, let p_i = (1 − M_ij, M_ij)_{j < L} ∈ {0, 1}^{2L}, let q_j be the unit vector at the second coordinate of column j, and let δ = L − 1. Then hamming(p_i, q_j) = L + 1 − 2M_ij. So the Fréchet decision of the K points p_i and the L points q_j is REACH(M).

Each coordinate of p_i is one entry of M or its negation, and the q_j are fixed. Lemma 2 with n = K and m = L then gives the bound. ∎

## Lean

`lean/FrechetQSETH.lean` (Lean 4 with Mathlib, standard axioms only; see `lean/axioms.txt`) works with vectors `ι → Bool`:

- `hamming_eq`, `hamming_compl`: hamming x y = wt x + wt y − 2⟨x, y⟩, and complementing y turns the distance d' into |ι| − d';
- `wt_padA`, `wt_padB`, `ip_pad`: the padded vectors have weight m and keep the inner product;
- `dnf_encoding`, `cnf_encoding`: the two threshold statements of Lemma 3;
- `matrix_encoding`: the encoding in the proof of Theorem 4;
- `example_dnf`, `example_cnf`, `example_matrix`: each threshold separates concrete true and false instances.

## Scripts

- `sim/scale_check.py` compares grid connectivity with REACH on the 3× scaled matrix, on every instance of size 1 × 1, 2 × 1 and 2 × 2 and on 3000 random grids up to 9 × 9.
- `sim/pad_check.py` checks the same with the staircase padding of Lemma 2, for four paddings of every small instance.
- `sim/frechet_reduction_check.py` builds the points of Lemma 3 for 4000 random CNFs and DNFs on up to 8 variables and asserts the pointwise identity. It does the same for the matrix encoding of Theorem 4 on 3000 random matrices up to 7 × 7. The Fréchet decision then equals REACH by [4], and the script checks that too.

## Limits

- Theorem 1 gives n^{1.5−o(1)} only for dimension below n. For d close to n, Theorem 4 already gives n^{1.5−o(1)} queries without hypotheses. The classical bound of [3] holds already in the plane.
- (Q) concerns depth-2 circuits, a smaller class than the NC circuits of the edit distance bound in [1, Section 4], so it is the stronger assumption.
- (H) concerns time, not queries. On the truth tables of polynomial-size circuits the query complexity of REACH is only Õ(√N), by oracle identification. Proving (H) would separate P from PSPACE [1, Theorem 1], as for the edit distance assumption of [1, Section 4.3].
- The bounds do not exclude a quantum algorithm in time o(n²).
- Not formalized: Lemma 2, the composition with the hypotheses, and Theorem 4 beyond its encoding.

## References

1. H. Buhrman, S. Patro, F. Speelman. The quantum strong exponential-time hypothesis. arXiv:1911.05686v2 (2019); published as "A framework of quantum strong exponential-time hypotheses", STACS 2021. Numbering as in arXiv v2.
2. A. Ambainis, K. Balodis, J. Iraids, K. Khadiev, V. Kļevickis, K. Prūsis, Y. Shen, J. Smotrovs, J. Vihrovs. Quantum lower and upper bounds for 2D-grid and Dyck language. MFCS 2020, arXiv:2007.03402.
3. K. Bringmann. Why walking the dog takes time: Fréchet distance has no strongly subquadratic algorithms unless SETH fails. FOCS 2014, arXiv:1404.1448.
4. T. Eiter, H. Mannila. Computing discrete Fréchet distance. Technical report, TU Wien, 1994.

## Use of AI

The reductions, the analysis, the Lean files, the scripts and this text were produced with the help of Claude Opus 5.5.

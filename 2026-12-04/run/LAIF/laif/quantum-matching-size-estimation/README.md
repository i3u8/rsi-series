# Quantum queries for estimating the size of a maximum matching

Written 30 Nov 2026.

Let μ(G) be the size of a maximum matching and ν(G) the size of a minimum vertex cover of a graph G with n vertices and average degree d̄. Following [1], estimates μ̃ and ν̃ are (α, εn)-approximations if μ/α − εn ≤ μ̃ ≤ μ and ν ≤ ν̃ ≤ αν + εn. Sublinear algorithms find such an estimate while reading only a small part of the graph. In [1] the randomized greedy maximal matching is simulated locally from a few random start vertices. This gives a (2, εn)-approximation of both μ and ν with Õ((d̄ + 1)/ε²) adjacency-list queries and with Õ(n/ε³) adjacency-matrix queries, and both are optimal in d̄ and n up to polylogarithmic factors for classical algorithms [1].

To our knowledge no quantum bounds for this estimation problem were known. The results below give a quantum algorithm with Õ(√n) matrix queries for sparse graphs, together with lower bounds.

## Results

**Models.** In the matrix model a query asks whether {u, v} is an edge. In the list model a query asks for the degree of a vertex or for its i-th neighbour. Quantum algorithms query these oracles in superposition and succeed with probability at least 2/3. All bounds count queries. Logarithmic factors are hidden in Õ.

**Theorem 1 (lower bound, matrix model).** For α ≥ 1 and 1/n ≤ ε ≤ 1/(4α), every quantum algorithm that outputs an (α, εn)-approximation of μ or ν needs Ω(√(n/(αε))) queries. This already holds on graphs of maximum degree 1.

**Theorem 2 (lower bound, list model).** For α ≥ 1, 1/√(3n) ≤ ε ≤ 1/(50α) and every integer 1 ≤ D ≤ 3ε²n, every quantum algorithm that outputs an (α, εn)-approximation of μ or ν needs Ω(√(D/(αε))) queries on graphs of average degree between D/2 and D. The hard graphs share one degree sequence, so the bound holds even when all degrees are known.

**Theorem 3 (lower bound, multiplicative).** For every α ≥ 1, a multiplicative α-approximation of μ or ν needs Ω(√n) queries in the list model.

**Theorem 4 (upper bound, list model).** Given n, ε ∈ (0, 1) and a number D ≥ d̄, a quantum algorithm outputs a (2, εn)-approximation of μ and of ν with O((D + 1) ε^{−3/2} log² n log²(n/ε)) queries.

**Theorem 5 (upper bound, matrix model).** For n ≥ 2 and ε ∈ [1/n, 1), a quantum algorithm outputs a (2, εn)-approximation of μ and of ν with an expected number of

  O( (√(n d̄)/ε² + √n/ε) · log⁴(n/ε) )

queries on every graph, without knowing d̄. Given a number D ≥ d̄, the same bound with D in place of d̄ holds in the worst case.

**Theorem 6 (upper bound, matrix model, ε^{−3/2}).** For n ≥ 2 and ε ∈ [1/n, 1), a quantum algorithm outputs a (2, εn)-approximation of μ and of ν with an expected number of

  O( (√(n d̄)/ε^{3/2} + √n/ε) · log⁵(n/ε) · log log(n/ε) )

queries on every graph, without knowing d̄. Unlike Theorem 5 it takes the constant of [1, Lemma 3.8] as a parameter. Given a number D ≥ d̄, the same bound with max(D, ε) in place of d̄ holds in the worst case.

For d̄ = O(1) and constant ε, Theorems 5 and 6 use Õ(√n) queries, which matches Theorem 1 up to logarithmic factors. For d̄ = O(ε), Theorem 6 uses Õ(√n/ε) queries, against Ω(√(n/ε)) from Theorem 1. Classical algorithms need Ω(n/(αε)) queries on the same hard graphs (proof of Theorem 1).

**Corollary (classical queries).** The query count of Lemma 5.1 (see Method) holds for the classical estimator of [1] itself. It gives a classical (2, εn)-approximation with an expected O(n log³(n/ε)/ε²) matrix queries, compared with Õ(n/ε³) in [1]. This bounds queries, not running time. Against it, the quantum gain of Theorem 6 is the factor √(εd̄/n) for d̄ ≥ ε, up to logarithmic factors.

## Method

The quantum algorithms simulate the classical estimator of [1] (Algorithm 5 of [1] on its padded graph in the matrix model, and the list-model estimator of [1]).

- **First-mistake simulation.** A classical algorithm that makes T queries, and whose answers can be predicted except for G of them, can be run with O(√(TG)) quantum queries: before each block of queries it assumes the predicted answers and uses Grover search to find the first query where the prediction fails [2]. Lemma E in the proof states the version for randomized algorithms with expected T and G, where E√((T + 1)(G + 1)) ≤ √(E[T + 1] · E[G + 1]).
- **Few edges are seen.** In the matrix model the prediction is "no edge". Lemma 5.1 shows that one run from a random start vertex makes O(n log²(n/ε)) matrix queries in expectation, and only O(d̄ log²(n/ε)) of them return an edge. The proof combines the bound on recursive edge-oracle calls of [1, Lemma 3.8] with a new bound on the expected number of exposed neighbour slots per vertex (Lemma 4.2), which uses a Chernoff bound over doubling levels.
- **Amplitude estimation.** In the list model the fraction of matched start vertices is estimated by amplitude estimation, stratified by the running time of the local oracle, over a joint superposition of start vertex and random tape. This replaces the ε^{−2} samples of [1] by ε^{−3/2}.
- **Strata by cost.** Theorem 6 runs the first-mistake simulation of a single run coherently, over a superposition of start vertex and random bits, inside amplitude estimation. Runs are stopped after O(n log²(n/ε)/ε) matrix queries, which loses at most an ε/64 fraction, and grouped by s = (T + 1)(G + 1), where T and G count the matrix queries of the run and those that return an edge. After the stop E[s] = Õ(n + n d̄/ε), and the probability of each group is estimated with a number of steps that shrinks as s grows. A short approximate count of the edges supplies the bound on d̄ that the strata need.
- **Lower bounds.** Theorem 1 distinguishes the empty graph from a hidden matching with ⌊αεn⌋ + 1 edges. Theorem 2 uses a degree-preserving 2-switch gadget, in which each entry of each adjacency list depends on one hidden bit. Both are bounded with the adversary method [3].

The full proofs are in [proof.md](proof.md).

## Assuming

From [1]: Lemma 3.8 (the expected number of edge-oracle calls per edge, summed over start vertices, with its constant), the lazy sampling of uniformly random edge ranks (Appendix A) and Lemma 5.4 (correctness of the matrix-model estimator).

## Checks

- [sim/matching_test.py](sim/matching_test.py) simulates the local matching oracle and the padded graph of [1]. It checks that the oracle is consistent and that the mean number of edge answers per start vertex stays within a constant of d̄ + 1 (asserts).
- [sim/per_start_T.py](sim/per_start_T.py) measures the matrix queries per start vertex. For n = 40 and n = 80 and ε from 0.5 down to 0.02, T/n stays between 1.40 and 2.07.
- [sim/per_start_G.py](sim/per_start_G.py) tries 10 graph families with skewed degrees. The mean number of edge answers per start vertex is at most 1.36(d̄ + 1).
- The 2-switch gadget of Theorem 2 is checked for simplicity, list symmetry and fixed degrees in matching_test.py.

**Not formalized:** all theorems and the corollary are Claims. Theorems 5 and 6 bound queries, not running time.

## References

1. S. Behnezhad. Time-optimal sublinear algorithms for matching and vertex cover. arXiv:2106.02942 (2021).
2. C. Y.-Y. Lin, H.-H. Lin. Upper bounds on quantum query complexity inspired by the Elitzur–Vaidman bomb tester. arXiv:1410.0932 (2014).
3. A. Ambainis. Quantum lower bounds by quantum arguments. arXiv:quant-ph/0002066 (2000).

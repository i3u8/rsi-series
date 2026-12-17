# Quantum one-sided testing of 2SAT

Written 2 Dec 2026.

A 2CNF formula F on n Boolean variables has maximum degree at most Δ if every variable lies in at most Δ clauses. In the bounded-degree model, every variable x has Δ incidence slots, and the query (x, i) with i ∈ [Δ] returns the clause in slot i of x, with its variables and signs, or ⊥ if the slot is unused; unused slots may occur anywhere in the list [1]. Let τ(F) be the minimum number of clauses whose deletion makes F satisfiable. F is ε-far from satisfiable if τ(F) ≥ εΔn. A tester accepts every satisfiable formula with probability at least 2/3 and rejects every ε-far formula with probability at least 2/3. It is one-sided if it accepts every satisfiable formula with probability 1, so it can only reject after it has seen an unsatisfiable set of clauses.

Satisfiability testing of bounded-degree 2CNF formulas was asked about in [9] and is a basic case of Question 12 of [8], which asks whether every bounded-width constraint satisfaction problem has a tester with a sublinear number of queries. A classical one-sided tester with Õ_{ε,Δ,ν}(n^{1/2+ν}) queries for every ν ∈ (0, 1/2) is given in [1], and Ω(√n) queries are necessary [3], as stated in [1]. To our knowledge no quantum result on 2SAT testing has been stated.

The tester of [1] rejects when two random walks in the implication graph from a literal s end at complementary literals z and z̄, and the same happens from s̄. Any such pair of walks gives an implication path s ⇝ s̄, whatever the coins of the walks. So the quantum walk for element distinctness [5, 6] can search the walks from s for one pair, as was done for bipartiteness in [4], and amplitude amplification [7] can search over the seeds. This gives a one-sided quantum tester with O(n^{1/3+ν}) queries for every fixed ν > 0. Bipartiteness is a special case of 2SAT [1], so the quantum lower bound for bipartiteness testing of [2] gives Ω(n^{1/3}/log n).

**Model.** Quantum query access to F through the oracle |x, i, z⟩ ↦ |x, i, z ⊕ O(x, i)⟩. Only queries are counted. O_{ε,Δ,ν} hides factors that depend only on ε, Δ and ν.

## Results

| Problem | Previous best bound | Ours |
|---|---|---|
| One-sided satisfiability testing of 2CNF formulas with n variables and maximum degree Δ, constant ε | classical Õ_{ε,Δ,ν}(n^{1/2+ν}) for every ν ∈ (0, 1/2) [1]; quantum: none known to us | O_{ε,Δ,ν}(n^{1/3+7ν/12} · log² n) quantum queries for every ν ∈ (0, 1/2), one-sided; on rejection an unsatisfiable set of O(log² n) clauses is output (Theorem 1) |
| Lower bound for 2SAT testing, one-sided or two-sided error | classical Ω(√n) [3]; quantum: none known to us | Ω(n^{1/3}/log n) quantum queries for Δ ≥ 6 and constant ε ≤ 0.0065/Δ (Theorem 2, implied by [2] and [1]) |

For every fixed ν > 0, the one-sided quantum query complexity of 2SAT testing with constant ε and Δ lies between Ω(n^{1/3}/log n) and O(n^{1/3+ν}), against Ω(√n) and O(n^{1/2+ν}) classically (Corollary 3).

## Lemma T′ (collisions among walks with coherent coins)

**Setting.** A coin string ω = (r_1, ..., r_M) is drawn from a distribution D on a finite set Ω without querying the input x. Trial j computes a value g_x(r_j) ∈ V with at most c adaptive queries, where the queries and the value depend only on r_j and the answers. A symmetric relation R ⊆ V × V is a certificate for a property P: if R(g_x(r_j), g_x(r_k)) holds for some j ≠ k, then x ∉ P. Let p_x be the probability over D that some j ≠ k satisfy R.

**Lemma T′.** There is a unitary B_x on a coin register C, a work register W and a flag qubit F that makes a fixed number O(c · M^{2/3}) of queries, independent of x and of the coins, such that:
1. B_x is block diagonal in the coin basis: B_x |ω⟩|0⟩|0⟩ = |ω⟩|ψ_{x,ω}⟩;
2. for every ω, the state |ψ_{x,ω}⟩ has nonzero amplitude on F = 1 only if ω contains j ≠ k with R(g_x(r_j), g_x(r_k));
3. for every ω that contains such a pair, F = 1 with probability at least 2/3.

Applied to Σ_ω √D(ω) |ω⟩, it sets F = 1 with probability at least (2/3) p_x, and only if x ∉ P.

*Proof.*
1. *Item oracle.* The map |ω⟩|j, v⟩ ↦ |ω⟩|j, v ⊕ g_x(r_j)⟩ runs the c-query computation of trial j reversibly, with r_j read from C, copies the value and undoes the computation. This takes 2c queries, and the coins cost none. All coins of a trial are part of r_j, so g_x(r_j) is a deterministic function of x and ω, and the oracle is exact.
2. *Walk.* Take the Johnson graph on the s-subsets U ⊆ [M], with s = ⌈M^{2/3}⌉, and the data d(U) = {(j, g_x(r_j)) : j ∈ U}, everything controlled by C. A subset is marked if d(U) contains a pair with R. Setting up d(U) costs s item queries, one step of the walk costs 2, and checking costs none, since the marking is a function of d(U). The walk that swaps a uniform element of U with a uniform element outside U has spectral gap at least 1/s. If ω contains a pair with R, the fraction of marked subsets is at least ε_* = (s/M)²/2, a lower bound known in advance.
3. *Search.* The search of [5] with the lower bound ε_* runs a fixed number O(ε_*^{-1/2}) of rounds and costs O(s + (M/s)√s) = O(M^{2/3}) item queries, that is O(c · M^{2/3}) queries. Where it chooses a number of rounds at random, that number is held in an extra register in uniform superposition, which costs no queries and is counted as part of ω. For the relation of equality this is the walk of [6].
4. *Flag.* F is computed reversibly from U and d(U), with no queries and no measurement. The data register always holds the exact d(U), so F = 1 only on branches where d(U), and hence ω, contains a pair with R. This is item 2. Item 3 is the success guarantee of [5], and item 1 holds because C is used only as a control. ∎

If the coins are drawn classically and fixed, the same walk with a final measurement and a classical recomputation of the found pair is the form with classical coins used in the remark after Theorem 1.

## Theorem 1

**Theorem 1.** For every Δ ≥ 1, ε ∈ (0, 1] and ν ∈ (0, 1/2) there is a quantum algorithm that, given n and query access to a 2CNF formula F on n variables of maximum degree at most Δ, accepts every satisfiable F with probability 1, rejects every ε-far F with probability at least 2/3, and makes

O_{ε,Δ,ν}(n^{1/3+7ν/12} · log² n)

queries. When it rejects, it outputs an unsatisfiable set of O(log² n) clauses of F.

**The tester of [1].** The implication graph of F has a node for each literal and the arcs ā → b and b̄ → a for each clause (a ∨ b). If two walks from s end at z and z̄, the first is a path s ⇝ z, and reversing and complementing the second gives z ⇝ s̄. Paths s ⇝ s̄ and s̄ ⇝ s make F unsatisfiable [10]. The tester of [1], after a local reduction to formulas whose clauses have two distinct variables [1, Section 6.4], works as follows.
- *Weights.* A deterministic local oracle gives every clause a weight w_e ∈ (0, 1], the average of the iterates of a gradient descent that balances the weighted degrees of complementary literals. Each weight is computed from a neighbourhood of bounded radius with c_w = O(D^{T₀+2}) queries, where D is the degree bound and T₀ depends only on ε, D and ν [1, Theorem 3.2]. Repeated queries give the same weight, and neither the number of clauses nor any preprocessing is needed.
- *Seeds.* Choose a uniform variable and a uniform slot, accept the clause found there with probability w_e, and take the complement of the queried literal as the seed s. An accepted seed has the law µ_π of [1, Section 6.3], and one proposal is accepted with probability at least p₀ = 2kε′ on far inputs, for a constant k depending on ε.
- *Walks.* Lazy forward walks: before each step stop with probability η, otherwise stay with probability 1/2, otherwise move from ℓ along a clause containing ℓ̄, chosen with probability proportional to its weight. Here η^{-1} ≤ C_h log(2n′) for a constant C_h.
- *Trials.* From s and from s̄, two batches of M walks each; reject if complementary endpoints occur in both cases.
- *Guarantee.* On every far input, the set G of seeds s with min{a(s), a(s̄)} ≥ b₀/2 has µ_π-mass at least b₀/2, where a(s) is the affinity between the endpoint distribution of a walk from s and its complement, and b₀ = c(2n′)^{-ν/2} for a constant c > 0 [1, (43), (44)]. For s ∈ G, two batches of M = ⌈2√(2n′)/b₀ + 4/b₀²⌉ walks from s contain complementary endpoints with probability at least 1/4 [1, Lemma 6.3], and likewise from s̄.

**Proof of Theorem 1.**
1. *Reduction.* Apply [1, Section 6.4]: the formula F′ has n′ = 2n variables, degree D = 2Δ and every clause on two distinct variables, it is (ε/4)-far if F is ε-far, and every query to F′ costs one query to F. A contradiction in F′ is mapped back to an unsatisfiable set of clauses of F without queries. Set ε′ = ε/4 and the parameters of [1, (38) to (44)] for n′, D, ε′ and ν. All of them can be computed from n, ε, Δ and ν.
2. *Capped walks.* With L = ⌈ln(1600M)/η⌉ = O(log² n), a walk with fixed coins runs exactly L step slots, and each step queries the slots of the current variable and the weights of the clauses containing the complement of the current literal, so c_step = O(D · c_w) queries and c = L · c_step per walk. The walk returns its endpoint and its path. The probability that one of the 2M walks of a batch pair would have continued after L steps is at most 2M(1 − η)^L ≤ 2M e^{−ηL} ≤ 1/800. So for s ∈ G the 2M capped walks from s contain two walks with complementary endpoints with probability at least 1/4 − 1/800, and likewise from s̄. A capped walk is still a path in the implication graph, so every such pair is a certificate.
3. *One trial A.* The coins (one seed proposal, and the walk coins ω_s and ω_s̄ of the two sides) are r-bit numbers held in registers in uniform superposition. (a) Make one seed proposal with 1 + c_w queries and set acc = 1 if it is accepted; if not, continue with a fixed literal, so that the number of queries does not depend on the outcome. (b) Run B_x of Lemma T′ on the 2M capped walks from s with the coins ω_s, with values (endpoint, path) and the relation "complementary endpoints". (c) Do the same from s̄ with ω_s̄. (d) Set good = acc ∧ F_s ∧ F_s̄ with no queries. A makes a fixed number O(c_w + c · M^{2/3}) of queries. With real coins, the independence of ω_s and ω_s̄ and item 3 of Lemma T′ give Pr[good] ≥ (p₀ b₀/2) · ((2/3)(1/4 − 1/800))² = 0.01375 · p₀ b₀. One trial compares at most K = 1 + 4ML(D + 2) real thresholds with coins. Coupling every r-bit coin with a real coin that it truncates, the two trials differ only if some threshold lies in the rounding cell of its coin, which has probability at most K · 2^{-r}. With r = ⌈log₂(1000K/(p₀ b₀))⌉ = O(log n) this is at most p₀ b₀/1000, so Pr[good] ≥ 0.01275 · p₀ b₀ ≥ p₀ b₀/80 = p_min.
4. *Amplification.* Run amplitude amplification of A with a number of rounds drawn uniformly from [0, ⌈1/√p_min⌉), which finds good = 1 with probability at least 1/4 when Pr[good] ≤ 1/2 [7, Lemma 2], together with one plain run of A, which covers Pr[good] > 1/2. Five repetitions use O(1/√p_min) runs of A and its inverse and succeed with probability at least 1 − (3/4)⁵ > 2/3. Measure; if good = 1, output the clauses of the four stored paths and reject, otherwise accept.
5. *One-sided error.* By item 2 of Lemma T′, good = 1 has nonzero amplitude only on branches whose stored data are paths s ⇝ s̄ and s̄ ⇝ s in the implication graph of F′, which a satisfiable formula does not have. So every satisfiable F is accepted with probability 1, for every choice of r. The output consists of four paths of at most L clauses each.
6. *Counting.* 1/√p_min = O(n^{ν/4}), and M^{2/3} = O(n^{1/3+ν/3}), since the term √(2n′)/b₀ dominates 1/b₀² for ν < 1. Hence O(1/√p_min) · O(c_w + L · c_step · M^{2/3}) = O_{ε,Δ,ν}(n^{1/3+7ν/12} · log² n). ∎

With classical coins and a classical loop over R = ⌈128/b₀⌉ seeds, each with two runs of the walk of Lemma T′ with fixed coins, the same argument gives O_{ε,Δ,ν}(n^{1/3+5ν/6} · log² n).

As a function of b₀, the quantum bound is b₀^{-1/2} · M^{2/3}, of order n^{1/3} b₀^{-7/6} + b₀^{-11/6}, against √n · b₀^{-2} + b₀^{-3} for the classical tester of [1].

## Theorem 2

**Theorem 2 (implied by [2] and [1]).** For every Δ ≥ 6 and every ε ≤ 0.0065/Δ, every quantum algorithm that accepts every satisfiable 2CNF formula on n variables of maximum degree Δ with no repeated clause with probability at least 2/3, and rejects every ε-far one with probability at least 2/3, makes Ω(n^{1/3}/log n) queries. This holds in particular for one-sided testers.

*Proof.* A graph G of maximum degree d gives the formula F_G with a variable x_u for every vertex and the clauses (x_u ∨ x_v) and (x̄_u ∨ x̄_v) for every edge uv [1]. Slots 2i − 1 and 2i of x_u hold the two clauses of port i of u, so one query to F_G costs one neighbour query to G, or two in a coherent simulation that also uncomputes the answer. F_G has degree 2d. An assignment violates exactly one clause of every edge whose ends get the same value and none of the other edges, so τ(F_G) is the minimum number of edges whose removal makes G bipartite. Composed with the bound of [2, Theorem 3.1] for graphs of degree 3, this proves the theorem for ε ≤ 3 · 10^{-3}/Δ.

The following variant starts one step earlier and does not use the reduction from signed graphs to graphs of [2, Lemma 3.16]. The hard instances of [2, Section 3.1] are signed graphs whose edges have 3 colours, each colour a partial matching; the query (v, c) returns the colour-c neighbour w of v and the sign b of the edge, or ⊥. Give an edge uv with u < v, colour c and sign b a new variable y_{uv} named (u, c), with the constraints x_u = y_{uv} and y_{uv} ⊕ x_v = b, two clauses each. The formula has 4N variable names for N vertices, degree at most 6 and no repeated clause, since every clause contains its own y_{uv}. Every slot is answered with one query (u, c), or two coherently. For every assignment of the x_u, the best choice of y_{uv} violates one clause exactly when x_u ⊕ x_v ≠ b, so τ is the frustration index, the number of edges whose removal makes the signed graph balanced. In the proof of [2, Theorem 3.2], the algorithm needs to be correct only at the parameters (M₀, 1), where every yes instance is balanced and the no instances have frustration index at least 0.026N except with probability 2^{−Ω(N)} [2, (23)]. With n = 4N this is τ ≥ 0.0065n ≥ (0.0065/Δ) · Δn. The proof of [2, Theorem 3.2] then gives Ω(N^{1/3}/log N) = Ω(n^{1/3}/log n) queries, since a constant factor in the number of queries changes only the constant. ∎

## Corollary 3

**Corollary 3.** For constant Δ ≥ 6, constant ε ≤ 0.0065/Δ and every fixed ν > 0, one-sided quantum testing of 2SAT needs Ω(n^{1/3}/log n) queries and can be done with O_ν(n^{1/3+ν}) queries.

*Proof.* Theorems 1 and 2. ∎

## Scope

- All bounds count queries. No bound on the number of gates is stated. In Theorem 1 the coins are quantum data read by the item oracle; the classical-loop variant reads them as classical data.
- The dependence on ε, Δ and ν is the one of [1]: the weight oracle costs O(D^{T₀+2}) queries with T₀ = ⌈288D/(k²β²)⌉, where k = (δ₀/4)e^{−4/δ₀}, δ₀ = min{ε′, 1/4} and β is proportional to ν. The constants are not made explicit here.
- Theorem 1 uses the guarantee of [1] on far inputs, (43) and (44) with Theorems 3.2, 4.1 and 5.1 and Lemmas 6.1 to 6.3 of [1], as stated there.
- Theorem 2 rests on the lemmas behind [2, Theorems 3.1 and 3.2] as stated there. It says nothing about the dependence on ε.

## Checks

- [sim/tester_sim.py](sim/tester_sim.py) simulates the trial of [1] in the pool form used here.
  - The weights of [1], computed globally, agree with the weights computed from the radius-(T + 1) neighbourhood of a clause alone for T = 1, 2 and 3 on 75 clauses. The relative imbalance drops from 0.895 to 0.225 between T = 1 and T = 400.
  - Satisfiable formulas: on planted satisfiable formulas with an unbalanced part, no trial finds complementary endpoints from both s and s̄, in 120 trials with uniform and with the weights of [1].
  - Every pair of walks with complementary endpoints yields a path s ⇝ s̄ that is checked arc by arc against the clauses, and every rejection yields a clause set that a strongly connected component check finds unsatisfiable.
  - An unbalanced far family: a random unsatisfiable core with 3n/2 clauses on half of the variables, plus clauses (ℓ̄ ∨ y) that send walks to literals y with no outgoing arcs. With 2000 and 8000 variables, seeds drawn from µ_π find complementary pairs from both s and s̄ within 20√(2n) walks per batch for 27 and 25 of 30 seeds with the weights of [1] at T = 300, with median batch size 1.9√(2n) and 3.3√(2n). Uniform weights give 4 and 2 of 30. The weights put 21 % to 23 % of the total weight on the clauses into the absorbing literals, against 56 % for uniform weights. T = 300 is far below the T₀ of [1], so this does not test the constants of [1].
- [sim/reduction_check.py](sim/reduction_check.py) checks both reductions of Theorem 2 by brute force: on 300 random graphs with up to 12 vertices and gaps in the ports, τ(F_G) equals the distance from bipartiteness and F_G has degree 2d; on 200 signed graphs that are unions of 3 random partial matchings, with parallel edges, τ equals the frustration index, the degree is at most 6, no clause repeats, each clause is seen from both of its variables, and each slot costs one query.
- [sim/collision_cost.py](sim/collision_cost.py) estimates the collision probability of [1, Lemma 6.3] at M = ⌈√N/a + 1/a²⌉ for 20 pairs of distributions on up to 20000 points, among them 8 pairs with affinity a = 0.05 and 0.02 where the term 1/a² matters. All frequencies are at least 0.73, against the bound 1/4. It also checks the walk cap, the exponents 1/3 + 7ν/12 and 1/3 + 5ν/6 in exact arithmetic, the precision bound 0.01375 − 0.001 ≥ 1/80 of step 3, and by sampling the truncation coupling of step 3.

**Not formalized:** Lemma T′, Theorems 1 and 2 and Corollary 3 are Claims. The following are used as stated there:
- Theorems 3.2, 4.1 and 5.1, Lemmas 6.1, 6.2 and 6.3, Section 6.4 and the parameter choices (38) to (44) of [1];
- Theorems 3.1 and 3.2 of [2] and the lemmas behind them;
- the search theorem of [5] and Lemma 2 of [7].

## References

1. Y. Yoshida. A one-sided sublinear-query tester for bounded-degree 2SAT. arXiv:2611.16176, 2026.
2. C. Kayal, S. Sen, D. Szabó. Near-optimal quantum query lower bounds on bipartiteness and expansion testing in the bounded-degree graph model. arXiv:2610.01752.
3. Y. Yoshida. Optimal constant-time approximation algorithms and (unconditional) inapproximability results for every bounded-degree CSP. STOC 2011, pages 665-674.
4. A. Ambainis, A. M. Childs, Y.-K. Liu. Quantum property testing for bounded-degree graphs. APPROX/RANDOM 2011, pages 365-376. arXiv:1012.3174.
5. F. Magniez, A. Nayak, J. Roland, M. Santha. Search via quantum walk. STOC 2007, pages 575-584.
6. A. Ambainis. Quantum walk algorithm for element distinctness. SIAM Journal on Computing 37 (2007).
7. M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching. Fortschritte der Physik 46 (1998).
8. Y. Fei. Unbounded-width CSPs are untestable in a sublinear number of queries. APPROX/RANDOM 2026, LIPIcs 392, pages 31:1-31:9.
9. Y. Fei, R. Rubinfeld. Testing bipartiteness in logarithmic rounds. SODA 2027, to appear. arXiv:2606.13583.
10. B. Aspvall, M. F. Plass, R. E. Tarjan. A linear-time algorithm for testing the truth of certain quantified Boolean formulas. Information Processing Letters 8(3):121-123, 1979.

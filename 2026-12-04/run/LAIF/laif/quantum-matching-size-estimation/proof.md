# Quantum query bounds for estimating maximum matching and minimum vertex cover

This file gives the statements and proofs of quantum query bounds for (2, εn)-approximation of the
maximum matching size and the minimum vertex cover size, in the adjacency matrix and the adjacency
list model. The classical algorithms of [1] are the starting point. Scripts with asserts are in
`sim/` (Section 7).

## 1. Models and definitions

Graphs are simple and undirected with vertex set V = [n], and n is known. μ(G) is the size of a
maximum matching, ν(G) the size of a minimum vertex cover, m the number of edges, d̄ = 2m/n the
average degree and Δ the maximum degree.

- **Matrix model.** The oracle is O_A |a, b, z⟩ = |a, b, z ⊕ A[a,b]⟩ for the adjacency matrix A.
- **List model.** The oracles are O_deg |v, z⟩ = |v, z ⊕ deg(v)⟩ and
  O_nbr |v, i, z⟩ = |v, i, z ⊕ nbr(v,i)⟩, where nbr(v,i) is the i-th entry of the adjacency list
  of v (and 0 if i > deg(v)). The order of each list is arbitrary.
- **Cost.** The cost is the number of oracle calls. Unitaries that do not depend on G, classical
  computation, random bits and workspace are free. Algorithms have error at most 1/3. All bounds
  in this file are query bounds; running time is not analysed.
- **(α, εn)-approximation** [1, Section 2]. For α ≥ 1 and 0 ≤ ε ≤ 1, estimates μ̃ and ν̃ are
  (α, εn)-approximations if μ(G)/α − εn ≤ μ̃ ≤ μ(G) and ν(G) ≤ ν̃ ≤ αν(G) + εn. A multiplicative
  α-approximation is the case ε = 0.

Õ(·) hides factors polylogarithmic in n/ε; the theorems give them explicitly.

| Problem, model | Previous best bound (classical [1]) | Quantum lower bound | Quantum upper bound |
|---|---|---|---|
| (2, εn), matrix | Õ(n/ε³) [1, Thm 1.4] | Ω(√(n/ε)) (Thm 1) | Õ(√(n d̄)/ε^{1.5} + √n/ε) expected, d̄ not given (Thm 6) |
| (2, εn), lists, given D ≥ d̄ | Õ((d̄+1)/ε²) [1, Thm 1.3], needs no D | Ω(√(D/ε)) for 1 ≤ D ≤ 3ε²n (Thm 2) | Õ((D+1)/ε^{1.5}) (Thm 4) |

To our knowledge no earlier quantum bounds for these estimation problems are known, so the previous
best bounds are the classical ones of [1]. In the list model every multiplicative approximation
needs Ω(√n) quantum queries (Theorem 3).

## 2. Tools

**Lemma A (unweighted adversary bound [3]).** Let X, Y ⊆ {0,1}^N, f = 0 on X and f = 1 on Y, and
R ⊆ X × Y such that every x ∈ X has at least m partners in R, every y ∈ Y has at least m'
partners, for every x and every position i at most l partners y have x_i ≠ y_i, and for every y
and every i at most l' partners x have x_i ≠ y_i. Then every bounded-error quantum query algorithm
for f makes Ω(√(m m'/(l l'))) queries.

**Lemma B (hidden ones).** Let Y ⊆ {0,1}^N be non-empty and κ > 0 such that every position i is 1
in at most κ|Y| strings of Y. Then distinguishing x = 0^N from x ∈ Y with bounded error needs
Ω(1/√κ) quantum queries, and Ω(1/κ) classical randomized queries.

*Proof.* Quantum: Lemma A with X = {0^N} and R = X × Y gives m = |Y|, m' = 1, l ≤ κ|Y| and l' = 1.
Classical: fix the random bits of an algorithm with t queries. On 0^N it queries fixed positions
i_1, …, i_t. For y uniform in Y it behaves as on 0^N unless y has a 1 at one of them, which has
probability at most tκ. Its output must differ on 0^N and on y with probability at least 1/3, so
tκ ≥ 1/3. ∎

**Lemma C (amplitude estimation [4, Theorem 12]).** Let 𝒜 be a unitary with
𝒜|0⟩ = √a |good⟩ + √(1−a) |bad⟩, where good and bad are marked by a flag qubit. For every integer
M ≥ 1 there is an algorithm with O(M) applications of 𝒜 and 𝒜⁻¹ that outputs ã with
|ã − a| ≤ 2π √(a(1−a))/M + π²/M² with probability at least 8/π². The median of O(log(1/δ))
independent runs has this accuracy with probability at least 1 − δ.

**Lemma D (first marked position).** Let b_1, …, b_N be bits, each computable with one query, let
j* = min{j : b_j = 1} (j* = none if there is no such j), and let δ ∈ (0, 1/2]. There is a quantum
algorithm that returns j* except with probability at most 2δ, whose returned index j always
satisfies b_j = 1, and that makes an expected O(√(j*) log(1/δ)) queries if j* exists, and at most
O(√N log(1/δ)) queries in every case.

*Proof.* For L = 1, 2, 4, … (the last value capped at N), run Grover search with an unknown number
of solutions [5] on the prefix b_1, …, b_L, ⌈log₂(1/δ)⌉ times with O(√L) queries each, and check
every candidate with one query. A checked candidate is never a false positive, so no stage with
L < j* finds one. At the first stage with a checked candidate, run quantum minimum finding [6] on
the prefix of length L for the smallest marked index, repeated O(log(1/δ)) times; return the
smallest checked marked output. If the stage L = N has no candidate, return none.

Error: the answer is wrong only if the stage L = N misses although j* exists (probability at most
δ), or the minimum finding fails (probability at most δ). Cost: let L₀ be the first stage with
L ≥ j*, so L₀ ≤ 2j*. The stages up to L₀ cost O(√L₀ log(1/δ)). Each later stage is reached only
if all stages before it missed, so stage 2^t L₀ is reached with probability at most δ^t ≤ 2^{−t}
and the expected extra cost is O(Σ_t 2^{−t} √(2^t L₀) log(1/δ)) = O(√L₀ log(1/δ)). The minimum
finding costs O(√L log(1/δ)) for the final L, with the same expectation. All stages together
cost at most O(√N log(1/δ)). ∎

**Lemma E (guessing with expected mistakes).** Let 𝒞 be a classical randomized algorithm with
query access to x ∈ {0,1}^M. Assume that for each value r of its random bits, 𝒞_r is a
deterministic decision tree in which every path, for every sequence of answers, has at most
T_max ≥ 1 queries. For x and r let T = T(x,r) be the number of queries of 𝒞_r on x and
G = G(x,r) the number of them answered 1, both counted with repetition. Then there is a quantum
query algorithm 𝒬 that draws r as 𝒞 does and, for every x and every r,

1. outputs 𝒞_r(x) except with probability at most (G+1)/(200(T_max+1)) ≤ 1/200, and
2. makes an expected O(√((T+1)(G+1)) · log(T_max+1)) queries.

Consequently, for every x, E[queries] = O(√(E[T+1] · E[G+1]) · log(T_max+1)), with the
expectations over r.

The idea of simulating a classical algorithm by searching for the first query whose answer
differs from a prediction is from [2]. Lemma E is the form needed here, with random T and G.

*Proof.* Put δ = 1/(400(T_max+1)) and fix r. From the current state of 𝒞_r compute, with no
queries, the positions q_1, q_2, …, q_N of the next queries of 𝒞_r under the assumption that all
answers are 0, up to the point where 𝒞_r would stop (N ≤ T_max). If N = 0, output the result of 𝒞_r. Otherwise apply
Lemma D with b_j = x_{q_j}. If it returns j, advance 𝒞_r by j steps with answers 0, …, 0, 1 and
repeat; if it returns none, advance 𝒞_r to its end with all answers 0. When 𝒞_r stops, output its result.

*Correctness.* If every call of Lemma D is correct, the simulation follows the true path of 𝒞_r on
x and outputs 𝒞_r(x). The true path is covered by at most G + 1 calls, and up to the first wrong
call the simulation is on the true path. Each call is wrong with probability at most 2δ given the
past, so some call is wrong with probability at most 2δ(G+1) = (G+1)/(200(T_max+1)).

*Cost.* For the i-th call let j*_i be the first position of a 1 in its sequence, or its length
N_i if there is none. By Lemma D its expected cost given the past is at most c √(j*_i) log(1/δ)
for an absolute constant c, so the expected total cost is at most c log(1/δ) · E[Σ_i √(j*_i)].

- If all calls are correct, the j*_i are the lengths of the segments of the true path between
  consecutive 1-answers and after the last one. There are at most G + 1 segments with total
  length T, so Σ_i √(j*_i) ≤ √((G+1)T) by the Cauchy-Schwarz inequality.
- On every run, a call that returns an index j_i has b_{j_i} = 1, hence j_i ≥ j*_i, and it
  advances 𝒞_r by j_i ≥ 1 steps. Since every path of 𝒞_r has at most T_max queries, these calls
  satisfy Σ_i j_i ≤ T_max and are at most T_max in number, so Σ_i √(j*_i) ≤ √(T_max · T_max) =
  T_max for them. A call that returns none is the last one and adds at most √T_max. So
  Σ_i √(j*_i) ≤ 2T_max on every run.

Hence E[Σ_i √(j*_i)] ≤ √((G+1)T) + 2T_max · 2δ(G+1). The second term, the expected cost after a
wrong call, is at most (G+1)/100, so it adds at most c (G+1) log(1/δ)/100 queries in expectation.
Since G ≤ T, (G+1)/100 ≤ √((T+1)(G+1)), and log(1/δ) = O(log(T_max+1)). This proves item 2.
The last claim follows from E_r[√((T+1)(G+1))] ≤ √(E[T+1] · E[G+1]) (Cauchy-Schwarz). ∎

*Remark.* 𝒬 carries out the classical computation of 𝒞_r along the simulated path, so its
running time is at least the number of steps of 𝒞. Lemma E reduces queries, not time.

**Lemma F (guessing within a fixed budget).** In the setting of Lemma E let δ ∈ (0, 1/2]. There
are an absolute constant c₂ and a quantum query algorithm 𝒬_δ such that, for every x and every r,
with probability at least 1 − 2δ(G+1) it outputs 𝒞_r(x), T and G and makes at most
c₂ √((T+1)(G+1)) log₂(2/δ) queries. For every budget B, 𝒬_δ stopped after B queries (output
"abort" if it has not finished) is a fixed sequence of B oracle calls and unitaries that do not
depend on x, applied to a register that holds r and a register prepared by a unitary that does not
depend on x; the probability of each output equals that of the randomized description.

*Proof.* Change Lemma D as follows. Grover search with an unknown number of solutions [5] on a
prefix of length L with a marked position, and minimum finding [6] on it, each succeed with
probability at least 1/2 when stopped after c√L queries, for an absolute constant c (by Markov's
inequality applied to their expected costs). Run each stopped version ⌈log₂(1/δ)⌉ times, check every candidate with one query, and
keep the smallest checked marked index. Minimum finding is applied to f(i) = i on marked positions
and f(i) = L + i on the others, so all values are distinct. A returned index is always marked, so the only failures
are a stage L ≥ j* without a candidate and a minimum finding without the minimum, each with
probability at most δ. Stage L now costs at most c'√L log₂(2/δ) queries in every case. Call the
call good if its stage L₀ (the first L ≥ j*) has a candidate and the minimum finding at L₀ returns
j*; this has probability at least 1 − 2δ given the past. A good call stops at L₀ ≤ 2j* and costs at
most c''√(j*) log₂(2/δ). If there is no marked position the call runs all stages up to N, costs
at most c''√N log₂(2/δ) and is correct.

Run the procedure of Lemma E with this version of Lemma D. If every call is good, the simulation
follows the true path, the calls are at most G + 1, and by the Cauchy-Schwarz bound of Lemma E the
cost is at most c'' log₂(2/δ) (√((G+1)T) + G + 1) ≤ c₂ √((T+1)(G+1)) log₂(2/δ), using G ≤ T. The
simulated path gives 𝒞_r(x), T and G. Some call is not good with probability at most 2δ(G+1).
The random choices of [5] and [6] are taken from a register prepared by a unitary that does not
depend on x, and all measurements are deferred, which gives the fixed sequence of the statement.
The constant c₂ is explicit from the constants of [5] and [6]. ∎

## 3. Lower bounds

### Theorem 1 (matrix model)

Let α ≥ 1 and 1/n ≤ ε ≤ 1/(4α). Every quantum algorithm that outputs, with probability at least
2/3, an (α, εn)-approximation of μ(G), or of ν(G), in the adjacency matrix model makes
Ω(√(n/(αε))) queries. This holds already for graphs of maximum degree 1.

*Proof.* The range of ε forces n ≥ 4. Let k = ⌊αεn⌋ + 1, so k ≤ n/4 + 1 ≤ n/2. Let X consist of
the empty graph and Y of all graphs that are a matching with exactly k edges. On the empty graph
μ̃ ≤ 0 and ν̃ ≤ εn. On G ∈ Y, μ = ν = k > αεn, so μ̃ ≥ k/α − εn > 0 and ν̃ ≥ k > εn. Hence the
algorithm distinguishes X from Y. The input is the string of N = C(n,2) bits A[a,b] with a < b,
and by symmetry under vertex permutations each pair is an edge in a k/N fraction of Y. Lemma B
with κ = k/N gives Ω(√(N/k)) = Ω(√(n/(αε))), since k ≤ 2αεn. ∎

By the classical part of Lemma B the same family needs Ω(n/(αε)) classical queries.

### Theorem 2 (list model, (α, εn))

Let α ≥ 1, let 1/√(3n) ≤ ε ≤ 1/(50α), and let D be an integer with 1 ≤ D ≤ 3ε²n. (The range of
ε is non-empty only for n ≥ 834.) Every quantum algorithm that outputs, with probability at least
2/3, an (α, εn)-approximation of μ(G), or of ν(G), in the adjacency list model makes
Ω(√(D/(αε))) queries. This holds already for n-vertex graphs with average degree in [D/2, D] and
one fixed degree sequence, so also for algorithms that are given D, d̄ and all degrees.

*Construction.* The range gives εn ≥ √(n/3) ≥ 16. Put q = ⌈εn⌉, k = ⌈5αεn⌉, P = ⌊n/4⌋ and
ρ = ⌊q/D⌋. The vertices are v_i and w_i for i ∈ {0, …, P−1}, hubs H₁ = {a_0, …, a_{q−1}} and
H₂ = {b_0, …, b_{q−1}}, and n − 2P − 2q isolated vertices. The parameter range gives:

- D ≤ 3ε²n ≤ 3εn/50 < q;
- k ≤ 5αεn + 1 ≤ n/10 + 1 ≤ P (as n ≥ 834);
- ρ ≥ q/D − 1 ≥ 1/(3ε) − 1 > 0 and qρ ≥ εn(1/(3ε) − 1) = n/3 − εn ≥ 0.31n ≥ P;
- 2P + 2q ≤ n/2 + 2εn + 2 ≤ n.

For i ∈ {0, …, P−1} write i = δ_i ρ + t_i with 0 ≤ t_i < ρ; then 0 ≤ δ_i < q since P ≤ qρ. For
j ∈ {0, …, D−1} put h₁(i,j) = t_i D + j, which is less than ρD ≤ q, and
h₂(i,j) = (h₁(i,j) + δ_i) mod q. For x ∈ {0,1}^{P×D} with at most one 1 per row define G_x by its
adjacency lists:

- list of v_i, slot j: a_{h₁(i,j)} if x_{ij} = 0, and w_i if x_{ij} = 1;
- list of w_i, slot j: b_{h₂(i,j)} if x_{ij} = 0, and v_i if x_{ij} = 1;
- list of a_h: one slot for every (i,j) with h₁(i,j) = h, in a fixed order, holding v_i if
  x_{ij} = 0 and b_{h₂(i,j)} if x_{ij} = 1;
- list of b_h: one slot for every (i,j) with h₂(i,j) = h, holding w_i if x_{ij} = 0 and
  a_{h₁(i,j)} if x_{ij} = 1.

So G_0 has the edges v_i a_{h₁(i,j)} and w_i b_{h₂(i,j)}, and each 1 in x replaces the edges
v_i a, w_i b by v_i w_i and a b, which keeps all degrees.

1. *Simple and consistent.* For fixed i the D values h₁(i,·) are distinct, and so are the values
   h₂(i,·), so G_0 is simple. The map (i,j) ↦ (h₁(i,j), h₂(i,j)) is injective: h₂ − h₁ mod q
   determines δ_i, and h₁ determines t_i and j. So different switched positions create different
   hub edges, and with at most one 1 per row the edge v_i w_i is created at most once. Every edge
   appears in the lists of both endpoints.
2. *Fixed degrees.* Every slot exists for every x.
3. *One bit per query.* Every list entry depends on exactly one bit x_{ij}, determined by the
   vertex and the slot, and degree answers are constants. A quantum algorithm with Q graph
   queries therefore gives one with 2Q queries to x (compute the bit, answer, uncompute).
4. *Matching sizes.* H₁ ∪ H₂ covers every edge of G_0, so μ(G_0) ≤ ν(G_0) ≤ 2q. If x has ones in
   exactly k rows, the k edges v_i w_i form a matching, so ν(G_x) ≥ μ(G_x) ≥ k.
5. *Average degree.* m = 2PD, so d̄ = 4PD/n ∈ [D/2, D], as n/8 ≤ P ≤ n/4.

*Lower bound.* Let Y be the set of x with exactly k non-zero rows, each with exactly one 1. On
G_0, μ̃ ≤ 2q ≤ 2εn + 2 and ν̃ ≤ 2αq + εn ≤ 3αεn + 2α. For x ∈ Y, μ̃ ≥ k/α − εn ≥ 4εn > 2εn + 2
and ν̃ ≥ k ≥ 5αεn > 3αεn + 2α, both because εn > 1. So the algorithm distinguishes x = 0 from
x ∈ Y. By symmetry each position (i,j) is 1 in a k/(PD) fraction of Y, and Lemma B gives
Ω(√(PD/k)) = Ω(√(D/(αε))) queries to x, hence the same order of graph queries by item 3. ∎

*Remarks.* For D > 3ε²n the instances with D₀ = ⌊3ε²n⌋ ≥ 1 have average degree at most D, so
every algorithm for graphs with d̄ ≤ D needs Ω(√(εn/α)) queries. For D = 1 the bound is
Ω(1/√(αε)). By the classical part of Lemma B the same instances need Ω(D/(αε)) classical queries.

### Theorem 3 (list model, multiplicative)

For every α ≥ 1 and n ≥ 2, every quantum algorithm that outputs, with probability at least 2/3, a
multiplicative α-approximation of μ(G), or of ν(G), in the adjacency list model makes Ω(√n)
queries.

*Proof.* Let n' = ⌊n/2⌋, z ∈ {0,1}^{n'}, and let G_z have the edge {2i−1, 2i} if and only if
z_i = 1 (vertex n is isolated when n is odd). Every degree or neighbour answer depends on one bit
of z. For z = 0 the output must be 0; for |z| = 1, μ = ν = 1, so μ̃ ≥ 1/α > 0 and ν̃ ≥ 1.
Lemma B with κ = 1/n' gives Ω(√n'). ∎

## 4. What is used from [1]

GMM(G, π) is the greedy maximal matching for the edge order π. The vertex oracle VO(v, π) and the
edge oracle EO(e, u, π), with caching, are [1, Algorithms 1, 2], and VO(v, π) is TRUE if and only
if v is matched in GMM(G, π) [1, Observation 3.4]. Q(e, v, π) is the number of calls of
EO(e, ·, π) during VO(v, π), counted with repetition, Q(e, π) = Σ_{v ∈ V} Q(e, v, π), and the
number of edge-oracle calls of VO(v, π) is T(v, π) = Σ_e Q(e, v, π) [1, Observation 3.6].

- **(P1) [1, Lemma 3.8].** There is an absolute constant c₁ such that for every simple graph on
  N ≥ 2 vertices and every edge e, E_π[Q(e, π)] ≤ c₁ ln N, for π uniform. The value of c₁ is not
  given numerically in [1]; the algorithms of Theorem 4 and of the variant of Theorem 5 with a given
  D use it as a fixed parameter, as does Theorem 6, and their correctness requires it to be at least
  the constant of [1, Lemma 3.8]. The main form of Theorem 5 does not use c₁.
- **(P2) [1, Appendix A, Algorithms 6 to 8].** The local implementation 𝒪(v, r) of VO with random
  bits r. Every edge gets a rank in [0,1). With a power of two Δ' ≥ Δ the levels are
  I_0 = [0, 1/Δ') and I_k = [2^{k−1}/Δ', 2^k/Δ') for 1 ≤ k ≤ log₂Δ', and s_k is the left end of
  I_k. Each vertex u keeps a level counter k(u), and the invariant is that once k(u) = k, all
  edges of u with rank below s_k are exposed at u. The procedure lowest(u, i) returns the i-th
  lowest-rank neighbour of u, or ∅ if i > deg(u), and calls expose_next(u) while fewer than i edges of u with rank below
  s_{k(u)} are known. The call expose_next(u) at level k = k(u) includes each slot of the list of
  u independently with probability p_k = |I_k|/(1 − s_k), queries the sampled slots, gives each
  newly found edge a uniform rank in I_k (unless the other endpoint already knows the edge is
  outside I_k), and raises k(u) by one. [1] samples the set of slots by drawing its size first;
  this has the same distribution. The ranks produced are independent and uniform in [0,1), and
  the edge-oracle calls made are exactly those of [1, Algorithms 1, 2] for the order π = π(r, v)
  of the ranks. None of this depends on which power of two Δ' ≥ Δ is used; we take
  Δ' = 2^{⌈log₂ N⌉} on an N-vertex graph, so Δ is not needed. The answer of 𝒪(v, r) is exact for
  π(r, v) for every r.
- **(P3) [1, Section 5].** The graph H: vertex copies V₁ = {x₁} and V₂ = {x₂} of V, and
  s = ⌈10n/ε⌉ pendant vertices attached to each x₂. Slot i ≤ n of x₁ holds i₁ if A[x,i] = 1 and i₂
  otherwise; slot i ≤ n of x₂ holds i₂ if A[x,i] = 1 and i₁ otherwise; the last s slots of x₂
  hold its pendant vertices. Degrees in H are n, n + s and 1 and do not depend on G, and every
  list query to H costs at most one matrix query to G [1, Observation 5.1]. H is simple and has
  N_H = 2n + ns vertices.
- **(P4) [1, Algorithm 5 and Lemma 5.4].** For ε ≥ 1/n: sample k = ⌈384 ln n/ε²⌉ start vertices
  uniformly from V₁ (with fresh random bits for each run), run 𝒪 on H from each, let f be the
  fraction matched to a vertex of V₁, and output μ̃ = fn/2 − εn/2 and ν̃ = fn + εn/2. With
  probability at least 1 − 2n⁻⁴ these are (2, εn)-approximations of μ(G) and ν(G). The concentration
  step fn ∈ 2E|M₁| ± εn/4 also follows from Hoeffding's inequality, for every value of E|M₁|.

**(P5) Maximal matchings.** Every maximal matching M has μ/2 ≤ |M| ≤ μ and ν ≤ 2|M| ≤ 2ν (its
vertices cover all edges, and every cover vertex covers at most one edge of M). For each fixed v
the order π(r, v) is uniform, so p := Pr_{v,r}[𝒪(v, r) = matched], with v uniform in V, equals
E_π[2|GMM(G, π)|]/n, and μ/2 ≤ pn/2 ≤ μ and ν ≤ pn ≤ 2ν. For a fixed r the order π(r, v) may
depend on v, so the identity holds only on average over r; the quantum algorithm of Theorem 4
therefore keeps r in superposition.

For a run of 𝒪 from a start vertex v on a graph F with N ≥ 2 vertices, let N_u be the number of
slot queries at u (queries of slots in the list of u), and let j_u be the largest i for which
lowest(u, i) is called (j_u = 0 if none). We use two facts about these counts.

**Lemma 4.1 (deterministic bound).** expose_next(u) runs at most once per level, so on every run
N_u ≤ deg_F(u) · (log₂ N + 2).

*Proof.* There are at most log₂Δ' + 1 ≤ log₂ N + 2 levels, and each call samples at most deg_F(u)
slots. ∎

**Lemma 4.2 (slot queries in expectation).** For every vertex u,

1. j_u ≤ 1[u = v] + Σ_{e ∋ u} Q(e, v, π);
2. E[N_u] ≤ (9 + 128 ln N) · E[j_u] + 64 (log₂ N + 2) ln N / N²;
3. for every set Z of slots of u, the expected number of queries at u to slots in Z is
   (|Z|/deg_F(u)) · E[N_u].

Consequently, if v is uniform in a set W of vertices,
E[N_u] ≤ (9 + 128 ln N)(1[u ∈ W] + c₁ deg_F(u) ln N)/|W| + 64 (log₂ N + 2) ln N / N².

*Proof.* (1) lowest(u, ·) is called only by VO(u), when u = v, and by EO(e, u) for edges e ∋ u. A
call EO(e, u) that reaches lowest(u, j) has made j − 1 calls EO(f, ·) on other edges f ∋ u, and
is itself a call on the edge e ∋ u, so j is at most the number of edges at u on which EO is
called. VO(v) that reaches lowest(v, j) has called EO on j − 1 edges at v. Hence
j_u ≤ 1[u = v] + Σ_{e ∋ u} Q(e, v, π).

(3) and the identity used in (2). The slots of level k are sampled when the level is exposed,
independently of the past, each with probability p_k. So the expected number of queries at u to
slots in Z is Σ_k Pr[level k exposed at u] · p_k |Z|, and E[N_u] = E[N̄_u] with
N̄_u := Σ_{k exposed at u} p_k deg_F(u). This gives (3).

(2) Write d = deg_F(u), μ_k = d s_k for k ≥ 1, and D_k for the number of edges of u with rank
below s_k; here the ranks are those of the completed process, in which every vertex continues to expose
  its slots after the run, so that all ranks are defined; they are independent and uniform (P2), and
  D_k is binomial with mean μ_k. The argument below uses only the law of each D_k and a sum over all
  levels, never a conditioning on K. We
have p_0 d = d/Δ' ≤ 1, and for k ≥ 1, s_k ≤ 1/2 and |I_k| = s_k, so p_k d ≤ 2μ_k. Let K be the
number of levels exposed at u. If K ≥ 1 then j_u ≥ 1. If K ≥ 2, level K − 1 ≥ 1 was exposed by a
call lowest(u, i) with i ≤ j_u while only D_{K−1} edges below s_{K−1} were known, so
D_{K−1} < j_u. Since μ_k doubles with k,

N̄_u ≤ 1[j_u ≥ 1] (1 + Σ_{k=1}^{K−1} 2μ_k) ≤ 1[j_u ≥ 1] (1 + 4μ_{K−1} 1[K ≥ 2]).

Let K ≥ 2. If D_{K−1} ≥ μ_{K−1}/2 then μ_{K−1} ≤ 2D_{K−1} < 2j_u. Otherwise μ_{K−1} ≤ Y_u, where
Y_u := Σ_{k ≥ 1} μ_k 1[D_k < μ_k/2]. Split Y_u into the levels with μ_k < 16 ln N, which
contribute less than 32 ln N in total (the μ_k double), and the rest, Z_u. By the Chernoff bound
Pr[D_k < μ_k/2] ≤ e^{−μ_k/8}, and μ e^{−μ/8} is decreasing for μ ≥ 8, so
E[Z_u] ≤ (log₂ N + 2) · 16 ln N · N^{−2}. Hence

N̄_u ≤ 1[j_u ≥ 1](1 + 8j_u + 128 ln N) + 4Z_u ≤ (9 + 128 ln N) j_u + 4Z_u,

and taking expectations gives (2).

For the consequence, average (1) over v ∈ W: E[1[u = v]] ≤ 1[u ∈ W]/|W|, and since Q ≥ 0,
Σ_{v ∈ W} E_π Q(e, v, π) ≤ E_π Q(e, π) ≤ c₁ ln N by (P1); each run from v has the distribution of
VO(v, π) with π uniform (P2). ∎

## 5. Upper bound in the list model

### Theorem 4

Let n ≥ 2 be known, ε ∈ (0, 1), and let a number D ≥ d̄ be given. In the adjacency list model
there is a quantum algorithm that outputs, with probability at least 2/3, a (2, εn)-approximation
of μ(G) and of ν(G), and makes O((D+1) · ε^{−1.5} · log²n · log²(n/ε)) queries on every graph.

*Expected query count of the oracle.* Run 𝒪 on G (Δ' = 2^{⌈log₂ n⌉}) from v uniform in V, and
let T_q be its number of list queries. It queries deg(u) once for each vertex u it touches
(j_u ≥ 1), so T_q ≤ Σ_u (N_u + j_u). Lemma 4.2 with W = V and Σ_u deg(u) = 2m = n d̄ gives

E[T_q] ≤ (10 + 128 ln n)(1 + c₁ d̄ ln n) + 64 (log₂ n + 2) ln n / n ≤ τ,

where τ := (10 + 128 ln n)(1 + c₁ D' ln n) + 64 (log₂ n + 2) ln n / n and D' = min(D, n).

*Finite random bits.* Let b = ⌈log₂(2^{17} n³/ε)⌉ and let 𝒪_b be 𝒪 with three changes: each
slot coin of probability p is replaced by a coin of probability ⌊2^b p⌋/2^b, made from b random
bits; each rank drawn uniformly from I_k is replaced by a uniform point of 2^{−b}ℤ ∩ I_k (the ends
of I_k lie on this grid, since 2^b ≥ Δ'); equal ranks are ordered by a fixed rule. A run of 𝒪_b
uses at most 2n³b random bits, so its random bits r fit in a finite register. Couple 𝒪_b with 𝒪
through the same uniform reals: the coin [U < p] becomes [⌊2^b U⌋ < ⌊2^b p⌋], and a rank σ
becomes ⌊2^b σ⌋/2^b. The two runs coincide unless some coin differs (probability 2^{−b} per coin,
at most n(n−1)(log₂ n + 2) ≤ n³ coins) or two edges at a common vertex get equal truncated ranks
(probability 2^{−b} per pair, at most n³/2 pairs). So they differ with probability at most
γ := 2n³ 2^{−b} ≤ ε/2^{16}.

*Algorithm.* Put J := ⌈log₂(8τ/ε)⌉ and η := ε/(16(J+1)). For j = 0, …, J let 𝒜_j be the unitary
that prepares the uniform superposition over (v, r), runs 𝒪_b(v, r) reversibly for at most 2^j
list queries, and sets the flag if and only if the run finished, answered matched, and used more
than 2^{j−1} queries (for j = 0: at most one query). A classical run with at most 2^j adaptive
queries of two types becomes a circuit with 2^j query slots, each made of one degree and one
neighbour query (the unused one on a fixed dummy input), so 𝒜_j makes at most 2^{j+1} queries.
Let p'_j be the flag probability of 𝒜_j. Estimate p'_j by Lemma C with

M_j := ⌈4π √(min(1, τ 2^{1−j} + γ))/η⌉ + ⌈π √(2/η)⌉

and failure probability 1/(10(J+1)), giving p̃_j. Output p̂ = Σ_j p̃_j,
μ̃ := max(0, n(p̂ − ε/8)/2) and ν̃ := n(p̂ + 3ε/8).

*Correctness.* Let p_j be the flag probability for 𝒪 instead of 𝒪_b. The flag events for
different j are disjoint and together form the event that the run finishes within 2^J queries and
answers matched. Hence Σ_j p_j = p − p_tail with 0 ≤ p_tail ≤ Pr[T_q > 2^J] ≤ τ/2^J ≤ ε/8
(Markov), and |Σ_j p'_j − Σ_j p_j| ≤ γ by the coupling. For j ≥ 1,
p'_j ≤ Pr[T_q > 2^{j−1}] + γ ≤ τ 2^{1−j} + γ. With this bound on a = p'_j, the choice of M_j makes
both error terms of Lemma C at most η/2, so with probability at least 0.9 all estimates satisfy
|p̃_j − p'_j| ≤ η, and then |p̂ − Σ_j p'_j| ≤ (J+1)η = ε/16. Together,
p − ε/8 − γ − ε/16 ≤ p̂ ≤ p + γ + ε/16, so p − ε/4 ≤ p̂ ≤ p + ε/8 as γ ≤ ε/2^{16}. With (P5):

- μ̃ ≤ pn/2 ≤ μ, and μ̃ ≥ n(p − 3ε/8)/2 = pn/2 − 3εn/16 ≥ μ/2 − εn;
- ν̃ ≥ n(p + ε/8) ≥ ν, and ν̃ ≤ n(p + ε/2) ≤ 2ν + εn/2.

*Cost.* Stage j costs O(2^{j+1} · M_j · log(J+1)) queries. Using √(x + y) ≤ √x + √y,
2^J < 16τ/ε and √γ ≤ √ε/256,

Σ_j 2^j M_j = O(Σ_j 2^j (√(τ 2^{1−j}) + √γ)/η + 2^J (1/√η + 1))
= O(√(τ 2^J)/η + 2^J √γ/η + 2^J/√η) = O(τ (J+1)/ε^{1.5}).

Since τ = O((D'+1) log²n) and J + 1 = O(log(n/ε)), the total is
O((D+1) ε^{−1.5} log²n log(n/ε) log log(n/ε)), which is within the stated bound. ∎

*Remarks.* (a) Amplitude estimation of p with a single truncation at τ/ε needs Õ(τ/ε²) queries,
the order of the classical bound. The gain comes from the strata: long runs are rare
(p'_j ≤ τ 2^{1−j} + γ), so their probabilities need few amplitude estimation steps.
(b) D enters only through τ. Against Theorem 2, the bounds are Ω(√(D/ε)) and Õ((D+1)/ε^{1.5}).

## 6. Upper bound in the matrix model

### Theorem 5

Let n ≥ 2 and ε ∈ [1/n, 1). In the adjacency matrix model there is a quantum algorithm that
outputs, with probability at least 2/3, a (2, εn)-approximation of μ(G) and of ν(G), and makes an
expected O((√(n d̄)/ε² + √n/ε) · log⁴(n/ε)) queries on every graph G, where d̄ is the average
degree of G. The algorithm is not given d̄. If a number D ≥ d̄ is given, it can be stopped after a
fixed number of O((√(nD)/ε² + √n/ε) · log⁴(n/ε)) queries, with success probability still at least
2/3.

For d̄ = O(1) the bound is Õ(√n/ε²), and for d̄ = O(ε²) it is Õ(√n/ε). Theorem 1 gives Ω(√(n/ε)), so
the dependence on n is tight up to logarithmic factors. For every graph the bound is at most
Õ(n/ε²).

*The classical algorithm 𝒞.* 𝒞 is the algorithm of (P4), with 𝒪 run on H with Δ' = 2^{⌈log₂ N_H⌉},
seen as an algorithm with binary queries to A through (P3); degree queries to H are free, and
slots of pendant vertices cost no query. 𝒞 stores every answer, reads A[x,i] and A[i,x] as the
same entry, uses A[x,x] = 0 without a query, and so queries each entry at most once. This only
removes queries. Every sequence of answers is then produced by some graph (set the entries not
queried to 0), so every path of the decision tree of 𝒞 is a run on a graph. Only the n slots
i ≤ n of a vertex in V₁ ∪ V₂ cost a matrix query, and expose_next runs at most once per level
(Lemma 4.1), so every run of 𝒪 makes at most 2n²(log₂ N_H + 2) matrix queries. Hence every path
of 𝒞 has at most T_max := k · 2n²(log₂ N_H + 2) queries, and log T_max = O(log(n/ε)).

*Algorithm.* Apply Lemma E to 𝒞 with x = A.

*Correctness.* By Lemma E the output equals that of 𝒞, for the same random bits, except with
probability at most 1/200. By (P4), 𝒞 is correct except with probability 2n⁻⁴ ≤ 1/8. The total
error is below 1/3.

*Cost.* Let T and G be the numbers of matrix queries of 𝒞 and of those answered 1; storing
answers only lowers both, so Lemma 5.1 bounds them. By Lemma E the
expected cost is O(√(E[T+1] · E[G+1]) · log(n/ε)). By Lemma 5.1 below and linearity over the k
runs, E[T] = O(k n log²(n/ε)) and E[G] = O(k d̄ log²(n/ε)), with k = O(log n/ε²). So the cost is

O(log(n/ε) · √((n log³(n/ε)/ε²) · (d̄ log³(n/ε)/ε² + 1))) = O((√(n d̄)/ε² + √n/ε) · log⁴(n/ε)).

*Given D ≥ d̄.* Stop the algorithm after ten times its expected-cost bound with d̄ replaced by D.
By Markov's inequality this adds at most 1/10 to the error, which stays below 1/3. In the same way
an algorithm with expected cost Q and error at most 1/5 becomes one with at most 10Q queries and
error below 1/3, so the lower bounds of Theorems 1 to 3 also hold for expected query counts. ∎

**Lemma 5.1.** Consider one run of 𝒪 on H from a start vertex v uniform in V₁, with its own random
bits. Let T_run be its number of matrix queries and G_run the number of them answered 1. With
L := 9 + 128 ln N_H and t := 64 (log₂ N_H + 2) ln N_H / N_H²,

E[T_run] ≤ L (1 + 2c₁ n ln N_H) + 2nt = O(n log²(n/ε)),
E[G_run] ≤ d̄ (L/n + 2L c₁ ln N_H + 2t) = O(d̄ log²(n/ε)).

*Proof.* All matrix queries are slot queries at vertices u ∈ V₁ ∪ V₂. Lemma 4.2 with F = H,
N = N_H and W = V₁ gives, for every u,

E[N_u] ≤ L (1[u ∈ V₁] + c₁ deg_H(u) ln N_H)/n + t.

For u = x₁ every slot costs a matrix query, and exactly deg_G(x) of its n slots are answered 1.
For u = x₂ only the n slots i ≤ n cost a matrix query, and exactly deg_G(x) of them are answered 1;
the s pendant slots cost nothing. By Lemma 4.2(3),

- E[matrix queries at x₁] = E[N_{x₁}] and E[1-answers at x₁] = (deg_G(x)/n) · E[N_{x₁}];
- E[matrix queries at x₂] = (n/(n+s)) · E[N_{x₂}] and E[1-answers at x₂] =
  (deg_G(x)/(n+s)) · E[N_{x₂}].

With deg_H(x₁) = n and deg_H(x₂) = n + s, each x contributes at most L/n + 2Lc₁ ln N_H + 2t to
E[T_run], and deg_G(x) · (L/n² + 2Lc₁ ln N_H/n + 2t/n) to E[G_run]. Summing over x ∈ V and using
Σ_x deg_G(x) = n d̄ gives the bounds. Finally N_H = 2n + n⌈10n/ε⌉ ≤ 13n²/ε, so
ln N_H = O(log(n/ε)). ∎

**Remark (classical queries).** Lemma 5.1 is a statement about the classical algorithm 𝒞. With
k = O(log n/ε²) runs it gives a classical algorithm with an expected O(n log³(n/ε)/ε²) matrix queries
for a (2, εn)-approximation, compared with Õ(n/ε³) in [1, Theorem 1.4]. This concerns queries only:
the pendant slots of H cost no queries but do cost time. The quantum gain of Theorem 5 over this
classical bound is the factor √(d̄/n) for d̄ ≥ ε², up to logarithmic factors.

*Remark.* Theorem 5 is a query bound. The algorithm carries out the classical computation of 𝒞
along the simulated path (remark after Lemma E), so it does not reduce the running time.

### Theorem 6

Let n ≥ 2 and ε ∈ [1/n, 1). In the adjacency matrix model there is a quantum algorithm that
outputs, with probability at least 2/3, a (2, εn)-approximation of μ(G) and of ν(G), and makes an
expected

O((√(n d̄)/ε^{1.5} + √n/ε) · log⁵(n/ε) · log log(n/ε))

queries on every graph G. The algorithm is not given d̄; like Theorem 4, it uses the constant c₁
of (P1) as a fixed parameter. If a number D ≥ d̄ is given, the same bound with max(D, ε) in place
of d̄ holds for every run.

For d̄ ≥ ε the term √(n d̄)/ε² of Theorem 5 becomes √(n d̄)/ε^{1.5}. For d̄ = O(ε) it is
Õ(√n/ε), against Ω(√(n/ε)) from Theorem 1.

*The classical run.* Let H, N_H, L, t and c₁ be as in Lemma 5.1, and put

τ₁ := L (1 + 2c₁ n ln N_H) + 2nt,  g := L/n + 2L c₁ ln N_H + 2t,  τ := ⌈64(τ₁ + 1)/ε⌉.

Let 𝒪_b be 𝒪 on H with finite random bits as in the proof of Theorem 4, now with
b = ⌈log₂(2^{17} N_H⁶/ε)⌉, so that the coupled runs of 𝒪 and 𝒪_b differ with probability at most
γ := 2N_H³ 2^{−b} ≤ ε/(2^{16} N_H³). Let 𝒞 be the classical algorithm that draws v uniform in V₁ and
random bits r, runs 𝒪_b(v, r) on H with matrix queries as in Theorem 5, stops with output "cut"
after τ matrix queries if the run has not finished, and otherwise outputs whether v is matched to a
vertex of V₁. Every path of 𝒞 has at most τ queries. Let T and G be its numbers of matrix queries
and of those answered 1, and s := (T+1)(G+1).

Every run of 𝒪 makes at most T_max := 2n²(log₂ N_H + 2) matrix queries (proof of Theorem 5), and
γ T_max ≤ ε/2^{16}. By Lemma 5.1 and the coupling, E[T] ≤ τ₁ + 1 and E[G] ≤ d̄ g + ε/2^{16}. Hence
Pr[cut] ≤ (τ₁ + 1)/τ ≤ ε/64 by Markov's inequality, and since T ≤ τ,

E[s] ≤ E[T + 1] + (τ + 1) E[G] ≤ σ(d̄),  where σ(D) := τ₁ + 2 + (τ + 1)(D g + ε/2^{16}).

*Target.* Let p₁ be the probability that 𝒪(v, r), with v uniform in V₁, answers matched to a vertex
of V₁. As in (P5), for each fixed v the order π(r, v) is uniform, so p₁ n = 2 E_π|M₁|, where M₁ is
the set of edges of GMM(H, π) inside V₁. The proof of [1, Lemma 5.4] derives the
(2, εn)-guarantee of the outputs of (P4) from the single fact |fn − 2E|M₁|| ≤ εn/4 (see (P4)), so
any p̂ with |p̂ − p₁| ≤ ε/4 gives (2, εn)-approximations μ̃ := p̂n/2 − εn/2 and ν̃ := p̂n + εn/2.

*Step 1: a bound D̃.* Let N := n(n−1)/2, a := m/N and m₀ := εn/2. Estimate a by Lemma C, with 𝒜 a
uniform superposition over the pairs {u, w} followed by one query, M := ⌈8π √(N/m₀)⌉, and the
median of O(log(n/ε)) runs, so that the accuracy of Lemma C holds except with probability
δ₀ ≤ ε/n². If a ≥ m₀/N, the error is at most 2π√a/M + π²/M² ≤ a/4 + a/64 < a/2; otherwise it is
below m₀/(2N). Put D̃ := (2N/n) · max(2ã, 2m₀/N), with ã clipped to [0, 1] (which keeps the accuracy, as
a ∈ [0, 1]). Since d̄ = 2Na/n, in both cases
d̄ ≤ D̃ ≤ 3 max(d̄, ε). This step costs O(√(n/ε) log(n/ε)) queries. If D ≥ d̄ is given, put
D̃ := max(D, ε) instead.

*Step 2: strata.* Put σ̄ := σ(D̃), J := ⌈log₄(64σ̄/ε)⌉, η := ε/(64(J+1)) and
δ := ε/(2^{12}(J+1)(τ+1)). For j = 0, …, J let E_j be the event that 𝒞 does not cut, answers
matched to V₁, and has s ∈ (4^{j−1}, 4^j]. These events are disjoint. If D̃ ≥ d̄, then
Pr[no cut, s > 4^J] ≤ σ(d̄)/4^J ≤ ε/64, so Σ_j Pr[E_j] = p_b − p_tail with
0 ≤ p_tail ≤ Pr[cut] + ε/64 ≤ ε/32, where p_b is the probability that 𝒪_b(v, r), not stopped,
answers matched to V₁; and |p_b − p₁| ≤ γ.

Let 𝒜_j prepare the uniform superposition over v ∈ V₁ and r, run 𝒬_δ of Lemma F on 𝒞_{v,r} stopped
after B_j := ⌈c₂ 2^j log₂(2/δ)⌉ queries, and set the flag if and only if 𝒬_δ has finished, reports
no cut and matched to V₁, and reports T and G with (T+1)(G+1) ∈ (4^{j−1}, 4^j]. Fix (v, r). On
the event of Lemma F, which has probability at least 1 − 2δ(τ+1), the reported values are the
true ones, and if E_j holds the cost is at most c₂ 2^j log₂(2/δ) ≤ B_j. So the flag is set exactly
when E_j holds, and the flag probability p'_j of 𝒜_j satisfies |p'_j − Pr[E_j]| ≤ γ₂ := 2δ(τ+1)
≤ ε/(2^{11}(J+1)). For j ≥ 1, p'_j ≤ Pr[no cut, s > 4^{j−1}] + γ₂ ≤ σ̄ 4^{1−j} + γ₂.

Estimate p'_j by Lemma C with

M_j := ⌈4π √(min(1, σ̄ 4^{1−j} + γ₂))/η⌉ + ⌈π √(2/η)⌉

and failure probability 1/(20(J+1)) (median of O(log(J+1)) runs), giving p̃_j. Both error terms of
Lemma C are then at most η/2, so with probability at least 19/20 all estimates satisfy
|p̃_j − p'_j| ≤ η. Output μ̃ and ν̃ as above with p̂ := Σ_j p̃_j.

*Correctness.* On the events of Step 1 and Step 2,
|p̂ − p₁| ≤ (J+1)η + (J+1)γ₂ + p_tail + γ ≤ ε/64 + ε/2^{11} + ε/32 + ε/2^{16} < ε/16 ≤ ε/4. The
error probability is at most δ₀ + 1/20 < 1/3.

*Cost.* Each application of 𝒜_j or 𝒜_j⁻¹ makes at most B_j queries, so Step 2 costs
O(log₂(2/δ) log(J+1) Σ_j 2^j M_j) queries. With √(x + y) ≤ √x + √y, 2^J ≤ 16 √(σ̄/ε) and
√γ₂ ≤ √η,

Σ_j 2^j M_j = O(Σ_j 2^j (√(σ̄ 4^{1−j}) + √γ₂)/η + 2^J (1/√η + 1)) = O((J+1)² √σ̄/ε).

Here τ₁ = O(n log²(n/ε)), g = O(log²(n/ε)), τ = O(n log²(n/ε)/ε), J and log₂(2/δ) are
O(log(n/ε)), and σ̄ = O(n log²(n/ε) + n D̃ log⁴(n/ε)/ε). With D̃ ≤ 3 max(d̄, ε),
√σ̄/ε = O((√n/ε + √(n d̄)/ε^{1.5}) log²(n/ε)), and Step 2 costs
O((√(n d̄)/ε^{1.5} + √n/ε) log⁵(n/ε) log log(n/ε)). Step 1 costs O(√(n/ε) log(n/ε)), which is
within this bound. If Step 1 fails (probability at most δ₀ ≤ ε/n²), then D̃ ≤ 2n and Step 2 costs
O((n/ε^{1.5}) log⁵(n/ε) log log(n/ε)); weighted by δ₀ ≤ ε/n² this is O(log⁵(n/ε) log log(n/ε)). With D given, Step 1 is skipped and D̃ = max(D, ε). ∎

*Remark.* The strata play the same role as in Theorem 4: runs with large s are rare, so their
probabilities need few amplitude estimation steps. The truncation at τ queries is what makes
E[s] of order n(d̄ + ε)/ε, since the product (T+1)(G+1) is bounded by the product of a bounded and
an integrable factor.

## 7. Numerical checks

The scripts run in about a second each on one core, with `python -I <script>` from `sim/`.

- `sim/matching_test.py`. (A) The local oracle on H agrees with the global greedy matching for the
  same ranks, after all ranks are exposed, on random graphs with n = 14. Per start vertex
  (150 starts, fresh random bits): (n, d̄, ε) = (60, 2, 0.5): mean T = 109.6, mean G = 3.67;
  (60, 20, 0.5): 70.4 and 23.14; (120, 2, 0.5): 213.4 and 3.49; (60, 2, 0.1): 115.7 and 3.65.
  It asserts mean G ≤ 4(d̄+1) log₂ n and mean T ≤ 4n log₂ n. (B) The construction of Theorem 2:
  simple graph, symmetric lists, degrees independent of x, four changed entries per 1 of x, k
  matching edges, and H₁ ∪ H₂ covering G_0. (C) The segment inequality of Lemma E,
  Σ √(segment length) ≤ √(T(G+1)), on 2000 random bit strings.
- `sim/per_start_T.py`. Random graphs with d̄ = 4, 200 starts each, ε from 0.5 down to 0.02: the
  mean of T/n stays in [1.40, 2.07] for n = 40 and n = 80, while n/ε grows 25-fold.
- `sim/per_start_G.py`. Ten graph families on n = 48 vertices (empty, perfect matching, cliques
  with isolated vertices, stars, K_{3,45}, K_{24,24}, a clique with pendant vertices, the complete
  graph), ε ∈ {0.5, 0.2}, every start vertex in V₁ with four seeds: mean G/(d̄+1) ≤ 1.36 and
  max_u n E[N_u]/deg_H(u) ≤ 2.93, with the segment inequality of Lemma E asserted on every run.

These scripts check the oracle and the query counts on small instances; they do not test the
estimators.

## References

[1] S. Behnezhad. Time-optimal sublinear algorithms for matching and vertex cover.
arXiv:2106.02942.

[2] C. Y.-Y. Lin, H.-H. Lin. arXiv:1410.0932.

[3] A. Ambainis. Quantum lower bounds by quantum arguments. J. Comput. Syst. Sci. 64 (2002).

[4] G. Brassard, P. Høyer, M. Mosca, A. Tapp. Quantum amplitude amplification and estimation.
arXiv:quant-ph/0005055.

[5] M. Boyer, G. Brassard, P. Høyer, A. Tapp. Tight bounds on quantum searching.
arXiv:quant-ph/9605034.

[6] C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014.

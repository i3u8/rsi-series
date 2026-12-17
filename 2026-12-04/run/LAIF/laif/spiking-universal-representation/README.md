# Spike-train functions with Markovian memory: square-root many neurons

1 December 2026

A feedforward spiking network represents every Boolean function with at most r ones on n inputs
with O(√r + n log(2r)) neurons and O(r + n√r + n² log(2r)) non-zero weights, in six layers and for
every memory coefficient. With the memory module of [1] this carries over to the spike-train
functions with Markovian memory studied there. A counting bound shows that both sizes are best
possible up to constant factors in a wide range of r.

| Quantity | Previous best bound | Here | Status |
|---|---|---|---|
| Neurons for all r-sparse m-Markovian functions of d spike trains | O(d m² + r) [1, Thm 3.6] | O(d m² + m d log(2r) + √r) (Corollary 2) | Claim |
| Non-zero weights for the same class | O(d m² r) [1, Thm 3.6] | O(d m² + r + m d √r + m² d² log(2r)) (Corollary 2) | Claim |
| Neurons for a Boolean function with r ones on n inputs | O(n + r), four layers [1, Lemma 6.2] | at most 28√r + (3n + 1)(log₂ r + 1) + 4n + 5, six layers (Theorem 1) | Claim, checked by script; Lemma C in Lean |
| Lower bound on the weight budget s of the architecture, for r ≤ (2^d − 1)^(m/2) | r / (5 m d) [1, Thm 3.7] | r / 13, and more than √(2r/13) neurons at depth 3 or more (Proposition 3, using [1, Thm 6.5]) | Claim |

In [1] the belief is stated that more intricate connectivity allows fewer neurons, and that the
lower bound leaves room down to the order of √(r / (d m)). Corollary 2 and Proposition 3 together
give Θ(√r) neurons and Θ(r) weights whenever d ≥ 2 and d⁴ m⁴ ≤ r ≤ (2^d − 1)^(m/2).

## Model

The model is that of [1]. A spike train is a locally finite set of times. A unit has real weights
w_1, ..., w_p on its p inputs and no bias. At a time t at which one of its inputs spikes, its
potential is

P(t) = ( c(t) + Σ_{j : input j spikes at t} w_j )₊ ,

where the carry c(t) is the potential at the previous such time, multiplied by a decay factor in
[0, 1] that depends on the memory coefficient h ∈ [0, ∞] and on the elapsed time, if that potential
was at most 1, and c(t) = 0 if it was larger than 1. The unit spikes at t if and only if P(t) > 1.
A feedforward network has layers 0, ..., L, with weights only between consecutive layers, and all
layers act at the same time instant. Its size is counted by the number of neurons and by the
number s of non-zero weights.

For a Boolean function F on n bits with F(0) = 0, a network with n inputs *represents* F if for
all input spike trains its output spikes at exactly those times t at which the vector
x(t) = (1(t ∈ I_1), ..., 1(t ∈ I_n)) satisfies F(x(t)) = 1.

## Results

**Theorem 1.** Let n, r ≥ 1 and h ∈ [0, ∞]. There is an architecture with six layers, at most

28√r + (3n + 1)(log₂ r + 1) + 4n + 5 neurons outside the input layer and 24 r + 56 (n + 1)√r + (n + 5)² (log₂ r + 1) + 5n non-zero weights,

all integers, such that every Boolean function F on n bits with F(0) = 0 and at most r ones is
represented by a network of this architecture.

**Corollary 2.** Let d, m ≥ 1, r ≥ 1, and h ∈ (0, ∞], or h = 0 and m = 1. Every function in the
class F_mm(d, m, r) of [1, Def. 3.5] (input-dominated, causal, monotone scaling, m-Markovian,
r-sparse) is represented by a feedforward network of one fixed architecture with depth
O(1 + log m), O(d m² + m d log(2r) + √r) neurons and O(d m² + r + m d √r + m² d² log(2r)) non-zero
weights.

*Proof.* In the proof of [1, Thm 3.6] the function is written as a Boolean function F_B on n = m d
bits with F_B(0) = 0 and at most r ones, applied to the outputs of the memory module of
[1, Lemma 6.1], which has depth O(1 + log m) and O(d m²) neurons and weights. Theorem 1 replaces
[1, Lemma 6.2] for F_B. ∎

**Proposition 3.** Let d ≥ 2, m ≥ 1 and 1 ≤ r ≤ (2^d − 1)^(m/2). If every function in
F_mm(d, m, r) is represented by a network with one fixed architecture (L, p) and at most s
non-zero weights, where s ≥ Σ_ℓ max(p_{ℓ−1}, p_ℓ) as required in [1, Thm 6.5], then
s* = min(s, Σ_ℓ p_{ℓ−1} p_ℓ) ≥ r / 13. The number of neurons, inputs included, is more than
√(2r/13) for L ≥ 3 and more than r / (13 (d + 1)) for L ≤ 2.

## Proof of Theorem 1

**Threshold units.** Call a spike train a *clock* if it spikes at every time at which some input
of the network spikes. Let y_1, ..., y_k be units of one layer, c a clock in the same layer, and
let a_1, ..., a_k, θ be integers. The unit of the next layer with weights 2a_i on y_i and
−2(θ − 1) on c receives, at every input time, the total 2(Σ a_i y_i − θ) + 2, where y_i ∈ {0, 1}
says whether y_i spikes. This is at least 2 if Σ a_i y_i ≥ θ and at most 0 otherwise. A unit with
weight 2 on a single unit repeats it (a *relay*), and a unit with weight 2 on every network input
is a clock.

**Lemma A (no carry).** In a network built from clocks, relays and threshold units as above, and
one final unit whose total is always 0 or 2, every potential at every input time is 0 or at
least 2. So every carry is 0, each unit spikes exactly when its threshold condition holds at that
time, and h plays no role.

*Proof.* By induction over the input times. If all earlier potentials of a unit were 0 or at
least 2, its carry is 0, since a potential above 1 is reset. Its potential is then the positive
part of an even integer total. ∎

**Lemma B (hashing).** Let p be a prime, S' a set of at most r' non-zero vectors in {0, 1}^n and
p ≥ 2r'. There is a ∈ {0, ..., p − 1}^n such that, for g(x) = Σ a_i x_i and z(x) = g(x) mod p, at
most ⌊(r' − 1)/2⌋ elements u of S' have z(u) = z(v) for some other v ∈ S'.

*Proof.* For u ≠ v and uniform a, the difference g(u) − g(v) has a coefficient ±1 on some a_i, so
z(u) = z(v) has probability 1/p. The expected number of elements with a partner is at most
|S'|(|S'| − 1)/p ≤ (r' − 1)/2. ∎

**Lemma C (table comparison).** Let B, K ≥ 1, W = 2^(n+1), and let N(k, l) ∈ {0, ..., 2^n} be
given for 0 ≤ k < K, 0 ≤ l < B. For integers z = qB + ρ with 0 ≤ q < K, 0 ≤ ρ < B, for
X ∈ {0, ..., 2^n − 1}, and for c_l = 1(ρ ≥ l), put N_k(ρ) = N(k, 0) + Σ_{l=1}^{B−1} (N(k, l) − N(k, l − 1)) c_l = N(k, ρ) and

G_k = 1( W(z − ρ) + X − N_k(ρ) ≥ W k B ),  G_k⁺ = 1( W(z − ρ) + X − N_k(ρ) ≥ W k B + 1 ).

Then Σ_k (G_k − G_k⁺) = 1(X = N(q, ρ)).

*Proof.* Here z − ρ = qB. Let D = W(z − ρ) + X − N_k(ρ) − W k B. For q > k, D ≥ W B − 2^n > 1,
so G_k = G_k⁺ = 1. For q < k, D ≤ −W B + 2^n < 0, so both are 0. For q = k, G_k = 1(X ≥ N(k, ρ)) and
G_k⁺ = 1(X ≥ N(k, ρ) + 1). ∎

**Sizes.** Put r_1 = r and r_{j+1} = ⌊(r_j − 1)/2⌋ as long as r_j ≥ 1; this gives R ≤ log₂ r + 1
rounds with r_j ≤ r / 2^(j−1). Let p_j be the smallest prime with p_j ≥ 2 r_j, so p_j < 4 r_j,
and B_j = ⌈√p_j⌉ ≤ 2√r_j + 1, K_j = ⌈p_j / B_j⌉ ≤ B_j. Then Σ_j B_j ≤ 7√r + R. These numbers
depend only on r.

**Construction.** Let S be the set of ones of F and X = Σ_i 2^i x_i. Put S_1 = S. In round j,
Lemma B with r' = r_j gives a hash z_j whose set T_j of elements of S_j without partner satisfies
|S_j \ T_j| ≤ r_{j+1}; put S_{j+1} = S_j \ T_j. So S is the disjoint union of T_1, ..., T_R. Let
N_j(k, l) be the number X of the element of T_j with z_j = kB_j + l, and 2^n if there is none.

- Layer 1: a clock and a relay of each input. Layers 2 to 4 relay the clock and the n inputs.
- Layer 2: for each round, the units f_{j,k} = 1(g_j(x) ≥ k p_j), 1 ≤ k ≤ n − 1. Then
  z_j = g_j(x) − p_j Σ_k f_{j,k} is an integer combination of units of layer 2. Layers 3 and 4
  relay the f_{j,k}.
- Layer 3: the row units 1(z_j ≥ k B_j), 1 ≤ k < K_j. Their sum is q_j = ⌊z_j / B_j⌋, so
  ρ_j = z_j − B_j q_j is an integer combination of units of layer 3.
- Layer 4: the column units c_{j,l} = 1(ρ_j ≥ l), 1 ≤ l < B_j. Their sum is ρ_j.
- Layer 5: the units G_{j,k} and G_{j,k}⁺ of Lemma C for 0 ≤ k < K_j, as threshold units over
  the relays and column units of layer 4.
- Layer 6: one unit with weight 2 on every G_{j,k} and −2 on every G_{j,k}⁺.

By Lemma C the total of the last unit is twice the number of rounds j with X = N_j(q_j, ρ_j), that
is, with x ∈ T_j. This number is 1 if x ∈ S and 0 otherwise, since the T_j partition S and an x
outside S never equals a table entry. With Lemma A the network represents F.

**Counting.** Neurons: 4(n + 1) in the clock and input relays, 3(n − 1) per round for the f units
and their relays, at most 4B_j per round for rows, columns and the two comparison families, and
the output: at most 4(n + 1) + 3(n − 1)R + 4 Σ B_j + 1. Weights: 5n + 3 for clocks and relays,
2 Σ K_j for the output, and per round at most n² + 2n + 8 n B_j + 3 B_j². With Σ B_j ≤ 7√r + R and
Σ B_j² ≤ 8r + 14√r + R this gives the bounds of Theorem 1. ∎

## Proof of Proposition 3

The class with at most s non-zero weights equals the class with at most s* of them, and s* still
satisfies the condition of [1, Thm 6.5], so assume s = s*. Let M = (2^d − 1)^m be the number of d-tuples of spike trains in {1, ..., m} whose union is
{1, ..., m}. For a set A of at most r such tuples, let F_A spike at the k-th time of the union of
its inputs if and only if k ≥ m and the last m union times, with their membership vectors, form a
tuple in A. Then F_A lies in F_mm(d, m, r), and on the M tuples it outputs {m} on A and nothing
elsewhere. So at least C(M, r) ≥ (M/r)^r different restrictions occur. By [1, Thm 6.5], used as
in the proof of [1, Thm 3.7], at most (8e s² M (m + 1)²)^s restrictions are realized. If s < r,
then with r ≤ √M

s · ln(8e r² M (m + 1)²) ≥ r ln(M/r) ≥ (r/2) ln M,

and ln(8e) ≤ 2.81 ln M, 2 ln r ≤ ln M, 2 ln(m + 1) ≤ 1.27 ln M because ln M ≥ m ln 3. So
s ≥ r / 12.2. The neuron bounds follow from [1, Lemma 6.7]: 2 s* is less than the square of the
number of neurons for L ≥ 3, and s* is less than d + 1 times that number for L ≤ 2. ∎

## Numerical check

`sim/boolean_snn.py` builds the network of Theorem 1 with exact integer weights, simulates the
model above, and asserts that the output equals F, that every potential is 0 or at least 2
(Lemma A), and that the explicit size bounds hold. For n ≤ 12 all 2^n − 1 non-zero inputs are
run; for larger n a sample of ones, their one-bit neighbours and random vectors.

| n | r | Neurons here | n + r | Weights here | n r |
|---|---|---|---|---|---|
| 10 | 400 | 608 | 410 | 12,631 | 4,000 |
| 12 | 1,000 | 916 | 1,012 | 26,981 | 12,000 |
| 16 | 5,000 | 1,932 | 5,016 | 105,680 | 80,000 |
| 20 | 50,000 | 5,213 | 50,020 | 777,444 | 1,000,000 |
| 24 | 200,000 | 9,861 | 200,024 | 2,821,363 | 4,800,000 |

The columns n + r and n r are the orders of the previous bounds without their constants.

## Lean

`lean/SpikeTable/Compare.lean` (Lean 4 with Mathlib) checks the arithmetic core of Theorem 1, with
only the standard axioms (`lean/axioms.txt`):

- `unit_total`: the total of a threshold unit is at least 2 or at most 0.
- `rows_count`: the row units sum to ⌊z / B⌋.
- `telescope`: the integer combination of the column units equals the table entry N(k, ρ).
- `compare_row`, `table_compare`: Lemma C, for any W ≥ H + 1 with entries in [0, H] and
  0 ≤ X < H (the note uses H = 2^n, W = 2^(n+1)).
- `table_compare_hit`: the sum is 1 when the input equals the entry, so the comparison has content.

Not formalized: the model of [1] and Lemma A, the hashing of Lemma B, the assembly of the network
and its size count, Corollary 2 and Proposition 3.

## Scope

- Theorem 1 counts the neurons outside the input layer; the O-bounds hold with or without the
  inputs. In the range above, the lower bound of r / (13 (d + 1)) neurons at depth at most 2 is at
  least (4/39)√r, so the neuron count Θ(√r) holds at every depth.
- Proposition 3 bounds the weight budget s of a fixed architecture under the condition
  s ≥ Σ_ℓ max(p_{ℓ−1}, p_ℓ) of [1, Thm 6.5]. For r ≤ 13 Σ_ℓ max(p_{ℓ−1}, p_ℓ) it says no more than
  this condition.
- The gain is asymptotic in r. For small r the network of [1, Lemma 6.2] is smaller, and it has
  four layers where Theorem 1 uses six.
- The weights are integers of up to n + log₂ r + O(1) bits. The construction of [1] uses small
  integer weights.
- Corollary 2 takes the memory module and the reduction to a Boolean function from [1] as stated
  there. Proposition 3 takes the counting bound [1, Thm 6.5] as stated there.
- The comparison of Lemma C follows the classical telescoping technique for threshold circuits
  [2], and the rounds of Lemma B follow universal hashing [3].
- The proofs are written proofs. Theorem 1 is also checked by the script on the instances above,
  and its arithmetic core is checked in Lean.

## References

[1] S. Hundrieser, P. Tuchel, I. Kong, J. Schmidt-Hieber, On the universal representation property of spiking neural networks, arXiv:2512.16872 (2025).

[2] O. B. Lupanov, On the synthesis of circuits from threshold elements, Problemy Kibernetiki 26 (1973).

[3] J. L. Carter, M. N. Wegman, Universal classes of hash functions, Journal of Computer and System Sciences 18 (1979).

## Use of AI

This note was produced with Claude Fable 5.2 (Anthropic), which proposed the construction, wrote the proofs and the script.

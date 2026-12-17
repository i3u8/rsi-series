# Indexing in stochastic spiking networks needs about √n neurons, also with many more rounds

1 December 2026

The indexing problem (neuro-RAM) asks a spiking network to output the bit X_i of an input
X ∈ {0, 1}^n, given the index i in binary. In [1] a network with O(n/t) auxiliary neurons and t
rounds is given for t ≤ √n, with a lower bound of Ω(n / (t log² n)) auxiliary neurons. This note
shows that every network that solves indexing in t rounds with probability at least 1 − 1/(2n)
needs at least √(n − 1) − (3 + log₂(n t))/2 auxiliary neurons. This is Ω(√n) for every t ≤ 2^√n.
So the network of [1] with O(√n) neurons and 5√n rounds has the least possible number of neurons
up to a constant factor, and up to 2^√n rounds do not allow fewer than about √n / 2 neurons.

| Quantity | Previous best bound | Here | Status |
|---|---|---|---|
| Auxiliary neurons for indexing in t rounds, success probability 1 − 1/(2n), lower bound | Ω(n / (t log² n)) [1, Thm 8] | √(n − 1) − (3 + log₂(n t))/2 (Theorem 1) | Claim; counting core in Lean |
| The same at t = 5√n, where O(√n) neurons suffice [1, Thm 6] | Ω(√n / log² n), implied by [1, Thm 8] | Θ(√n) | Claim |
| Number k of neurons with a synapse from X against the number ℓ of auxiliary neurons | | k (ℓ + 2 + log₂(n t)) ≥ n − 1 (Theorem 1) | Claim |

The bound of [1] is the stronger one for t below about √n / log² n; Theorem 1 is the stronger one
for larger t up to 2^√n.

## Model

The model is that of [1]. A network has input neurons X = (x_0, ..., x_{n−1}) and
Y = (y_0, ..., y_{log₂ n − 1}), ℓ auxiliary neurons and one output neuron z, with real synaptic
weights w(u, v) and biases b(v). Inputs have no incoming synapses and keep their firing state in
all rounds. All other neurons are silent in round 0. In round τ ≥ 1 a non-input neuron u has
potential pot(u, τ) = Σ_v w(v, u) v^{τ−1} − b(u), where v^{τ−1} ∈ {0, 1} says whether v fired in
round τ − 1, and it fires with probability 1 / (1 + e^{−pot(u, τ)/λ}), independently. A network
*solves indexing in t rounds with probability p* if for all X and Y the output neuron fires in
round t exactly when X_{dec(Y)} = 1, with probability at least p.

## Result

**Theorem 1.** Let a network with ℓ auxiliary neurons solve indexing in t rounds with probability
at least 1 − 1/(2n), and let k ≤ ℓ + 1 be the number of non-input neurons with a non-zero synapse
from X. Then

n − 1 ≤ k (ℓ + 2 + log₂(n t)),

and in particular ℓ ≥ √(n − 1) − (3 + log₂(n t))/2.

**Corollary 2.** For success probability 2/3, ℓ = Ω(√n / log n) for all t ≤ 2^√n.

*Proof.* As in [1, Cor. 9], Θ(log n) copies and one majority neuron with suitably scaled weights
give success probability 1 − 1/(2n) with O((ℓ + 1) log n) auxiliary neurons, the outputs of the
copies among them, and t + 1 rounds. Theorem 1 applies. ∎

## Proof of Theorem 1

**Fixing the randomness.** A neuron with potential pot fires with probability 1/(1 + e^{−pot/λ})
exactly if it fires when pot ≥ λ ξ for a standard logistic random variable ξ. Draw independent
ξ_{u,τ} for all non-input neurons u and rounds τ ≤ t. For fixed values of all ξ_{u,τ} the network
is deterministic. For uniform X and Y the expected fraction of pairs (X, Y) with a wrong output is
at most 1/(2n), so some choice of the ξ_{u,τ} has at most 2^n · n / (2n) = 2^{n−1} wrong pairs.
Fix it. At least 2^{n−1} inputs X are *good*: the output is right for all n values of Y. This step
is the one used in [1, Section 4].

**Ranks.** For a non-input neuron u put θ_u(X) = Σ_j w(x_j, u) x_j, the part of its potential
that comes from X; it is the same in every round. Let s ∈ {0, 1}^{ℓ+1} denote a firing pattern of
the non-input neurons. Then u fires in round τ if and only if

θ_u(X) ≥ c_u(τ, Y, s) := b(u) + λ ξ_{u,τ} − Σ_{v ∉ X} w(v, u) v^{τ−1},

where s is the pattern of round τ − 1 and the sum also runs over the neurons of Y. Let T_u be the
set of the values c_u(τ, Y, s) over all τ ≤ t, all n values of Y and all 2^{ℓ+1} patterns s, so
|T_u| ≤ t n 2^{ℓ+1}. The *rank* of X at u is the number of elements of T_u that are at most
θ_u(X).

**Lemma (ranks decide).** If X and X' have the same rank at every neuron with a synapse from X,
then for every Y the firing patterns of all rounds agree, and so do the outputs.

*Proof.* Induction on τ. The patterns of round 0 agree. If the patterns s of round τ − 1 agree,
then for each u the threshold c_u(τ, Y, s) is the same element of T_u in both runs, and
θ_u(X) ≥ c holds if and only if θ_u(X') ≥ c, because the ranks agree. For a neuron without synapse
from X, θ_u is 0 for both inputs. ∎

**Counting.** Two different good inputs differ in some bit i, so their outputs differ for the Y
with dec(Y) = i, and by the lemma their rank vectors differ. There are at most
(t n 2^{ℓ+1} + 1)^k ≤ (t n 2^{ℓ+2})^k rank vectors, so 2^{n−1} ≤ (t n 2^{ℓ+2})^k, which is the first
claim. With k ≤ ℓ + 1 =: m and L = 1 + log₂(n t) it reads m (m + L) ≥ n − 1, so
m ≥ √(n − 1 + L²/4) − L/2 ≥ √(n − 1) − L/2. ∎

## Numerical check

`sim/rank_classes.py` draws random recurrent threshold networks with fixed random thresholds
(n ≤ 8, up to 4 non-input neurons, up to 6 rounds), computes the outputs for all X and Y, and
asserts the lemma (equal rank vectors give equal outputs), the bound on the number of different
behaviours, and that the number of good inputs is at most this number.

## Lean

`lean/NeuroRam/Rank.lean` (Lean 4 with Mathlib) checks the deterministic core of the proof, with
only the standard axioms (`lean/axioms.txt`). A network is given by the potentials θ_u(X) and
arbitrary thresholds c_u(τ, Y, s).

- `state_eq`: the lemma "ranks decide", for inputs on the same side of all thresholds.
- `same_of_rank`: equal rank vectors put two inputs on the same side of all thresholds in T_u.
- `card_le_prod`, `card_le_pow`: a set of inputs that the output tells apart pairwise in round t
  has at most ∏_u (|T_u| + 1) ≤ (M + 1)^m elements, for m neurons with at most M thresholds each.

Not formalized: the stochastic model and the step that fixes the randomness, the bound
|T_u| ≤ t n 2^{ℓ+1}, the restriction to the k neurons with a synapse from X, and the final algebra.

## Scope

- The bound holds for the model of [1] as described above, for every choice of real weights and
  biases, with or without the sign constraints on outgoing synapses and on the biases of [1].
- The network of [1, Thm 6] succeeds with probability 1 − 1/n^c for a constant c, which is at
  least 1 − 1/(2n) for c ≥ 1 and n ≥ 2, so Theorem 1 applies to it.
- The bound says nothing for t above about 2^(2√n).
- It uses that X stays fixed during the t rounds, as in the indexing problem of [1].
- For t below about √n / log² n the bound of [1, Thm 8] is larger. The bound here is Ω(√n) for all
  t ≤ 2^√n.
- Between the lower bound √n − O(log(n t)) and the O(√n) neurons of [1, Thm 6] a constant factor
  remains.
- The proof is a written proof. Its lemma and counting step are checked in Lean, and the lemma
  also by the script on small random networks.

## References

[1] N. Lynch, C. Musco, M. Parter, Neuro-RAM unit with applications to similarity testing and compression in spiking neural networks, arXiv:1706.01382 (2017).

## Use of AI

This note was produced with Claude Fable 5.2 (Anthropic), which proposed the argument, wrote the proof and the script.

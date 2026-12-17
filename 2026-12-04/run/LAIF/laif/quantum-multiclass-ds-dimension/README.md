# Quantum multiclass learning with unbounded label sets

29 Nov 2026

## Result

Multiclass PAC learning with an arbitrary, possibly infinite, label set Y is characterized classically by the DS
dimension [1]. The best classical bounds for realizable learning are Omega((DS + log(1/delta))/eps) [5, Theorem 2] and
Otilde(DS^{3/2}/eps) [1]. For quantum examples |psi_D> = sum_x sqrt(D(x)) |x, h(x)>, the known quantum bounds are in
terms of the Natarajan dimension and need |Y| < infinity [3]; a bound in terms of the DS dimension is left open
there. Whether quantum and classical sample complexities agree for
unbounded labels is Open Problem 6 of [2].

| Task | Previous best bound | This folder |
|---|---|---|
| Realizable PAC learning from quantum examples, label set of any size, DS dimension m | Omega((N + log(1/delta))/eps) with N the Natarajan dimension [3]; N can be 1 while m is infinite [1] | Omega((m + log(1/delta))/eps), the classical lower bound |

**Theorem.** Let H have DS dimension at least m >= 2. For eps <= 1/32 and delta < 1/8, every (eps, delta)-PAC learner
for H from quantum examples needs more than ln(16/15) (m - 1)/(64 eps) copies.

**Corollary.** A class is PAC learnable from quantum examples if and only if its DS dimension is finite. In particular
the class of Natarajan dimension one constructed in [1] is not learnable from quantum examples either. For finite DS
dimension the quantum sample complexity lies between Omega((m + log(1/delta))/eps) and the classical upper bound, which a
learner reaches by measuring each example in the computational basis.

## Proof

Let {s_1, ..., s_m} be DS-shattered: H restricted to it contains a finite m-pseudo-cube, a finite set of patterns in
Y^m in which every pattern p has, for every i, an i-neighbour (a pattern that differs from p exactly at coordinate i).
Fix a value c taken at coordinate m. An i-neighbour with i < m keeps coordinate m, so the patterns with last entry c,
restricted to the first m - 1 coordinates, form an (m - 1)-pseudo-cube P. Pick one h in H for each pattern of P; all of
them label s_0 := s_m with c. Write m' = m - 1. Draw h uniformly from these representatives and let D give mass 1 - w
to s_0 and w/m' to each s_i, i <= m', with w = 16 eps.

*Overlap of neighbours.* If h and h' are i-neighbours, then <psi_h|psi_h'> = 1 - w/m', since their labels at s_i are
different basis states. For t copies the overlap is ov = (1 - w/m')^t, and the trace distance of the two t-copy states is
tau = sqrt(1 - ov^2).

*Coordinate i.* Fix i and partition P into i-classes (patterns that agree off coordinate i). Each class has s >= 2
members, all pairwise i-neighbours. Let P_h be the law of the learner's label at s_i given t copies of psi_h. All P_h in
one class are within total variation tau of one of them, so the average over the class of P_h(h_i) is at most
1/s + tau <= 1/2 + tau. Hence for uniform h the learner errs at s_i with probability at least 1/2 - tau.

*Counting.* Let W be the number of wrong coordinates among s_1, ..., s_m'. Then E W >= m' (1/2 - tau). If tau <= 1/4,
then E W >= m'/4, and since W <= m', Pr[W >= m'/8] >= 1/8. On that event the error is at least (w/m')(m'/8) = 2 eps > eps,
so the learner fails with probability at least 1/8 > delta. So a learner needs tau > 1/4, that is ov^2 < 15/16. With
w/m' <= 1/2 and -ln(1 - x) <= 2x for x <= 1/2, this forces t > ln(16/15) m'/(64 eps).

The confidence term Omega(log(1/delta)/eps) is the two-point bound for any non-trivial class [4, Lemma 12], which uses
only two concepts that differ on one point and therefore holds for every label set.

## Checks

- `sim/pseudocube.py`: on a 2-dimensional pseudo-cube over three labels that is not a binary cube (a 6-cycle), the
  neighbour overlaps (1 - w/m')^t are exact, and random measurements on t <= 2 copies never beat 1/s + tau on any class
  (asserts).

## Status and scope

- Claim: written proof, the class inequality checked numerically on small cases.
- The upper bound is the classical one; the gap between the DS and DS^{3/2} terms is open classically as well.

## References

[1] A Characterization of Multiclass Learnability, arXiv:2203.01550 (FOCS 2022).
[2] The Quantum Learning Menagerie, arXiv:2602.01054.
[3] Quantum Learning Theory Beyond Batch Binary Classification, arXiv:2302.07409 (Quantum 9, 1813, 2025).
[4] Optimal Quantum Sample Complexity of Learning Algorithms, arXiv:1607.00932 (JMLR 2018).
[5] Optimal Learners for Multiclass Problems, COLT 2014.

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).

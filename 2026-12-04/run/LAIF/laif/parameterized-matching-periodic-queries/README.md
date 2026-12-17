# Quantum parameterized matching for periodic patterns

Written 1 Dec 2026.

**Setting.** Two strings of equal length *p-match* if a bijection between their alphabets maps one onto the other. The pattern P has length m and is known in advance; the text T has length n ≥ m over an unbounded alphabet. As in [1], the text is accessed through its previous-occurrence array: a query at y returns prev_T(y), the distance from y back to the previous occurrence of T(y), or 0 if there is none. The task is to decide whether P p-matches some window T[j, j + m). The prev encoding of a window is prev_T capped by the window: index k gets prev_T(j + k) if 1 ≤ prev_T(j + k) ≤ k and 0 otherwise, and P occurs at j iff this equals prev_P [2].

Three parameters of P enter the bound: ρ, the least p-period (the least s ≥ 1 for which P[0, m − s) and P[s, m) p-match, or m if there is none); α, the last index at which a symbol of P occurs for the first time; and L = m − 1 − α, the length of the part of P after it.

| | Problem | Previous best bound | This folder | Status |
|---|---|---|---|---|
| Thm 1 | Parameterized matching with a known pattern, every pattern | Õ(√n + √m) for p-aperiodic patterns (ρ > m/2) [1]; O(√(nm)) otherwise, by a search over the starts with a search for a mismatch at each | Õ(√(n κ)) with κ = min(ρ, m/ρ, m/max(L, 1)) ≤ √m, so Õ(√n m^{1/4}) for every pattern | Claim; checked by script; Lemmas 1 and 2 and the interval tests in Lean |
| Cor 2 | Periodic patterns with small or large period, or with all symbols introduced early | O(√(nm)) by a search over the starts with a search for a mismatch at each | Õ(√n) when ρ is polylogarithmic in m, when ρ ≥ m/polylog(m), or when every symbol of P first occurs in P[0, (1 − c)m) for a constant c > 0 | Claim |

For the pattern of two equal symbols an occurrence is a position y with prev_T(y) = 1, so search gives Ω(√n), and Corollary 2 is tight up to logarithmic factors in the worst case. Since L ≥ 1 implies m/L ≤ m, and ρ and m/ρ cannot both exceed √m, κ ≤ √m in all cases. Also κ ≤ 2σ + 2 for σ symbols in P: if α ≥ m/2 then m/ρ ≤ 2α/ρ < 2σ by Lemma 1(d), and otherwise m/max(L, 1) ≤ 2 + O(1/m).

## 1. Structure of periodic patterns

The facts below hold for every p-period s of P. They are short consequences of the definitions, and (a) and (b) appear in the proof of Lemma 5 of [2], which also describes the occurrences of a periodic pattern in a text window of length 3m/2: all of them but at most 6σ form an arithmetic progression with difference ρ, and the others come first.

**Lemma 1.** Let s be a p-period of P, and call k a *fresh* index if P(k) does not occur in P[0, k).
(a) If k ≥ s is fresh, so is k − s.
(b) prev_P is s-periodic on the indices after α: prev_P(k + s) = prev_P(k) for α < k < m − s (since such k are not fresh, this is the first case of (c)).
(c) For k ≥ s with k − s not fresh, prev_P(k) = prev_P(k − s); for k ≥ s with k − s fresh and k not fresh, prev_P(k) > k − s.
(d) ⌊α/s⌋ + 1 is at most the number of symbols of P. Every shift d with 1 ≤ d < ρ is not a p-period.

*Proof.* Since s is a p-period, cap(prev_P(k), k − s) = prev_P(k − s) for s ≤ k < m, where cap(x, i) = x if 1 ≤ x ≤ i and 0 otherwise. For (a), prev_P(k) = 0 makes the left side 0. For (b) and (c), if prev_P(k − s) > 0 the cap is positive, so prev_P(k) = prev_P(k − s); if prev_P(k − s) = 0 and prev_P(k) > 0, the cap is 0, so prev_P(k) > k − s. Index α is fresh, so by (a) the indices α, α − s, α − 2s, … ≥ 0 are first occurrences of distinct symbols, which gives (d); the last claim of (d) is the definition of ρ. ∎

By Lemma 1 with s = ρ, every *row* r ∈ [0, ρ) of P, the indices r, r + ρ, r + 2ρ, … < m, has a simple shape: the first t_r + 1 of them are fresh (t_r ≥ −1), and all later ones have one value d_r of prev_P. Indeed the chain of fresh indices is a prefix of the row by (a), and once an index k of the row is not fresh, (c) gives prev_P(k + ρ) = prev_P(k).

## 2. Three algorithms

All three run a quantum search over blocks of starts, with an inner procedure per block; nested bounded-error searches cost logarithmic factors only [3].

**Branch A: blocks of ρ starts, Õ(√(nm/ρ)).** Two occurrences differ by a p-period, so a block of ρ consecutive starts holds at most one occurrence (Lemma 1(d)). Every shift d < ρ has a witness index, and the halving construction of a deterministic sample in [1] (after [4]) carries over with the window m/2 replaced by ρ: it yields O(log m) sample indices such that an occurrence j excludes every other start of a window of ρ starts around j. A block may still hold several passing starts, but two passing starts on opposite sides of an occurrence would be more than ρ apart, so an occurrence in the block is its least or its largest passing start. Per block: find these two starts by minimum and maximum finding, Õ(√ρ), and verify both with a search for a mismatch, O(√m). There are n/ρ blocks, so the cost is Õ(√(n/ρ) · √m).

**Branch B: a long tail, Õ(√(nm/L)) when ρ ≤ L/2.** Write Q = prev_P(α, m), an ordinary string of length L. At every occurrence j, prev_T equals Q on [j + α + 1, j + m), since prev_P is positive after α. Let q be the least period of Q; Q has period ρ by Lemma 1(b), and |Q| ≥ 2ρ ≥ q + ρ, so q divides ρ by the periodicity lemma of [5].

*Lemma 2 (closure).* The following is the closure step in the proof of Lemma 5 of [2], stated for one shift. Let P occur at j, let s be a p-period, and let prev_T(y) = prev_T(y − s) for y ∈ [j + m, j + m + s). Then P occurs at j + s.

*Proof.* On indices k < m − s, the capped value of the window at j + s at index k is the capped value of the window at j at index k + s, capped again at k; it equals prev_P(k + s) capped at k, which is prev_P(k) since s is a p-period. For k ∈ [m − s, m), prev_T(j + s + k) = prev_T(j + k) by the assumption on the text, so the capped values agree with those of the occurrence at j. ∎

Use blocks J of L/2 consecutive starts. The starts j ∈ J at which Q occurs at j + α + 1 form an arithmetic progression with difference q inside one run of prev_T with period q, so prev_T is ρ-periodic on its span; let j₁ be the last of them. If P occurs at j ∈ J, Lemma 2 applies to j, j + ρ, j + 2ρ, … as long as the start stays ≤ j₁, so P also occurs in (j₁ − ρ, j₁]. That window of ρ starts holds at most one occurrence, found as in Branch A. The run argument also follows the proof of Lemma 5 of [2]. Per block: j₁ by quantum exact matching of Q with the end of its run by maximum finding, Õ(√m) [6, 7]; then Õ(√ρ + √m). There are 2n/L blocks.

**Branch C: one residue class at a time, Õ(√(nρ)).** Fix a residue s ∈ [0, ρ) and write the starts of that class as j = s + uρ. A text position y lies in a fixed row r of every window of the class, at column U_y − u, where U_y depends only on y and s. By the row shape of Section 1, y rules out u exactly in at most two intervals:

- *fresh role* (columns 0 … t_r): u ∈ [U_y − t_r, U_y] with s + uρ ≤ y − prev_T(y), that is, the previous occurrence of T(y) lies inside the window;
- *value role* (columns t_r + 1 to the last column of row r): a whole interval of u, if prev_T(y) ≠ d_r.

The left ends of these intervals are known without queries; only the right ends need prev_T(y). With G(u) the largest right end among the intervals whose left end is at most u, P occurs at s + uρ iff G(u) < u, and G is non-decreasing. Deciding whether some u in a range of ℓ columns has G(u) < u splits into the left half, and the right half with G of the midpoint passed down, which costs one maximum finding over the O(ρℓ) intervals whose left ends lie in the left half. Let A(ℓ) be the largest adversary bound of this problem over all passed-down values. The value passed down is an auxiliary function and the OR of the two halves is the combination, so Lemma 2 (switch case) and Lemma 1 (OR, shared variables allowed) of [8] give A(ℓ) ≤ √2 A(ℓ/2) + O(√(ρℓ)), with A(1) = O(√ρ). Hence A(ℓ) = O(√(ρℓ) log ℓ), and the query complexity is of the same order since it equals the adversary bound up to a constant [8, Theorem 1]. On a block of m starts, ℓ = m/ρ, plus O(√m) for the value of G at the start of the block, so each residue costs Õ(√m), and the OR over the n/m blocks and the ρ residues costs Õ(√(nρ)) by Lemma 1 of [8].

Thm 1 takes the best branch for the given P, which is known in advance. When ρ > L/2, Branch A already gives m/ρ < 2m/L, so the bound holds with the minimum over all three terms. For ρ = 1, Branch C includes the case of a pattern with m distinct symbols: is there a window of m distinct symbols? That costs Õ(√n).

## Scripts

`sim/closure.py` checks Lemma 2 for every p-period s with α < m − s, the reduction of Branch B to the window (j₁ − ρ, j₁], and that two occurrences differ by a p-period, on 40 000 random texts built from runs with period up to 5, fresh symbols and breaks, with patterns cut from the text. `sim/intervals.py` checks the row shape of Section 1 and the equivalence "occurrence iff G(u) < u" of Branch C for every value of ρ up to m, at 1 882 354 alignments of 40 000 random instances. All asserts pass. Both run in seconds: `python closure.py 20000 1`, `python intervals.py 20000 5` and `20000 6`.

## Lean

`lean/PMatch/Basic.lean` works on previous-occurrence arrays, with an occurrence defined by the capped values (the characterization of [2]); `lean/axioms.txt` shows only the standard axioms.

- `occ_diff_period`, `occ_unique`: two occurrences at distance d < m make d a p-period, so fewer than ρ consecutive starts hold at most one occurrence.
- `fresh_down`, `value_copy`, `first_value_far`, `row_const`, `fresh_chain`: Lemma 1 (a) and (c), the row shape, and the chain α, α − s, α − 2s, … of fresh indices.
- `closure`, `closure_iter`: Lemma 2, and its iteration along a text that repeats with shift s over t shifts.
- `fresh_fail_iff`, `value_iff`: the starts that one text position rules out in the fresh role form an initial segment, and in the value role the test does not depend on the start.
- `uncovered_iff_sup`, `sup_mono_u`: a point is covered by no interval iff the largest right end among the intervals that start at or before it is smaller, and this largest right end is non-decreasing.

`lean/PMatch/NonVacuity.lean` checks the pattern abab in a text x a b a b …: occurrences at 1 and 3 but not at 0, the hypotheses of `closure` and `occ_diff_period` hold, and a p-period test that fails (1 for aab).

**Not formalized:** Lemma 1(d), the decomposition of Branch C into rows and intervals per residue, the arithmetic progression of Branch B, the deterministic sample for windows of ρ starts, and the query bounds.

## Use of AI

Claude Opus 5.5 (Anthropic) was used throughout this research: to explore approaches, to develop and check proofs, to write the check scripts and the Lean files, and to draft the text.

## References

1. R. Shah, L. Sthapit. Quantum algorithm for parameterized aperiodic pattern matching. arXiv:2611.35397 (2026).
2. M. Jalsenius, B. Porat, B. Sach. Parameterized matching in the streaming model. STACS 2013. arXiv:1109.5269.
3. P. Høyer, M. Mosca, R. de Wolf. Quantum search on bounded-error inputs. ICALP 2003. arXiv:quant-ph/0304052.
4. U. Vishkin. Deterministic sampling: a new technique for fast pattern matching. SIAM J. Comput. 20, 1991.
5. N. J. Fine, H. S. Wilf. Uniqueness theorems for periodic functions. Proc. Amer. Math. Soc. 16, 1965.
6. H. Ramesh, V. Vinay. String matching in Õ(√n + √m) quantum time. J. Discrete Algorithms 1, 2003.
7. C. Dürr, P. Høyer. A quantum algorithm for finding the minimum. arXiv:quant-ph/9607014 (1996).
8. A. M. Childs, R. Kothari, M. Kovacs-Deak, A. Sundaram, D. Wang. Quantum divide and conquer. arXiv:2210.06419 (2022), Lemmas 1 and 2, Corollary 1.

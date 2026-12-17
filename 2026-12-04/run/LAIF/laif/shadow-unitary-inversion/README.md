# Shadow unitary inversion: three queries are optimal for qubits

1 Dec 2026

## Setting

A circuit N with t sequential, adaptive queries to an unknown unitary U ∈ U(d), with any workspace, is a t-query shadow inversion under an observable O if Tr[N_U(ρ)O] = Tr[U†ρU O] for every U and every state ρ [1, Def. 1]. It reproduces the expectation value of O after U⁻¹ exactly, without implementing U⁻¹. For qubits an explicit protocol with 3 queries is known [1, Thm 3], numerical evidence suggests that 3 is optimal, and an analytical proof of the qubit lower bound is stated as open [1]. For a rank-1 projector in dimension d the known lower bound is t ≥ d − 1 [1, Thm 2].

## Results

| Quantity | Previous best bound | This folder |
|---|---|---|
| Queries for qubit shadow inversion, every non-trivial O | at most 3 [1, Thm 3], at least 1 [1, Thm 2] | **exactly 3** (Theorem 1) |
| Queries for a rank-1 projector, d = 3 | at least 2 [1, Thm 2] | **at least 4** (Theorem 2) |
| Queries for a rank-1 projector, d = 4 | at least 3 [1, Thm 2] | **at least 4** (Theorem 2) |

**Theorem 1.** No 2-query protocol performs qubit shadow inversion under any observable O that is not a multiple of the identity. So the optimal number of queries is exactly 3. More strongly, for every 2-query protocol there are a unitary U and a pure state ρ with |Tr[N_U(ρ)Z] − Tr[U†ρU Z]| ≥ 0.1336.

**Theorem 2.** For the rank-1 projector O = |0⟩⟨0|, shadow inversion needs at least 4 queries in dimension 3 and in dimension 4.

**Proposition 3.** In every dimension, a parallel protocol with t queries wins the test below with probability 1 − 1/(2(t + 1)).

## Proofs

*Reduction to a test.* A qubit observable O = a·1 + b·VZV† with b ≠ 0 reduces to |0⟩⟨0| with the same number of queries, since V is known. Let P_k be a rank-k projector. Shadow inversion under P_k, followed by the measurement {P_k, 1 − P_k}, measures the effect U P_k U† on ρ exactly. Conversely, a t-query tester for that effect gives shadow inversion: prepare a state in the range of P_k or its complement according to the outcome. Feed the tester the state U|j⟩, with j drawn from {0, ..., k − 1} with probability 1/2 and from {k, ..., d − 1} with probability 1/2, uniformly inside each class. An exact protocol names the class with certainty for every U. So if the best average success probability p\*_t over Haar-random U is below 1, no t-query protocol exists. Unused queries can be appended, so p\*_t is nondecreasing in t.

*The program.* A t-query sequential tester is a pair T_+, T_− ≥ 0 on the input register P and the query registers I_1, O_1, ..., I_t, O_t, with T_+ + T_− = 1_{O_t} ⊗ X_t, Tr_{I_i} X_i = 1_{O_{i−1}} ⊗ X_{i−1} and Tr_{I_1} X_1 = 1_P. Its success probability is Σ_b Tr[T_b Ω_b], where Ω_b is the Haar average of (U|j⟩⟨j|U† ⊗ J_U^{⊗t})^T over the class b. Ω_b is real symmetric and is computed exactly with the permutation twirl. Weak duality: if Z_t ≥ Ω_+, Z_t ≥ Ω_−, Z_{i−1} ⊗ 1_{I_i} ≥ Tr_{O_i} Z_i for i = t, ..., 1, then p\*_t ≤ Tr Z_0.

*Certificates.* The dual is solved numerically, rounded to rationals with denominator 2^22 to 2^24, shifted by small multiples of the identity, and every positivity constraint is proved in exact integer arithmetic. `sim/sdp.py` works on the full space (integer Cholesky factorization plus a Gershgorin bound on the residual). `sim/sym.py` restricts the dual to operators invariant under U^{⊗(P,O)} ⊗ W^{⊗I}, W ∈ U(1) × U(d − 1). Invariance of every dual variable is checked exactly, and positivity is proved blockwise on the spaces of joint highest-weight vectors, whose dimension count is checked. The certified bounds are:

| d | t | p\*_t (numerical) | Certified upper bound on p\*_t |
|---|---|---|---|
| 2 | 2 | 0.9330127 | 7827847/8388608 = 0.933152 |
| 3 | 2 | 0.8407733 | 0.84116 |
| 3 | 3 | 0.9219060 | 15499227/16777216 = 0.923826 |
| 4 | 2 | 0.8333333 | 0.83461 |
| 4 | 3 | 0.8793336 | 3774091/4194304 = 0.899813 |

For d = 2, t = 3 the program gives 0.99999979, in line with the protocol of [1, Thm 3]. Theorem 1 follows from the first row and Theorem 2 from the rows with t = 3, since p\*_t is nondecreasing in t. For the robust form, a 2-query protocol with error at most ε in ⟨Z⟩ for every U and pure ρ has a tester that names the class with probability at least 1 − ε/2 for every U and j. Then 1 − ε/2 ≤ 0.933152, so ε ≥ 0.1336.

*Proof of Proposition 3.* Prepare U|0⟩^{⊗t} with t queries and project the input together with these copies onto the symmetric subspace; answer "class of 0" on success. For the input U|0⟩ this always succeeds. For the input U|j⟩ with j ≠ 0 it succeeds with probability 1/(t + 1), so the average is (1 + t/(t + 1))/2 = 1 − 1/(2(t + 1)). The program values 3/4, 5/6 for t = 1, 2 and d ≥ 4 match this test. ∎

## Lean

The folder `lean/` (Lean 4 with Mathlib, only the standard axioms, see `lean/ShadowInversion/axioms.txt`) checks the 2-query qubit bound of Theorem 1 for the given Ω_±.

- `ShadowInversion/Basic.lean`: the sequential 2-query tester (`Tester`: T_+, T_−, X_2, X_1 positive semidefinite with T_+ + T_− = X_2 ⊗ 1, partial trace of X_2 equal to X_1 ⊗ 1 and partial trace of X_1 equal to 1), for any finite registers, and weak duality (`weak_duality`, `weak_duality_re`): the four Loewner inequalities on Z_2, Z_1, Z_0 bound Tr[T_+Ω_+] + Tr[T_−Ω_−] by Tr Z_0.
- `ShadowInversion/Checker.lean`: an integer checker for identities c·M = Σ_k e_k v_k v_kᵀ and its soundness (`psd_of_check`, `psd_mat_sub`, `psd_kron_sub_ptr`): such an identity makes M positive semidefinite.
- `ShadowInversion/Data.lean`: the rational matrices Ω_±, Z_2, Z_1, Z_0 and the four factorizations, generated by `sim/gen_lean_data.py`.
- `ShadowInversion/Certificate.lean`: the kernel checks the four factorizations by `decide` (`check_np`, `check_nm`, `check_c1`, `check_c0`), which gives the four inequalities and `trace_Z₀`: Tr Z_0 = 7827847/8388608. Main theorems: `tester_value_le` and `tester_value_re_lt_one`, every 2-query qubit tester has value at most 7827847/8388608 < 1. Non-vacuity: `trivialTester` satisfies every hypothesis and has value 1/2 (`trivialTester_value`).

Not formalized: that Ω_± are the Haar averages of the test (they enter as rational data computed by `sim/sdp.py`), and the reduction from shadow inversion to the test. Theorem 2 and the robust form are not formalized.

## Scope

- The theorems are computer-assisted: the certificates are rational and checked in exact arithmetic; the program and its dual are derived on paper above. For Theorem 1, weak duality and the certificate are also checked in Lean (section Lean).
- The model is that of [1]: t sequential queries to U, with no queries to U†, U^T or controlled-U.
- Theorem 2 covers a rank-1 projector only. Whether 4 queries suffice in dimension 3 is not covered.
- The identifications p\*_2 = (2 + √3)/4 for d = 2 and p\*_2 = 5/6 for d = 4 are numerical.

## Files

- `sim/sdp.py d t k [exact]`: the full tester program for a rank-k projector, Ω exact, and with `exact` the rational certificate (`sdp.py 2 2 1 exact` takes about 10 s).
- `sim/sym.py d t [exact]`: the symmetry-reduced dual for k = 1 and its exact blockwise certificate (`sym.py 3 3 exact`, `sym.py 4 3 exact`, about a minute each; `sym.py 2 3` for the value at t = 3).
- `sim/check_omega.py`: checks that both scripts give the same Ω, compares Ω with a Haar Monte Carlo average, evaluates the symmetric test of Proposition 3 against Ω, and checks the integer ranges of the certificate.
- `sim/gen_lean_data.py <dir of sdp.py> <Data.lean>`: writes `lean/ShadowInversion/Data.lean` from the certificate of `sdp.py 2 2 1`.
- `lean/`: the Lean library `ShadowInversion` (build with `lake exe cache get`, then `lake build`).
- `sim/run.sh`: runs a script with low priority, a time limit and a memory cap.

## References

1. G. Zhen, Y.-A. Chen, M. Jing, J. Xie, R. Chen, X. Wang. Structure, optimality, and symmetry in shadow unitary inversion. arXiv:2510.24880 (2025).

## Use of AI

The programs, the certificates and this text were developed with Claude Opus 5.5.

# Product formulae with polylogarithmic overhead for time-dependent Hamiltonians

Written 30 Nov 2026.

A product formula approximates the time-ordered evolution U(T, 0) = 𝒯 exp(−i ∫₀ᵀ H(t) dt) of a Hamiltonian H(t) = Σ_{a=1}^m H_a(t) by an ordered product of exponentials e^{−iθ H_a(t′)} of single terms at fixed times. It acts on the system qubits alone, with no ancilla qubits and no controlled operations. For time-independent H, the polygon product of [1] reaches precision ε with O(T log^{4/3+o(1)}(T/ε)) exponentials. Before [1], the overhead of product formulae over linear cost was superpolylogarithmic.

For time-dependent H, the best ancilla-free product formulae known to us are the time-ordered Suzuki decompositions [2] and their refinements [3]. Order 2k costs 2·5^{k−1} stages per step, so an order chosen from T and ε gives T·e^{O(√log(T/ε))} exponentials (implied by [2]). Algorithms with ancilla qubits and block encodings reach polylogarithmic or optimal cost [4, 5].

For lattice Hamiltonians the relevant cost is circuit depth. For time-dependent geometrically local lattice Hamiltonians on N qubits, depth T·polylog(NT/ε) was reached in [6], with O(1) ancilla qubits per system qubit. Ancilla-free product formulae reach depth T·(NT/ε)^{o(1)} (implied by [6] with high-order Suzuki formulae in its blocks, and by [2], [3]).

The theorems below extend the polygon product of [1] to analytic time-dependent Hamiltonians, with polylogarithmic overhead and no ancilla qubits. Theorem 4 does this for local Hamiltonians in terms of depth: to our knowledge it is the first ancilla-free product formula with depth T·polylog(NT/ε) for time-dependent lattice Hamiltonians.

## Results

**Setting.** For ω > 0 let N_ω be the set of complex t at distance less than ω from [0, T]. Each H_a extends analytically to N_ω, is Hermitian for real t, and satisfies ‖H_a(t)‖ ≤ h_* on N_ω. A derivative bound ‖∂_t^k H_a(t)‖ ≤ k! Λ^k on [0, T] for all k ≥ 0 implies this with ω = 1/(2Λ) and h_* = 2. One primitive is an exponential e^{−iθ H_a(t′)} with real θ of either sign and real t′ ∈ [0, T].

**Theorem 1.** For 0 < ε < 1 there is an ordered product V of primitives, acting on the system alone, with ‖V − U(T, 0)‖ ≤ ε and

  O( (1 + T [ω^{−1} + h_* m^{1/3} q^{−2/3}]) · m² q² log q · log(q + log m) )

primitives, where q = Θ(√m + log((1 + T(ω^{−1} + h_* m^{1/3}))/ε)). Under the derivative bound and for fixed m this is

  O( [(1 + TΛ) ℓ² + T ℓ^{4/3}] log² ℓ ),  ℓ = log((1 + T(Λ + 1))/ε),

so O(T (Λ ℓ² + ℓ^{4/3}) log² ℓ) once TΛ ≥ 1. The implied constants are absolute.

**Theorem 2 (one interval of unit length, order q).** Let x = 2Gh with G = 4e^{1/4} and h the supremum of ‖H_a‖ over the complex region f(D) defined in the proof, and let C_log = (m + 1)/ln(3/2), ρ_q = 1/(128 C_log q) and A = C_log³(x + x³). If C_log(x + x³) ≤ q² and 0 < δ ≤ ρ_q, the polygon circuit V_q(δ) below satisfies

  ‖V_q(δ) − U‖ ≤ C · A ρ_q² (δ/ρ_q)^{2q}

with an absolute constant C. At δ = ρ_q/2 it uses O(m² q² log q · log(q + log m)) primitives.

For constant H the statement has the shape of [1, Theorem 1(a)], without its commutator prefactor.

**Local setting (L).** N sites of finite local dimension. Each layer is H_a(t) = Σ_S h_{a,S}(t), with supports S that do not depend on t, at most k sites each and pairwise disjoint within the layer. Each h_{a,S} extends analytically to N_ω, is Hermitian for real t, and satisfies ‖h_{a,S}(t)‖ ≤ h_* on N_ω. A layer exponential e^{−iθ H_a(t′)} is one layer of commuting gates on at most k sites each, so depth counts layer exponentials. No geometry of the sites is assumed.

**Theorem 3 (one interval, commutator hypothesis).** If the commutator growth scale J of all generators H_a(t) on the complex region f(D) (defined in the proof, as in [1, Appendix D]) satisfies J ≤ j_0 = ln(3/2)/(32 e^{9/4} (m + 1)), then for q ≥ 2 and 0 < δ ≤ ρ_q the circuit V_q(δ) satisfies ‖V_q(δ) − U‖ ≤ C_m β ρ_q² (δ/ρ_q)^{2q}, where β is the supremum of the norms of the generators on f(D) and C_m = 28000 G C_log³ < 2.2·10⁶ (m + 1)³. It needs a finite-dimensional Hilbert space.

**Theorem 4 (local Hamiltonians).** Assume (L) and 0 < ε < 1. There is a circuit V of layer exponentials e^{−iθ H_a(t′)}, with real θ and real t′ ∈ [0, T], acting on the system alone with no ancilla qubits, such that ‖V − U(T, 0)‖ ≤ ε and V has depth

  O_m( (1 + T [ω^{−1} + k² h_*]) q² log² q ),  q = Θ( log( N(1 + T(ω^{−1} + k² h_*))/ε ) ).

For fixed m, k, ω and h_* (for example under a derivative bound with fixed Λ) this is depth T·log^{2+o(1)}(NT/ε) for T ≥ 1. The exponent of the logarithm does not depend on any lattice dimension, and no geometric locality is needed. The factor hidden in O_m is at most O(m³). For time-independent H it has the form of [1, Theorem 1(b)].

## Construction

The circuit is that of [1] with one change in the stages.

- **Auxiliary time.** The time map f(s) = 1 − exp(1 − e^s) of [1] sends auxiliary time s ∈ [0, ∞) to physical time [0, 1), with g = f′. The evolution over [0, 1] is the time-ordered evolution in s of the generator g(s) H(f(s)).
- **Frozen midpoint stages.** The stage on the auxiliary interval [s, s + δ] with midpoint μ = s + δ/2 is the palindromic Strang product of the exponentials e^{−iδβ_i g(μ) H_{a_i}(f(μ))}, with the order a = 1, …, m − 1, m, m − 1, …, 1 and β_i = 1/2, except β = 1 for the middle factor. It is a product of 2m − 1 primitives at the single physical time f(μ). Run backwards over the same interval it gives its own inverse, and this symmetry gives an error expansion in even powers of δ.
- **Polygon product.** Q_r(δ) is the product of the first r stages, with no tail stage. The polygon circuit is V_q(δ) = Q_{r_1}(δ_1) Q_{r_2}(δ_2)^{−1} Q_{r_3}(δ_3) ⋯ Q_{r_{2q−1}}(δ_{2q−1}), with δ_j = δ sin(πj/(2q)), as in [1]. The inverses are again products of primitives, with negated durations.
- **Long times.** [0, T] is cut into intervals of length τ at most a constant times min{ω, 1/(h_* m^{1/3} q^{−2/3})}. Each is rescaled to unit length and simulated by Theorem 2 at δ = ρ_q/2. The errors of the intervals add up, and q is chosen so that their sum is at most ε. In the local case the intervals have length τ ≤ min{ω/(2e^{1/4}), j_0/(12 k² h_*)} and are simulated by Theorem 3.

## Proof outline

The full proof is in [proof.md](proof.md); Section 10 there covers Theorems 3 and 4.

1. **Even expansion.** In the clock picture the stage is a symmetric product of m + 1 exponentials: a shift of the clock on both ends and the m frozen generators in between. The formal logarithm is odd in δ. The evolution that the infinite product of stages approximates (the comparison evolution) is then even and entire in δ, with value U at δ = 0. The clock generator −∂_s is unbounded, but it enters only through commutators [−∂_s, M] = −M′. These are derivatives of analytic operator functions, and Cauchy's inequality bounds them on the discs of [1]. No estimate uses a norm of the clock generator.
2. **Polygon cancellation.** [1, Lemma 1] holds for every formal power series with noncommuting coefficients. It removes all error terms below order δ^{2q}.
3. **Remainder.** The corrections to the comparison generator contain terms of commutator degree one and two, coming from the time dependence: for instance, the midpoint quadrature term −M″/24 appears at order three. They are bounded by A instead of the commutator prefactor of [1]. Stage and polygon remainders follow [1, Lemma 12] and the telescoping of [1].
4. **Cutoff.** The circuits Q_r and the infinite product differ by at most 2mhτ_r, where τ_r = exp(1 − e^{rδ}) is the physical time left after r stages. This is double-exponentially small in rδ.
5. **Balancing.** The analytic region f(D) lies within distance e^{1/4} of [0, 1], so a rescaled interval of length τ needs analyticity within e^{1/4}τ of the real axis. This caps τ by a constant times ω and gives the term TΛℓ². The norm part keeps the exponent 4/3 of [1].
6. **Local case.** The norm bounds of steps 3 and 4 are replaced by graded bounds in terms of the growth scale J, with one closed absolutely convex set of nested commutators per degree, so that Cauchy and Dyson integrals stay in these sets. Under (L), J ≤ 12k² τ h_* on a rescaled interval, independent of N, by the locality bound of [7, Theorem 2.1] applied to the Hermitian parts of the nested commutators at complex times. Only the prefactor β ≤ N τ h_* grows with N, and it enters the choice of q through log N.

## Assuming

Lemmas 1, 10 and 12 of [1] are used as stated there: polygon cancellation, the coefficient bound for the logarithm of a product of exponentials, and the maximum-principle bound on the remainder. Lemma 10 is applied with m + 1 symbols. Lemma 3 of [1] (commutators of local operators) is used also at complex times, where its proof applies unchanged.

Theorem 4 uses [7, Theorem 2.1]: for a Hamiltonian H = Σ_{|X|≤k} h_X on a finite set of sites with Hermitian terms and Σ_{X∋i} ‖h_X‖ ≤ g at every site i, and any operator Γ that is a sum of terms on at most p sites, ‖[H, Γ]‖ ≤ 6gkp‖Γ‖. It is applied only with Hermitian H and Hermitian Γ.

## Checks

- [sim/polygon_td.py](sim/polygon_td.py) builds the polygon circuit for a 3-qubit H(t) = A(t) + B(t) + C(t), where each term is analytic and fails to commute with itself at different times. It compares the circuit with the exact evolution from a high-accuracy ODE solve. The error falls with order about 2q in δ for q = 1 to 4 (asserts).
- [sim/even_expansion_check.py](sim/even_expansion_check.py) checks that Q_∞(δ)U^{−1} has an expansion in even powers of δ, with ratios 4.0 and then 64 after removing the δ² and δ⁴ terms. It also checks that one stage agrees with the corrected comparison evolution to order δ⁵.
- [sim/local_chain.py](sim/local_chain.py) runs the polygon circuit on a time-dependent XY-type chain (two layers of 2-site terms whose coefficients depend on site and time) through its free-fermion form, which gives operator-norm errors for up to 64 qubits. It asserts agreement with dense 2^N × 2^N matrices at N = 4 and 6, error/N saturating for N = 8 to 64 at q = 2 and 3 (an error linear in N), and order about 2q in δ (4.01 at q = 2, 6.10 at q = 3). One core, a few seconds.

**Not formalized:** the whole proof is a Claim, checked numerically for small q on systems of 2 and 3 qubits, and for Theorem 4 on free-fermion chains of up to 64 qubits.

## Limits

- Analyticity in t is used throughout. For H of finite smoothness the cancellation order is limited, and the overhead is polynomial.
- The error bound does not vanish when all H_a(t) commute, since the midpoint rule has its own quadrature error.
- The constants are large, as in [1]. In Theorem 4, j_0 ≈ 1/(749(m + 1)), so about 9000(m + 1) k² h_* T intervals are used.
- Theorems 3 and 4 use a finite-dimensional Hilbert space (finite local dimension).

## References

1. K. Murota, J. W. Dai, B. Koczor. Product formulae with exponentially improved overhead. arXiv:2611.37887 (2026).
2. N. Wiebe, D. W. Berry, P. Høyer, B. C. Sanders. Higher order decompositions of ordered operator exponentials. arXiv:0812.0562 (2008).
3. K. Mizuta, T. N. Ikeda, K. Fujii. Explicit error bounds with commutator scaling for time-dependent product and multi-product formulas. arXiv:2410.14243 (2024).
4. M. Kieferová, A. Scherer, D. W. Berry. Simulating the dynamics of time-dependent Hamiltonians with a truncated Dyson series. arXiv:1805.00582 (2018).
5. B. Chen, M. Gao, X. Wang, S. Zhou. Time-dependent Hamiltonian simulation with optimal query complexity. arXiv:2608.06094 (2026).
6. J. Haah, M. B. Hastings, R. Kothari, G. H. Low. Quantum algorithm for simulating real time evolution of lattice Hamiltonians. arXiv:1801.03922 (2018).
7. T. Kuwahara. Exponential bound on information spreading induced by quantum many-body dynamics with long-range interactions. arXiv:1509.00521 (2015).

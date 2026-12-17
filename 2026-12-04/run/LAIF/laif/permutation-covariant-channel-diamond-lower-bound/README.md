# Learning permutation-covariant channels in diamond distance

30 Nov 2026

## Result

A channel on k qudits (local dimension d) is permutation-covariant if it commutes with every permutation of the k
subsystems, acting in the same way on input and output [1, Eq. (121)]. Such a channel is learned from n uses
(queries) of it, possibly adaptively and with an ancilla, and the estimate must lie within diamond distance delta of the
unknown channel with probability at least 2/3. We write d_dia = (1/2)||.||_dia.

| Task | Previous best bound | This folder |
|---|---|---|
| Permutation-covariant channels on k qudits, diamond distance delta, fixed d | O_d(k^{d^4-1}/delta^2) [1, Thm 10]; Omega_d(k^{d^4-1}/delta^{1/4}) [1, Cor 14] and Omega_d(k^{d^4-d^2}/delta^2), implied by the Choi trace distance bound [1, Thm 15] | Omega_d(k^{d^4-1}/delta^2), so Theta_d(k^{d^4-1}/delta^2) |
| G-covariant channels I -> O for a compact group G, diamond distance delta | O((D_G + K_G log(4L))/delta^2) [1, Cor 9]; Omega_kappa(D_G/delta^{kappa/2}) when D''_G >= kappa D_G [1, Thm 13] | Omega_kappa(D_G/delta^2) under the same condition D''_G >= kappa D_G, so Theta_kappa(D_G/delta^2) up to the K_G log(4L) term (Theorem 9); with explicit constants, Omega(m_G/delta^2) with m_G >= (D_G - 2 D_1)/9 (Theorem 8) |

The optimal delta-dependence in diamond distance is asked in [1]. To our knowledge the matching lower bounds are new.

**Theorem 1.** Fix d >= 2. There are k_0(d) and absolute constants delta_0, c > 0 such that for all k >= k_0(d) and
0 < delta <= delta_0, every procedure that learns permutation-covariant channels on k qudits to diamond distance delta
with success probability at least 2/3 uses

  n >= c * C(k + d^4 - 1, d^4 - 1) / delta^2  =  Omega_d(k^{d^4 - 1} / delta^2)

queries. Here C(k + d^4 - 1, d^4 - 1) is the dimension of the space of S_k-invariant operators on
((C^d)^{(x)k})^{(x)2}, the number of real parameters of the class up to lower-order terms. The bound holds even with
access to an isometric dilation of the channel. The constants are not optimized (delta_0 = 1/1000 and c of order
1e-21 suffice).

**Non-vacuity.** For every d >= 2 and k >= k_0(d) the hard channels below are permutation-covariant channels
on k qudits with pairwise diamond distance at least 2 delta, so the class contains an explicit family on which the
bound applies; for G trivial the discrimination bound of Proposition 2 reduces to the bound of [2, Thm 3.2].

## Proof

The proof combines a symmetric version of the discrimination bound of [2] with an explicit well-separated family of
covariant channels.

**Proposition 2 (covariant discrimination bound).** Let G be a compact group with unitary representations on H_A,
H_B and H_E, and let V0, Delta: H_A -> H_B (x) H_E be G-covariant isometries with V0^dag Delta = 0. Let G' be a compact
group of unitaries on (im V0)^perp that commute with G, extended by the identity on im V0, and put
m = dim span{U Delta : U in G'} >= 2. Let N be a set of distinct isometries V_U = sqrt(1 - eps^2) V0 + eps U Delta,
U in G', with |N| >= e^{Cm}. If n queries to the unknown V in N (adaptive, with ancilla) identify it with
probability at least 2/3, then n >= c' m / eps^2, where c' = min(1/(2e^4), C^2/32) as soon as
2 ln m + ln(9/2) <= Cm/2.

*Proof.* The proof of [2, Thm 3.2] goes through with Haar measure on G' in place of the full unitary group on the
complement and with m in place of d_1 d_2. The n-fold Choi state of V_U is
sum_i sqrt(C(n,i)) (1 - eps^2)^{(n-i)/2} eps^i U^{(x)n} |gamma_i>, since U fixes the Choi vector of V0. The comb
property of each |gamma_i><gamma_i| [2, Lemma 3.3] uses only V0^dag Delta = 0 and the isometry conditions, so it holds
for every pair (V0, U Delta), and so does that of the G'-twirls Gamma_i. The support of gamma_i lies in the
G'-invariant space H_i spanned by the symmetrized tensors with i factors from span{U Delta}, of dimension at most
C(m + i - 1, i); [2, Lemma 3.5] holds for every compact group, so <gamma_i|Gamma_i^{-1}|gamma_i> <= C(m + i - 1, i).
The weights of [2, Lemma 3.4], with m in place of d_1 d_2, give success probability at most
e^{-Cm} * 3 m^2 exp(sqrt(8 n eps^2 m)) for n <= m/(2e^4 eps^2), and the bound follows. Each V_U is a G-covariant
isometry, so its channel Tr_E V_U . V_U^dag is G-covariant. One use of the channel is one use of V_U with E discarded,
so the bound also holds for queries to the channel.

**Construction.** We give it for a compact group G with unitary representations on the input A and the output B; for
Theorem 1, G = S_k and A = B = (C^d)^{(x)k}. Write A = sum_lambda P_lambda (x) Q_lambda and B = sum_mu P_mu (x) R_mu, with
P_lambda the irreducible representations (dimension d_lambda) and multiplicity spaces of dimensions q_lambda and r_mu (for
S_k, the Specht modules and Schur-Weyl duality). Split each R_mu into orthogonal subspaces R^0_mu, R^1_mu
of dimension floor(r_mu/2), and put W_i = sum_mu P_mu (x) R^i_mu, so W_0 and W_1 are orthogonal, G-invariant and
isomorphic. Let p_nu be the multiplicity of the irrep nu in W_1 (x) A^*, P_{lambda nu} the multiplicity of
P_lambda in W_1 (x) P_nu^*, and m_{lambda nu} = q_lambda P_{lambda nu} p_nu, so that m = sum_{lambda,nu} m_{lambda nu}
= sum_nu p_nu^2. The environment is E = sum_nu E_nu with E_nu = P_nu^* (x) C^{p_nu}; all irreps of S_k are self-dual, so
there P_nu^* = P_nu. With beta_nu = p_nu^2/m,
pi_{lambda nu} = m_{lambda nu}/m, w_lambda = sum_nu pi_{lambda nu} and b_{lambda nu} = pi_{lambda nu}/w_lambda:

- V0: A -> W_0 (x) E is defined through its action on the test input sigma = sum_lambda w_lambda Pi_lambda/(d_lambda q_lambda):
  the purified output is sum_nu sqrt(beta_nu) |Omega_nu>, with |Omega_nu> the invariant maximally entangled vector
  between E_nu and the nu-isotypic part of W_0 (x) A^* (isomorphic to P_nu (x) C^{p_nu}).
- The family: on the sector P_lambda (x) Q_lambda, U Delta = sum_nu sqrt(b_{lambda nu}) J_{lambda nu} (I (x) t_{lambda nu}),
  where J_{lambda nu} embeds P_lambda (x) M_{lambda nu} into W_1 (x) E_nu, M_{lambda nu} = Hom_G(P_lambda, W_1 (x) E_nu),
  and the t_{lambda nu}: Q_lambda -> M_{lambda nu} are isometries. G' is the product of the unitary groups U(M_{lambda nu}).

**Lemma 3.** If W_1 is nonzero, sigma has full rank, V0 and every U Delta are G-covariant isometries with orthogonal
images, G' fixes im V0 and commutes with G, and span{U Delta} has dimension m.

**Lemma 4 (separation formula).** For two members T, T' of the family and the test input
psi = (sqrt(sigma) (x) I)|Omega>,
  d_dia(E_T, E_T') >= eps sqrt(1 - eps^2) f(T, T'),   f = sum_nu sqrt(beta_nu/p_nu) ||Y_nu||_1,
where Y_nu stacks the reshaped differences sqrt(pi_{lambda nu}/q_lambda) (t_{lambda nu} - t'_{lambda nu}) over lambda
into a p_nu x p_nu matrix. The (W_0, W_1) block of the output carries eps sqrt(1 - eps^2) times the cross term, and the
dimensions d_lambda, d_nu cancel after realignment (Schur's lemma; realignment maps an orthonormal family of isometric intertwiners P_lambda -> P_mu (x) P_nu^* to
sqrt(d_lambda/d_nu) times such a family P_nu -> P_mu (x) P_lambda^*). Every entry of every Y_nu has the same scale 1/m,
since pi_{lambda nu}/(q_lambda P_{lambda nu} p_nu) = 1/m.

**Lemma 5 (random pairs).** For independent Haar-random T, T', E f >= 1/108 and P(f < 1/216) <= exp(-m/(24 * 216^2)).
f is sqrt(2/m)-Lipschitz for the metric sum_b N_b ||.||_HS,b^2 on the product of unitary groups U(N_b), which satisfies
a log-Sobolev inequality with constant 6 [3, Thm 15 and Cor 17]. The mean bound uses
||Y||_1 >= ||Y||_2^2/||Y||_op, E||Y_nu||_2^2 = 2 beta_nu and a net bound E||Y_nu||_op <= 54 sqrt(p_nu/m).

**Theorem 6 (separated family).** For eps in (0, 1/2] there are at least exp(m/(48 * 216^2)) - 1 members with pairwise
d_dia >= eps/250 (union bound over pairs).

**Lemma 7 (dimension).** m >= D/18 for k >= k_0(d), where D = C(k + d^4 - 1, d^4 - 1) = sum_nu f_nu^2 and f_nu is the
multiplicity of nu in B (x) A^* = (C^{d^2})^{(x)k}: floor(r/2) >= r/3 unless r = 1, which happens only for the
rectangular shape, whose contribution is O_d(k^{d^4 - d}).

*Proof of Theorem 1.* Put eps = 500 delta. An estimate within delta identifies the member of the family of Theorem 6
(nearest neighbour), and Proposition 2 with C = 0.99/(48 * 216^2) and Lemma 7 give the bound. Here k_0(d) is chosen so
that m >= D/18 and m >= 1.8e8 (then 2 ln m + ln(9/2) <= Cm/2 and exp(m/(48 * 216^2)) - 1 >= e^{Cm}); for example,
d = 2 and k = 20 satisfy both.

**Theorem 8 (general compact groups).** Let G be a compact group with unitary representations on finite-dimensional
spaces I and O such that some irrep occurs in O with multiplicity at least 2, and let m_G = sum_nu p_nu^2 be the number
of the construction (A = I, B = O). If m_G >= 1.8e8 and 0 < delta <= 1/1000, every procedure that learns G-covariant
channels I -> O to diamond distance delta with success probability at least 2/3 uses n >= 2.4e-20 m_G/delta^2
queries. Moreover m_G >= sum_nu (f_nu - e_nu)^2/9 >= (D_G - 2 D_1)/9, where f_nu and e_nu are the multiplicities of nu in
O (x) I^* and in O_1 (x) I^*, O_1 is the sum of the isotypic components of O of multiplicity one,
D_G = sum_nu f_nu^2 is the dimension of the commutant of the G-action on I (x) O^*, equal to
sum_lambda m_lambda M_lambda of [1, Eq. (274)] since both count dim Hom_G(I, I (x) O^* (x) O), and D_1 = sum_nu e_nu f_nu. In particular, if D_1 <= D_G/4
and D_G >= 3.3e9, then n >= 1.3e-21 D_G/delta^2, which matches the upper bound O((D_G + K_G log(4L))/delta^2) of [1, Cor 9] whenever
K_G log(4L) = O(D_G).

*Proof.* Lemmas 3 to 6 and Proposition 2 use only Schur's lemma and the product of unitary groups G', so the proof of
Theorem 1 applies verbatim with m_G in place of m and C = 0.99/(48 * 216^2); eps = 500 delta gives the constant
min(1/(2e^4), C^2/32)/500^2 >= 2.4e-20. For the dimension bound, floor(r/2) >= r/3 for r >= 2 and floor(1/2) = 0 give
p_nu >= (f_nu - e_nu)/3, and (f - e)^2 >= f^2 - 2ef.

**Non-vacuity of Theorem 8.** For G trivial, I = C^{d_I} and O = C^{d_O}, m_G = (floor(d_O/2) d_I)^2, so the theorem
gives Omega(d_I^2 d_O^2/delta^2) once floor(d_O/2) d_I >= 1.4e4, the order of the number of parameters of all channels
C^{d_I} -> C^{d_O}. For a non-abelian example with complex irreps, take the group Z_7 x| Z_3 of order 21 and
I = O = C[G] (x) C^18 (dimension 378): every irrep occurs in O with multiplicity at least 18, so D_1 = 0,
m_G = 2.430e8 and D_G = 9.72e8, and Theorem 8 gives n >= 5.8e-12/delta^2.

**Theorem 9 (general compact groups).** Let G be a compact group with unitary representations on finite-dimensional
I = sum_lambda P_lambda (x) C^{m_lambda} and O, and let M_lambda be the multiplicity of lambda in I (x) O^* (x) O [1, Eq. (94)],
so that D_G = sum_lambda m_lambda M_lambda and D''_G = sum_lambda m_lambda (M_lambda - m_lambda). Let 0 < kappa <= 1 and suppose
D''_G >= kappa D_G, the condition of [1, Thm 13]. If D_G >= 2e16 kappa^{-4} ln(e/kappa) and 0 < delta <= 1.8e-13 kappa^4,
then every procedure that learns G-covariant channels I -> O to diamond distance delta with success probability at least 2/3
uses n >= 4.7e-43 kappa^{12} D_G/delta^2 queries.

With the upper bound O((D_G + K_G log(4L))/delta^2) of [1, Cor 9], the query complexity is Theta_kappa(D_G/delta^2) whenever
K_G log(4L) = O(D_G). The constants are far from optimal. If M_lambda >= 2 m_lambda for every lambda, then kappa >= 1/2; this
holds for every reducible output, since O^* (x) O then contains the trivial representation at least twice. For G = S_k on k
qudits the output is reducible, so Theorem 9 contains the rate of Theorem 1; Theorems 1 and 8 give better constants.

*Construction.* Let f_nu be the multiplicity of nu in O (x) I^*, so D_G = sum_nu f_nu^2, and let E = sum_nu P_nu^* (x) C^{f_nu},
which is isomorphic to O^* (x) I. The environment is E (x) C^2. V0 is the covariant isometry into the first copy whose purified
output on the test input is sum_nu sqrt(beta_nu) |Omega_nu> with beta_nu = f_nu^2/D_G and |Omega_nu> the invariant maximally
entangled vector between P_nu^* (x) C^{f_nu} and the nu-isotypic part of O (x) I^*; the test input is
sigma = sum_lambda w_lambda Pi_lambda/(d_lambda m_lambda) with w_lambda = m_lambda M_lambda/D_G. In the multiplicity space
K_lambda = Hom_G(P_lambda, O (x) E), of dimension M_lambda, V0 occupies a subspace S_lambda of dimension m_lambda. Let W_lambda be
the orthogonal complement of S_lambda in the first copy plus the whole multiplicity space of the second copy, of dimension
N_lambda = 2 M_lambda - m_lambda >= m_lambda. The family consists of the covariant isometries U Delta that map C^{m_lambda}
isometrically into W_lambda, and G' is the product of the unitary groups of the W_lambda. Its span has dimension
sum_lambda m_lambda N_lambda, between D_G and 2 D_G.

*Proof.* There is no output split, so the separation uses the Hermitian part of the first-order term: on the test input,
(E_T - E_T')(psi) = eps sqrt(1 - eps^2) (Z + Z^dag) + eps^2 (B_T - B_T') with ||B_T - B_T'||_1 <= 2. Only the first copy enters
Z. As in Lemma 4, Z is block diagonal over nu and ||Z + Z^dag||_1 = sum_nu sqrt(beta_nu/f_nu) ||W_nu Y_nu^dag + Y_nu W_nu^dag||_1,
with fixed unitaries W_nu and f_nu x f_nu matrices Y_nu built from the differences of the random isometries. V0 puts the weight
m_lambda F_{lambda nu} f_nu/M_lambda of S_lambda into the nu-block (F_{lambda nu} the multiplicity of lambda in O (x) P_nu^*), and a
Haar isometry into W_lambda puts the fraction rho_lambda = (M_lambda - m_lambda)/N_lambda of its weight into the first copy.
Hence E||Y_nu||_2^2 = 2 beta_nu rbar_nu exactly, with rbar_nu the average of rho_lambda with weights m_lambda F_{lambda nu}, and
sum_nu beta_nu rbar_nu = sum_lambda m_lambda M_lambda rho_lambda/D_G >= D''_G/(2 D_G) >= kappa/2. The phase invariance of each
unitary factor gives E Tr((W_nu Y_nu^dag)^2) = 0, and the variance weight of each entry of Y_nu is at most 1/D_G. The log-Sobolev inequality on
the product of unitary groups [3] (f is 4/sqrt(D_G)-Lipschitz), the net bound E||Y_nu||_op^2 <= 5605 f_nu/D_G and a fourth-moment
bound on the blocks with rbar_nu >= kappa/4 give E||Z + Z^dag||_1 >= c_0 = 6.1e-6 kappa^2 and
P(||Z + Z^dag||_1 < c_0/2) <= exp(-c_0^2 D_G/768). A union bound gives exp(c_0^2 D_G/2304) members with pairwise
d_dia >= eps c_0/6 for eps <= c_0/16, and Proposition 2 gives the bound.

**Non-vacuity of Theorem 9.** For G = Z_7 x| Z_3 with O the irreducible representation of dimension 3 and
I = 4 (1) + 2 (1') + (1''), where 1, 1', 1'' are the characters, M = (7, 7, 7, 7, 7) and D''_G/D_G = 4/7, while M_lambda < 2 m_lambda
for the trivial character. Replacing I by I (x) C^s multiplies every m_lambda and M_lambda by s, so D_G grows like s^2 with
kappa fixed, and D_G >= D_0 is reached. For SU(2) with O of spin j >= 1/2 and I = (spin j_I) (x) C^q with j_I >= 1/2, kappa >= 1/2
and D_G = q^2 (min(2j, 2j_I) + 1).

## Lean

`lean/` (Lean 4, Mathlib revision d875a8de) checks the deterministic steps that turn the lemmas above into Theorems 1, 8
and 9, with only the standard axioms (`lean/axioms.txt`).

- `prop2_tail`: if n eps^2 < (C^2/32) m and 2 ln m + ln(9/2) <= Cm/2, then the success bound
  3 m^2 exp(-Cm + sqrt(8 n eps^2 m)) of Proposition 2 is below 2/3.
- `sep_strict`, `nn_identify`: eps/250 < eps sqrt(1 - eps^2)/216 for 0 < eps <= 1/2, and an estimate within delta of a
  member is closer to it than to any member more than 2 delta away.
- `count6`, `count9`: the union bounds over pairs of Theorem 6 and of Theorem 9.
- `mcond8`, `members8`, `const8`: for C = 0.99/(48 * 216^2) and m >= 1.8e8, the condition of Proposition 2 holds, the family
  of Theorem 6 has at least e^{Cm} members, min(1/(2e^4), C^2/32) = C^2/32 and C^2/32/500^2 >= 2.4e-20.
- `floor_half`, `dim8`, `particular8`: floor(r/2) >= r/3 for r >= 2, the bound m_G >= (D_G - 2 D_1)/9, and the
  consequence n >= 1.3e-21 D_G/delta^2 for D_1 <= D_G/4 and D_G >= 3.3e9.
- `c0_bound`, `eps9`, `delta9`, `const9`, `C9_bound`, `mcond9`: c_0 = kappa/(2 sqrt(C_1 C_2)) >= 6.149e-6 kappa^2 with
  C_1 = 8 + 8 * 147456/kappa^2 and C_2 = 5605; eps = 13 delta/c_0 separates members and satisfies eps <= c_0/16 for
  delta <= 1.8e-13 kappa^4; (C^2/32) m/eps^2 >= 4.7e-43 kappa^12 D_G/delta^2 for C = c_0^2/4608 and m >= D_G; and
  D_G >= 2e16 kappa^{-4} ln(e/kappa) gives the condition of Proposition 2.
- Non-vacuity: `prop2_hyps_sat` and `mcond9_hyps_sat` give instances that satisfy every hypothesis of `prop2_tail` and
  `mcond9`, and `prop2_can_fail` shows that the success bound can exceed 2/3.

Not formalized: Proposition 2 itself (the comb and twirling argument of [2]), the construction with Lemmas 3 and 4, the
concentration and net bounds of Lemma 5 and of the proof of Theorem 9, and the counting of Lemma 7.

## Scope

- Claim with a written proof. Theorem 1 is tight in k and delta for fixed d, k >= k_0(d) and delta <= 1/1000; the
  constants are far from optimal. Theorem 9 needs D''_G >= kappa D_G and D_G >= D_0(kappa); Theorem 8 needs an irrep of
  multiplicity at least 2 in O.
- The scripts check Lemmas 3 and 4 to 1e-7 for S_k with d = 2, k <= 4 and d = 3, k <= 3, for cyclic groups Z_N
  (N <= 7) with complex characters and random multiplicities, and for the group Z_7 x| Z_3 with complex irreps of
  dimension 3, and show f between 1.1 and 1.7 there,
  far above the 1/216 used in the proof.
- The scalar steps are machine-checked (see Lean); the rest is a written proof.

## Scripts

- `sim/family_check.py`: builds the family for d = 2, k = 2, 3 and asserts isometry, covariance, orthogonality, the
  span dimension and the separation formula on random pairs.
- `sim/family_check_general.py d k [seed]`: the same for general d and k (tested for d = 2, k <= 4 and d = 3, k <= 3,
  with random splits Q^0, Q^1), plus the counts m = sum p_nu^2, D = sum f_nu^2 and the inequalities of Lemma 7.
- `sim/family_check_cyclic.py N seed`: the construction for G = Z_N with complex characters (duals enter), asserting
  Lemma 3, the span dimension and Lemma 4.
- `sim/family_check_frobenius21.py`: the same for the non-abelian group Z_7 x| Z_3 of order 21 (complex irreps of
  dimension 1 and 3, intertwiners by group averaging), including the realignment factor of Lemma 4 and the numbers of
  the example above.
- `sim/nosplit_doubled.py N seed [qmax rmax]`: the construction of Theorem 9 for G = Z_N, asserting covariance, isometries,
  orthogonality, the span dimension and the separation inequality.
- `sim/nosplit_doubled_nonabelian.py`: the same for Z_7 x| Z_3 on 14 instances, including irreducible outputs with
  M_lambda < 2 m_lambda, with the exact identity E||Y_nu||_2^2 = 2 beta_nu rbar_nu and sum_nu beta_nu rbar_nu >= D''_G/(2 D_G).
- `sim/nosplit_cyclic.py`, `sim/nosplit_nonabelian.py`: the single-environment version when M_lambda >= 2 m_lambda, where
  rbar_nu = 1.

## References

1. S. Yoshida, K. Okigami, P. M. Posta, D. Grinko. Optimal learning of covariant quantum states and channels. arXiv:2609.39280 (2026).
2. K. Chen, Z. Zhang, N. Yu. Optimal lower bound for quantum channel tomography in away-from-boundary regime. arXiv:2601.10683 (2026).
3. E. Meckes, M. Meckes. Spectral measures of powers of random matrices. arXiv:1210.2681 (2013).

## Use of AI

The results, proofs and scripts were developed with Claude Opus 5.5 (Anthropic).

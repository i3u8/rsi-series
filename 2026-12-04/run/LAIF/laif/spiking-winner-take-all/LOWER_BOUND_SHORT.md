# Lower bounds for winner-take-all with a fixed number of auxiliary neurons at every stability time

Date: 30 Nov 2026.

## Result

In the stochastic spiking network model of [1], networks with simple outputs need the following
convergence times tc for winner-take-all on n inputs at failure probability 1/2, for every stability time
ts >= 1 (and already for reaching a valid output configuration once). Sections 1 to 5 and 7 treat identical outputs
with explicit constants; Section 6 removes this assumption for the bounds of Sections 1 to 5. The first row needs two inhibitors that read only the
number of firing outputs (assumptions (I) and (S) below, as in a symmetric network), and its constant 30 is for
identical outputs; the other rows hold for all simple networks in the sense of [1], Def. 4.1:

| Quantity | Previous best bound | Here |
|---|---|---|
| Symmetric networks with two inhibitors, short stability time | lower bound Omega(log n / log log n) for ts >= 32 ln n ln 2tc [1], conjectured in [1] for ts = O(1); upper bound O(sqrt(log n)) at ts = 1 ([SQRT_TIME.md](SQRT_TIME.md)) | lower bound sqrt(ln n) / (30 (ln ln n)^{3/2}) for every ts >= 1, so, given the upper bound of [SQRT_TIME.md](SQRT_TIME.md), Theta(sqrt(log n)) at ts = 1 up to the factor (log log n)^{3/2} |
| Two auxiliary neurons of any type and any wiring among them, simple outputs | in the related model of [2] (inhibitors fire after the outputs within a round; identical outputs, inhibitors not connected to each other; expected time): Omega(log n / log log n) | lower bound c (ln n / ln ln n)^{1/3}, and c sqrt(ln n / ln ln n) when the second largest survival probability among the three patterns other than a pattern with the largest start probability is at least 1/(3 tc) (Section 7, identical outputs) |
| One auxiliary neuron, simple outputs, any ts | no simple network for ts > 10 tc ln(2tc) / ln n [1]; upper bound O(log n) at ts = 1 (proof sketch in [1]); n^{Omega(1)} in the related model of [2] | lower bound c ln n / ln ln n for every ts >= 1 |
| A auxiliary neurons of any type and wiring, simple outputs, A fixed | in the related model of [2], under the same restrictions: Omega(log log n / log A), with networks of expected time O(A log^{1/A} n) | lower bound c_A (ln n / ln ln n)^{1/(2^A - 1)} |

Status: Claim (written proofs below). Lean: the inequalities behind the binomial tail bounds, the constant
Lambda and the product bound of Lemma 6 (Section 9); the probabilistic argument is not formalized. To our knowledge these bounds have not been stated
before.

The idea. Group the firing outputs by the step at which they started. With all outputs identical, the group
that started at step u and still fires at time t has a binomial size with mean m mu, where m is the number of
firing inputs and mu is a product of one start probability and of survival probabilities, one for each step in
between. The number of different values of mu that can occur within tc steps is polynomial in tc: with two
auxiliary neurons there are four patterns, a group that passes a step of the most favourable pattern is
dominated by the group that starts there, and in a symmetric network the two one-inhibitor patterns cannot both
occur often without such a step. So there is a number m of firing inputs for which every m mu is far from 1,
and then no group has exactly one member while all others have at most one.

## 1. Setting and statements

Model of [1], Section 2. T := tc. Patterns P = (a_1, a_2) in {0,1}^2 are the firing states of the two auxiliary
neurons at one time. For an output with firing input write a_P := pi_1(P) (survival) and b_P := pi_0(P) (start).

Assumptions used.
- (O) Outputs are simple and identical ([1], Def. 4.1 and the third item of Def. 4.2): given the configuration
  at time v, output y_i fires at v+1 with probability pi_s(P_v), s its own state at v, P_v the pattern at
  time v, independently of all other neurons. Outputs are excitatory, so b_P <= a_P for every P.
- (I) Both auxiliary neurons are inhibitory, so pi_0 and pi_1 are nonincreasing in each bit of P. Put
  p_1 := b_(0,0), r := a_(1,0), sigma := a_(0,1), q := a_(1,1).
- (S) Symmetric ([1], Def. 4.2, first two items): for a fixed input X, given the configuration at time s-1 in
  which exactly k outputs fire (outputs with silent input included), a_1 and a_2 fire at time s independently
  with probabilities g_1(k; X), g_2(k; X), nondecreasing in k. Dependence on X is arbitrary (inhibitors may have
  input edges). This uses that there are no edges between auxiliary neurons and no self-loops of auxiliary
  neurons, the reading of Def. 4.2 with u = v included.

X_m is the input in which exactly the first m inputs fire.

**Theorem 1 (two inhibitors, symmetric).** Let n >= 16 and T >= 2. If a network with (O), (I), (S)
solves WTA(n, T, ts, 1/2) for some ts >= 1, then

    ln n <= 2 ln 2 + 592 T^2 ln(32 T) (1 + ln T) (10 ln(T + 4) + 3).                       (*)

Consequently there is n_0 with tc >= sqrt(ln n) / (30 (ln ln n)^{3/2}) for all n >= n_0 (T = 1 is excluded by
Theorem 2).

**Theorem 2 (any two auxiliary neurons).** Assume only (O), two auxiliary neurons of any type with any
wiring (edges between them, self-loops, input edges). If the network solves WTA(n, T, ts, 1/2), n >= 16, then

    ln n <= 2 ln 2 + 8 C(T+2, 3) (10 ln(T + 4) + 3),

so tc >= c (ln n / ln ln n)^{1/3}.

**Corollary 3 (one inhibitor acts as an OR detector).** Assume (O), two auxiliary neurons of any type, and that
for every m in [sqrt n, n]
there is an auxiliary neuron a_j, j = j(m), that fires with probability >= 1 - 1/(8T) at time s whenever at
least one output fired at time s-1, on input X_m. If the network solves WTA(n, T, ts, 1/2), n >= 16, then

    ln n <= 2 ln 2 + 80 C(T+1, 2) (10 ln(T + 4) + 3),

so tc >= c sqrt(ln n / ln ln n). The network E of [SQRT_TIME.md](SQRT_TIME.md) and the network T_{n,gamma} of [1]
satisfy the hypothesis.

**Theorem 4 (one auxiliary neuron).** Assume only (O) and a single auxiliary neuron of any type (a self-loop
and input edges are allowed). If the network solves WTA(n, T, ts, 1/2), n >= 16, then

    ln n <= 2 ln 2 + 4 T (10 ln(T + 4) + 3),

so tc >= c ln n / ln ln n, for every ts >= 1.

**Theorem 5 (any number of auxiliary neurons).** Assume only (O) and A >= 1 auxiliary neurons of any type with
any wiring, and put Q = 2^A, eps = 1/(8 Q C(T+Q, Q)^2), Lambda = 6 ln(1/eps). If the network solves
WTA(n, T, ts, 1/2), n >= 16, then

    ln n <= 2 ln 2 + 2 Q C(T+Q-2, Q-1) ln(4 T Lambda / (eps ln 2)).

For fixed A this gives tc >= c_A (ln n / ln ln n)^{1/(2^A - 1)}. For A = 2 this is Theorem 2, and for A = 1 it is Theorem 4 with a slightly different constant.

Non-vacuity. The hypotheses are satisfiable: E solves WTA(n, tc, 1, 1/2) with tc = O(sqrt(log n)) and satisfies
(O), (I), (S). The conclusion has content: (*) is false for T = 2 once ln n > 3.5 * 10^5, so it excludes
networks, and it is tight in the exponent of ln n by network E.

## 2. Tools

Fix m >= 2, the input X_m, and the initial configuration in which all outputs and all auxiliary neurons are
silent (for one auxiliary neuron read two patterns and N^2 in place of four patterns and N^4). Time v -> v+1 is called step v; it uses the pattern P_v. So P_0 = (0,0). F_t is the set of outputs with
firing input that fire at time t; F_0 is empty. A valid output configuration at time t needs |F_t| = 1, so
solving WTA(n, T, ts, 1/2) implies P[exists t in [1, T]: |F_t| = 1] >= 1/2.

**Coupling.** Take independent uniform variables V_{i,P,l}, i <= m, P a pattern, l >= 1. Let c(v) in
N^4 count the occurrences of each pattern among P_0..P_{v-1} (|c(v)| = v). At step v with P_v = P and
l = c_P(v) + 1, output i fires at v+1 iff V_{i,P,l} <= pi_s(P), s its state at v. P_v and l are determined by
the history up to time v, and V_{i,P,l} has not been used before, so given the history the variables used at
step v are independent uniforms: the law of the execution is the right one. (The randomness of the auxiliary
neurons and of outputs with silent input is separate.)

**Cohorts.** For c, c' in N^4 and a pattern P with c + e_P <= c' let

    A(c, P, c') = { i : V_{i,P,c_P+1} <= b_P and V_{i,P',l} <= a_{P'} for all P' and (c+e_P)_{P'} < l <= c'_{P'} },
    mu(c, P, c') = b_P * prod_{P'} a_{P'}^{(c' - c - e_P)_{P'}}.

The variables involved are distinct, so |A(c,P,c')| ~ Bin(m, mu(c,P,c')) for every fixed triple.
Realized cohorts: A_{u,t} := A(c(u), P_u, c(t)) and mu_{u,t} := mu(c(u), P_u, c(t)) for 0 <= u < t <= T;
mu_{u,t} is b_{P_u} times the product of a_{P_v} over the steps v = u+1..t-1.

**Lemma 1 (cohort identity).** F_t = union of A_{u,t} over 0 <= u < t.

*Proof.* Let i in A_{u,t}. Then V <= b_{P_u} <= a_{P_u} at step u, so i fires at u+1 whatever its state at u.
Each step v in [u+1, t-1] uses the variable V_{i,P_v,l} with l = c_{P_v}(v) + 1, and c(u+1)_{P_v} < l <=
c(t)_{P_v}, so it is <= a_{P_v} and i keeps firing. Hence i in F_t. Conversely let i in F_t and let u < t be
the last time at which i is silent (i is silent at time 0). It starts at step u, so its variable there is
<= b_{P_u}, and it survives the steps u+1..t-1, whose variables are exactly those with indices in
(c(u+1)_{P'}, c(t)_{P'}]. Hence i in A_{u,t}. QED

**Lemma 2 (binomial).** Z ~ Bin(m, mu), m >= 2, lambda = m mu. Then P[Z >= 1] <= lambda and
P[Z <= 1] <= (1 + lambda) e^{-lambda/2}. For 0 < eps <= 0.01 and Lambda := 6 ln(1/eps):
lambda >= Lambda implies P[Z <= 1] <= eps.

*Proof.* Markov; P[Z=0] <= e^{-lambda}, P[Z=1] <= lambda (1-mu)^{m-1} <= lambda e^{-lambda/2}. The function
(1+x) e^{-x/2} decreases for x >= 1, and at Lambda it is (1 + 6 ln(1/eps)) eps^3 <= eps. QED

**Lemma 3 (a bad number of firing inputs).** Let M be a finite set of positive reals, kappa >= 1,
0 < eps <= 0.01, Lambda = 6 ln(1/eps), n >= 16. If |M| ln(2 kappa Lambda / eps) < (ln n)/2 - ln 2, there is an
integer m in [sqrt n, n] such that every mu in M has m mu >= Lambda or m mu <= eps / kappa.

*Proof.* For each mu the set of y = ln x with eps/(2 kappa) < x mu < Lambda is an open interval of length
ln(2 kappa Lambda/eps). These intervals do not cover [ln sqrt n, ln(n/2)], so there is x in [sqrt n, n/2] with
x mu >= Lambda or x mu <= eps/(2 kappa) for all mu. Put m = ceil(x) in [x, 2x]; m <= n. QED

**Proposition 4 (counting).** Let M be a finite set of reals >= 0 and kappa >= 1, both independent of
m. Suppose that for every m in [sqrt n, n] there is an event G with P[G^c] <= 1/8 such that on G, for all
0 <= u < t <= T with A_{u,t} nonempty,
- (direct) mu_{u,t} in M, or
- (dominated) there is v with u < v < t, mu_{v,t} in M and mu_{u,t} <= kappa mu_{v,t}.

Put N_T = 4 C(T+4,4)^2, eps = 1/(8 N_T), Lambda = 6 ln(1/eps). If the network solves WTA(n, T, ts, 1/2), then
|M| ln(2 kappa Lambda/eps) >= (ln n)/2 - ln 2. Moreover ln(2 kappa Lambda/eps) <= 10 ln(T+4) + 3 when
kappa <= 2T/ln 2.

*Proof.* Suppose not, and take m from Lemma 3 (applied to the positive elements of M). For every deterministic
triple tau = (c, P, c') with |c'| <= T define the event B_tau: {|A_tau| <= 1} if m mu_tau >= Lambda,
{|A_tau| >= 1} if m mu_tau <= eps, and the empty event otherwise. By Lemma 2, P[B_tau] <= eps. There are at
most N_T triples.
Let G hold and |F_t| = 1 for some t <= T. By Lemma 1 every |A_{v,t}| <= 1 and some |A_{u,t}| = 1. In the
direct case mu_{u,t} in M, so m mu_{u,t} >= Lambda or <= eps/kappa <= eps, and B_tau holds for
tau = (c(u), P_u, c(t)). In the dominated case, if m mu_{v,t} >= Lambda then B_tau holds for
tau = (c(v), P_v, c(t)), since |A_{v,t}| <= 1; otherwise m mu_{v,t} <= eps/kappa, so m mu_{u,t} <= eps and
B_tau holds for tau = (c(u), P_u, c(t)). Hence
P[exists t <= T: |F_t| = 1] <= P[G^c] + N_T eps <= 1/4 < 1/2, a contradiction.
For the last claim: N_T <= (T+4)^8/144, 1/eps <= (T+4)^8/18, Lambda <= 48 ln(T+4), so
2 kappa Lambda/eps <= 15.4 (T+4)^9 ln(T+4), and ln of this is at most 10 ln(T+4) + 3. Also eps <= 0.01. QED

**Lemma 5 (start probability; this is [1], Lemma 4.4, in a form free of the neuron types).** Let
P° maximize b_P. If the network solves WTA(n, T, ts, 1/2), then b_{P°} >= 1 - 2^{-1/T} >= ln 2/(2T).

*Proof.* On X_1 with all outputs silent at time 0, y_1 is silent at times 1..T with probability at least
(1 - b_{P°})^T, and then no configuration up to T is valid. So (1 - b_{P°})^T <= 1/2. QED

Under (I), P° = (0,0) and b_{P°} = p_1.

## 3. Proof of Theorem 2

Let M = { b_P a^d : P a pattern, d in N^4, d_{P°} = 0, |d| <= T-1 }, kappa = 1/b_{P°} <= 2T/ln 2, G the sure
event. Let u < t. If no step v in [u+1, t-1] has P_v = P°, then mu_{u,t} in M. Otherwise let v be the last
such step: mu_{v,t} = b_{P°} times the product of a over the steps v+1..t-1, which is in M, and mu_{u,t} is at
most that product (all other factors are <= 1), so mu_{u,t} <= mu_{v,t}/b_{P°}. |M| <= 4 C(T+2,3).
Proposition 4 gives the claim. QED

The step that removes one dimension: a cohort that passes a P°-step is dominated, up to the factor
1/b_{P°} <= 3T, by the cohort that starts at that step, and a factor polynomial in T only widens the excluded
window of m by O(log T).

**Proof of Theorem 4.** With one auxiliary neuron there are two patterns, P° and one other pattern Q. Let
M = { b_P a_Q^d : P a pattern, 0 <= d <= T-1 }, |M| <= 2 T, kappa = 1/b_{P°}, and argue as for Theorem 2; the
number of triples is at most N_T. QED

**Proof of Theorem 5.** There are Q patterns, and the count vectors lie in N^Q. The coupling, Lemma 1, Lemma 2,
Lemma 3 and Lemma 5 do not depend on the number of patterns. In Proposition 4 the number of triples is at most
Q C(T+Q, Q)^2, so with eps and Lambda as in the statement (eps <= 0.01) the same proof gives
|M| ln(2 kappa Lambda/eps) >= (ln n)/2 - ln 2. Take M = { b_P a^d : P a pattern, d in N^Q, d_{P°} = 0,
|d| <= T-1 } with |M| <= Q C(T+Q-2, Q-1), kappa = 1/b_{P°} <= 2T/ln 2 and G the sure event, as in the proof of
Theorem 2. For fixed Q the right side is O(T^{Q-1} ln T). QED

## 4. Proof of Theorem 1

By Section 3 it remains to control, inside a window of steps without a (0,0)-step, the numbers i of
(1,0)-steps ("W"), h of (0,1)-steps ("Md") and j of (1,1)-steps. Then mu = b_P q^j r^i sigma^h.

**Lemma 6 (W-steps times Md-steps).** Assume (S), T >= 2, fix m, and let l0 = ln(32T),
K = 74 T l0. There is an event G with P[G^c] <= 1/8 on which every set of consecutive steps
[v+1, t-1], 0 <= v < t <= T, that contains no (0,0)-step satisfies (i+1)(h+1) <= K.

*Proof.* Let D_j(k) = 1 - g_j(k; X_m), nonincreasing in k in {0..n}. For a step s >= 1 its *count* is the
number k_{s-1} of outputs firing at time s-1. Given the configuration at time s-1 with count k:
P[W] = (1-D_1(k)) D_2(k), P[Md] = D_1(k)(1-D_2(k)), P[(0,0)] = D_1(k) D_2(k).
Let rho = 2.5 l0/(e^2 T) (<= 1 for T >= 2) and c_0 = max{c : D_1(c) D_2(c) >= rho}, or c_0 = -1 if there is
none. Put A = D_1(c_0), B = D_2(c_0) (A = B = 1 if c_0 = -1) and A' = D_1(c_0+1), B' = D_2(c_0+1)
(A' = B' = 0 if c_0 = n). So A' <= A, B' <= B, A B >= rho, A' B' < rho.
- E1: no (0,0)-free window contains N_1 := ceil(l0/B) Md-steps of count <= c_0. Call a step of count <= c_0
  at which a_1 is silent a trial. Given the past and that a_1 is silent, a_2 is silent with probability
  D_2(k) >= B, by independence of the two neurons. Md-steps of count <= c_0 inside one (0,0)-free window are
  consecutive trials at all of which a_2 fired. For each of at most T first trials, N_1 consecutive trials
  with a_2 firing have probability <= (1-B)^{N_1} <= e^{-l0}. So P[E1 fails] <= T e^{-l0} = 1/32.
- E3: the same with the neurons exchanged: no (0,0)-free window contains N_3 := ceil(l0/A) W-steps of count
  <= c_0. P[E3 fails] <= 1/32.
- E2: the number of W-steps of count > c_0 among the steps 1..T-1 is below x_2 := ceil(max(e^2 T B', ln 32)).
  Each step is such a W-step with conditional probability <= D_2(k) <= B', so x given steps are all of this
  kind with probability <= B'^x, and P[at least x] <= C(T,x) B'^x <= (e T B'/x)^x <= e^{-x} for
  x >= e^2 T B'. So P[E2 fails] <= e^{-x_2} <= 1/32.
- E4: the same for Md-steps of count > c_0 with x_4 := ceil(max(e^2 T A', ln 32)); P[E4 fails] <= 1/32.

Let G be the intersection. On G, in a (0,0)-free window,
i + 1 <= N_3 + x_2 - 1 <= l0/A + e^2 T B' + ln 32 + 1 <= 2.5 l0/A + e^2 T B' (as l0 >= ln 64 and A <= 1), and
h + 1 <= 2.5 l0/B + e^2 T A'. Therefore
(i+1)(h+1) <= 6.25 l0^2/(A B) + 2.5 e^2 l0 T (A'/A + B'/B) + e^4 T^2 A' B'
<= 2.5 e^2 l0 T + 5 e^2 l0 T + 2.5 e^2 l0 T = 10 e^2 l0 T <= K. QED

The point of the lemma: P[W at count k] <= D_2(k) and P[Md at count k'] <= D_1(k'), while a (0,0)-step,
which ends the window, has probability D_1 D_2 at the lower of the two counts. Using both one-inhibitor
patterns often therefore forces restarts. The region (i+1)(h+1) <= K does not depend on g_1, g_2 or m,
although the rectangle that contains the realized pairs does.

**Proof of Theorem 1.** Let
M = { b_P q^j r^i sigma^h : P a pattern, j, i, h >= 0, j + i + h <= T-1, (i+1)(h+1) <= K },
kappa = 1/p_1 <= 2T/ln 2 (Lemma 5 with (I)), and G the event of Lemma 6 for the given m. Let u < t and let v
be the last (0,0)-step in [u+1, t-1] if there is one. The steps after v (or after u, if there is none) up to
t-1 form a (0,0)-free window inside [1, T-1], so on G its counts satisfy (i+1)(h+1) <= K. Without such a v,
mu_{u,t} = b_{P_u} q^j r^i sigma^h in M (direct). With v, mu_{v,t} = p_1 q^j r^i sigma^h in M and
mu_{u,t} <= mu_{v,t}/p_1 as in Section 3 (dominated). The number of pairs (i,h) in [0,T-1]^2 with
(i+1)(h+1) <= K is at most sum_{a=1..T} K/a <= K (1 + ln T), so
|M| <= 4 T K (1 + ln T) = 296 T^2 ln(32T)(1 + ln T). Proposition 4 gives (*).
Asymptotics: if T < sqrt(R)/(30 (ln R)^{3/2}) with R = ln n large, then ln T < (ln R)/2 and the right side of
(*) is at most (1 + o(1)) 5920 T^2 (ln R)^3/8 < (740/900 + o(1)) R < R, contradicting (*). QED

## 5. Proof of Corollary 3

Fix m and j = j(m). G: for every step s in [1, T-1], if some output fired at time s-1 then a_j fires at time
s. P[G^c] <= T/(8T) = 1/8. Let A_{u,t} be nonempty on G. Its members fire at the times u+1..t, so at every step
s in [u+2, t-1] the neuron a_j fires; step u+1 is arbitrary. Hence mu_{u,t} = b_{P_u} a_{P'}^e a_Q^{d_1}
a_{(1,1)}^{d_2} with e in {0,1}, P' any pattern, Q the pattern in which only a_j fires, d_1 + d_2 <= T-1. Let M
be the set of these values for j = 1 and j = 2: |M| <= 2 * 4 * 5 * C(T+1,2). All cases are direct (kappa = 1).
Proposition 4 gives the claim. QED

For E: a_1 fires with probability >= 1 - e^{-gamma/2} >= 1 - 1/(8T) when an output fired.

## 6. Outputs that are not identical

Replace (O) by
- (O') Outputs are simple ([1], Def. 4.1): given the configuration at time v, output y_i fires at v+1 with
  probability pi^i_s(P_v), s its own state at v, independently of all other neurons, and b^i_P := pi^i_0(P) <=
  a^i_P := pi^i_1(P) (for an output with firing input). The outputs may differ.

**Theorem 6 (simple networks).** Assume (O') and A >= 1 auxiliary neurons of any type with any wiring; put
Q = 2^A, eps = 1/(8 Q C(T+Q, Q)^2), Lambda = 6 ln(1/eps) and
C = Q (2 T ln n + 2)^Q (3 ln n + 2)^Q. If the network solves WTA(n, T, ts, 1/2), n >= 16, then

    ln n <= ln C + ln(1/eps) + 4 + 2 Q C(T+Q-2, Q-1) ln(8 e T Lambda / (eps ln 2)).           (**)

For fixed A this gives tc >= c_A (ln n / ln ln n)^{1/(2^A - 1)}: for every simple network with one auxiliary
neuron tc >= c ln n / ln ln n, and with two auxiliary neurons tc >= c (ln n / ln ln n)^{1/3}, for every ts >= 1.

**Theorem 7 (two inhibitors that read the number of firing outputs).** Assume (O'), (I) and (S), T >= 2,
n >= 16, and let C, eps, Lambda be as in Theorem 6 with Q = 4. If the network solves WTA(n, T, ts, 1/2), then

    ln n <= ln C + ln(1/eps) + 4 + 592 T^2 ln(32 T) (1 + ln T) ln(8 e T Lambda / (eps ln 2)),

so tc >= c sqrt(ln n) / (ln ln n)^{3/2} for large n.

*Proof of Theorem 6.* Classes. For an output i let P°_i be the first pattern (in a fixed order) that maximizes
b^i_P. For each pattern P put alpha_i(P) = floor(- T ln a^i_P) if a^i_P >= n^{-2}, and alpha_i(P) = infinity
otherwise; beta_i(P) = floor(- log2 b^i_P) if b^i_P >= n^{-2}, and infinity otherwise. Then alpha_i(P) takes at
most 2 T ln n + 2 values and beta_i(P) at most 3 ln n + 2 values, so there are at most C classes
(P°, alpha, beta), and some class contains a set S of at least n/C outputs. Put n' = |S|. For the class of S let
abar_P = e^{-alpha(P)/T} and bbar_P = 2^{-beta(P)}, with the value 0 for infinity (and 0^0 = 1 in the products below). For i in S: a^i_P lies in
(abar_P e^{-1/T}, abar_P], or is below n^{-2} when abar_P = 0; b^i_P lies in (bbar_P/2, bbar_P], or is below
n^{-2} when bbar_P = 0. By Lemma 5, applied to the input in which only x_i fires, b^i_{P°} >= ln 2/(2T), so
bbar_{P°} >= ln 2/(2T); this uses b^i_{P°} >= n^{-2}, and if ln 2/(2T) < n^{-2} then (**) holds, since its last
term exceeds 4 T.

If n' < 16 or n < 1/eps, (**) holds. Assume n' >= 16 and n >= 1/eps. Only inputs X contained in S are used,
with m = |X|, 2 <= m <= n'. The coupling and Lemma 1 hold as before, with pi^i in place of pi. For a fixed
triple (c, P, c') with |c'| <= T the cohort size |A(c,P,c')| is a sum of m independent indicator variables with
probabilities mu^i = b^i_P prod_{P'} (a^i_{P'})^{d_{P'}}, d = c' - c - e_P. Put
mubar = bbar_P prod_{P'} abar_{P'}^{d_{P'}} and lambda = sum of mu^i over i in X. Since |d| <= T - 1:
if mubar > 0 then m mubar/(2e) <= lambda <= m mubar; if mubar = 0 then lambda <= m n^{-2} <= 1/n <= eps.

Binomial lemma for unequal probabilities: for a sum Z of independent indicator variables with mean lambda,
P[Z >= 1] <= lambda, P[Z = 0] <= e^{-lambda} and P[Z = 1] <= sum_i mu^i e^{-(lambda - mu^i)} <= e lambda
e^{-lambda}; so P[Z <= 1] <= (1 + e lambda) e^{-lambda} <= (1 + lambda) e^{-lambda/2} for lambda >= 2, and
lambda >= Lambda implies P[Z <= 1] <= eps as in Lemma 2.

Let Mbar = { bbar_P abar^d : P a pattern, d in N^Q, d_{P°} = 0, |d| <= T-1 } without the value 0;
|Mbar| <= Q C(T+Q-2, Q-1). Put kappa = 1/bbar_{P°} <= 2T/ln 2. Suppose (**) fails. Then
|Mbar| ln(4 e kappa Lambda/eps) < (ln n')/2 - ln 2, and as in Lemma 3 (with the open intervals
eps/(2 kappa) < x mubar < 2 e Lambda) there is m in [sqrt n', n'] such that every mubar in Mbar has
m mubar >= 2 e Lambda or m mubar <= eps/kappa. Fix X in S with |X| = m. For a triple tau let B_tau be
{|A_tau| <= 1} if its lambda is at least Lambda, {|A_tau| >= 1} if its lambda is at most eps, and empty
otherwise; P[B_tau] <= eps, and there are at most Q C(T+Q, Q)^2 triples.
Let |F_t| = 1 for some t <= T, so every |A_{v,t}| <= 1 and some |A_{u,t}| = 1. If no step in [u+1, t-1] has
the pattern P°, the value mubar of (u, t) is 0 or lies in Mbar, so the lambda of (u, t) is at most eps (when
mubar = 0 or m mubar <= eps/kappa) or at least Lambda (when m mubar >= 2 e Lambda), and B_tau holds for the
triple of (u, t). Otherwise let v be the last step in
[u+1, t-1] with pattern P°. Every mu^i of (u, t) is at most the product of the a^i over the steps
v+1, ..., t-1, hence at most mubar_{v,t}/bbar_{P°}, where mubar_{v,t} is the value of (v, t), which is 0 or in
Mbar. If m mubar_{v,t} >= 2 e Lambda, the lambda of (v, t) is at least Lambda and B_tau holds for the triple of
(v, t). Otherwise the lambda of (u, t) is at most kappa m mubar_{v,t} <= eps, or at most 1/n <= eps when
mubar_{v,t} = 0, and B_tau holds for the triple of (u, t). So a valid configuration by time T has probability
at most Q C(T+Q, Q)^2 eps = 1/8 < 1/2, a contradiction. Finally ln n' >= ln n - ln C, which gives (**) in
this case. For fixed Q, ln C = O(ln ln n + ln T) and the last term of (**) is O(T^{Q-1} ln T). QED

*Proof of Theorem 7.* As for Theorem 6 with Q = 4 and P° = (0,0) for every output, by (I), with (0,0) first in the
fixed order of the patterns. Lemma 6 holds for every fixed input, here an input inside S. Lemma 6 concerns
the auxiliary neurons only and holds under (S) for outputs that differ. Take Mbar = { bbar_P qbar^j rbar^i
sigmabar^h : j + i + h <= T-1, (i+1)(h+1) <= K } with the class values of the survival probabilities under
(1,1), (1,0), (0,1), |Mbar| <= 296 T^2 ln(32T)(1 + ln T), and the event G of Lemma 6, which costs another 1/8 in
the bound on the probability of a valid configuration (1/4 in total). QED

## 7. Two auxiliary neurons: the middle survival probability

Theorem 2 gives the exponent 1/3 for every wiring. The next statements show that the exponent 1/2 holds unless
two of the three patterns other than P° thin very strongly, and that in a network with tc below c sqrt(ln n / ln ln n) only P° may start outputs
with a probability that is not very small. They assume (O) and two auxiliary neurons of any type with any wiring, as
Theorem 2 does.

**Lemma 8 (covering form of Lemma 3).** Let M be a finite set of positive reals such that { ln mu : mu in M }
is covered by N intervals of length w >= 0, and let kappa >= 1, 0 < eps <= 0.01, Lambda = 6 ln(1/eps), n >= 16.
If N (w + ln(2 kappa Lambda/eps)) < (ln n)/2 - ln 2, there is an integer m in [sqrt n, n] such that every mu in
M has m mu >= Lambda or m mu <= eps/kappa. Hence, under the hypotheses of Proposition 4, a network that solves
WTA(n, T, ts, 1/2) has N (w + ln(2 kappa Lambda/eps)) >= (ln n)/2 - ln 2 for every such covering of the positive
elements of M.

*Proof.* For all mu with ln mu in an interval [c, c + w], the sets of y = ln x with eps/(2 kappa) < x mu <
Lambda lie in one open interval of length w + ln(2 kappa Lambda/eps). The N intervals obtained in this way do
not cover [ln sqrt n, ln(n/2)]; continue as in Lemma 3. The proof of Proposition 4 uses Lemma 3 only to obtain
m. QED

**Theorem 9 (the middle survival probability).** Let P° maximize b_P, let a_(1) >= a_(2) >= a_(3) be the
survival probabilities of the three other patterns, a_(2) > 0, and x_2 = ln(1/a_(2)). If the network solves
WTA(n, T, ts, 1/2) with n >= 16 and T >= 1, then

    ln n <= 2 ln 2 + 16 T ( (T - 1) x_2 + 10 ln(T + 4) + 3 ).

So tc >= c sqrt(ln n / (x_2 + ln ln n)) for an absolute constant c > 0. In particular a_(2) >= 1/(3T) implies
ln n <= 2 ln 2 + 16 T ((T - 1) ln(3T) + 10 ln(T + 4) + 3), that is tc >= c sqrt(ln n / ln ln n).

*Proof.* Take M, kappa = 1/b_{P°} <= 2T/ln 2 and the sure event G as in the proof of Theorem 2. The positive
elements of M are b_P a_(1)^i a_(2)^j a_(3)^h with i + j + h <= T - 1. Fix P and h (at most 4T choices). Since
ln(1/a_(1)) <= x_2, the logarithms of the elements with this P and h lie in an interval of length (T - 1) x_2,
which is covered by at most (T - 1) x_2 / l + 1 intervals of length l := 10 ln(T + 4) + 3. So Lemma 8 applies
with w = l and N <= 4T ((T - 1) x_2 / l + 1), and ln(2 kappa Lambda/eps) <= l by Proposition 4. Hence
(ln n)/2 - ln 2 <= 2 l N <= 8 T (T - 1) x_2 + 8 T l. QED

The network of [SQRT_TIME.md](SQRT_TIME.md) has a_(1) close to 1 and a_(2) = 1 - 1/(2 ts) >= 1/2, so for it the
bound is sqrt(ln n / ln ln n) up to a constant, without (I) and (S).

**Theorem 10 (a second pattern that starts outputs).** Let P* != P° be a pattern with beta := b_{P*} > 0. If
the network solves WTA(n, T, ts, 1/2) with n >= 16, then

    ln n <= 2 ln 2 + 8 C(T+1, 2) ( ln(1/beta) + 10 ln(T + 4) + 3 ).

*Proof.* Let M = { b_P a^d : P a pattern, d in N^4 supported on the two patterns other than P° and P*,
|d| <= T - 1 }, so |M| <= 4 C(T+1, 2), and kappa = 1/beta >= 1/b_{P°}, G the sure event. Let u < t. If no step
in [u+1, t-1] has pattern P° or P*, then mu_{u,t} in M. Otherwise let v be the last such step: mu_{v,t} is
b_{P_v} times the product of a over the steps v+1..t-1, which is in M, and mu_{u,t} is at most that product, so
mu_{u,t} <= mu_{v,t}/b_{P_v} <= kappa mu_{v,t}. Proposition 4 gives |M| ln(2 kappa Lambda/eps) >= (ln n)/2 -
ln 2, and ln(2 kappa Lambda/eps) = ln(1/beta) + ln(2 Lambda/eps) <= ln(1/beta) + 10 ln(T + 4) + 3 by its last
claim with kappa = 1. QED

**Corollary 11 (shape of a network faster than sqrt(ln n / ln ln n)).** Let the outputs be identical simple
neurons of the model: an output with firing input, own state s and pattern (a_1, a_2) fires next with
probability f(z + s w + c_1 a_1 + c_2 a_2), with w >= 0 and f nondecreasing. Let P_1 and P_2 be the patterns
that differ from P° = ([c_1 > 0], [c_2 > 0]) in the first and in the second bit, P_3 the complement of P°, P_w
the one of P_1, P_2 with the larger survival probability and P_md the other one. If the network solves
WTA(n, T, ts, 1/2) with ln n > 2 ln 2 + 16 T ((T - 1) ln(3T) + 10 ln(T + 4) + 3), then
(i) a_{P_3} <= a_{P_md} < 1/(3T) < b_{P°};
(ii) a_{P_3} <= b_{P_w}: the pattern that thins most lets an output survive with probability at most the start
probability under the pattern that thins least;
(iii) ln(1/a_{P_3}) >= ln(1/b_{P_w}) >= (ln n - 2 ln 2)/(8 C(T+1, 2)) - 10 ln(T + 4) - 3.

*Proof.* Write delta_j = |c_j| and c° = max(c_1, 0) + max(c_2, 0). Then b_{P°} = f(z + c°),
b_{P_j} = f(z + c° - delta_j), a_{P_j} = f(z + w + c° - delta_j) and a_{P_3} = f(z + w + c° - delta_1 - delta_2),
so P° maximizes b_P and a_{P_3} <= min(a_{P_1}, a_{P_2}). Hence a_(2) = a_{P_md}, and (i) follows from
Theorem 9 and Lemma 5, since 1/(3T) < ln 2/(2T). For (ii) let P_md = P_2 (the other case is symmetric): from
f(z + w + c° - delta_2) < f(z + c°) and the monotonicity of f we get w < delta_2, so
a_{P_3} <= f(z + c° - delta_1) = b_{P_1}. (iii) is Theorem 10 with P* = P_w, together with (ii); for
b_{P_w} = 0 there is nothing to show. QED

So in such a network a step with the weakest thinning pattern also starts, in expectation, at least a_{P_3}
times the number of silent outputs with firing input, whatever the types of the two auxiliary neurons and the edges between them.

## 8. Scope

- The bounds are asymptotic; the constants are not optimized, and (*) excludes T = 2 only for ln n above
  3.5 * 10^5. The model is that of [1], Section 2, without a history period.
- Theorem 1 is stated for two inhibitors. For excitatory or mixed auxiliary neurons Theorem 2 applies.
- Outputs are simple in all statements: an output has incoming edges from its own input, from itself and from
  the auxiliary neurons only. Networks with other edges into the outputs are not covered.
- Whether the exponent 1/3 of Theorem 2 is attained by a network outside (I) and (S) is
  not settled here, nor is the factor (log log n)^{3/2} in Theorem 1. Section 7 states what such a network
  has to look like.
- Section 7 is stated for identical outputs.

## 9. Lean

`lean/WinnerTakeAll/LowerBound.lean` (Lean 4 with Mathlib, standard axioms; `lean/axioms.txt`).

- `pow_one_sub_le_exp`, `one_member_le`: (1 - mu)^m <= e^{-m mu} and m mu (1 - mu)^{m-1} <= m mu e^{-m mu/2}
  for m >= 2, the two bounds in the proof of Lemma 2.
- `tail_at_Lambda`: (1 + Lambda) e^{-Lambda/2} <= eps for 0 < eps <= 1/100 and Lambda = 6 ln(1/eps), the last
  step of Lemma 2. `tail_at_Lambda_strict`: the left side is positive.
- `window_product`: the product inequality at the end of the proof of Lemma 6, in the form
  ((5/2) l/A + E B')((5/2) l/B + E A') <= 10 l E for E rho = (5/2) l, rho <= A B, A' B' <= rho, A' <= A, B' <= B
  (with l = l0 and E = e^2 T).

## Use of AI

The proofs and the Lean file were produced with Claude Fable 5.2 (Anthropic).

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-Take-All Computation in Spiking Neural Networks. arXiv:1904.12591.

[2] N. Lynch, C. Musco, M. Parter. Computational Tradeoffs in Biological Neural Networks: Self-Stabilizing
Winner-Take-All Networks. ITCS 2017, arXiv:1610.02084.

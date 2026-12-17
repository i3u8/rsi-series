# Winner-take-all in stochastic spiking networks: a tight lower bound for two auxiliary neurons

Date: 30 Nov 2026.

## Result

In the stochastic spiking network model of [1], a symmetric network with two auxiliary neurons that
solves the winner-take-all problem on n inputs with a long stability time needs convergence time Omega(log n).
Together with the O(log n) network of [1] this gives Theta(log n) for this class.

| Quantity | Previous best bound | Here |
|---|---|---|
| Convergence time tc of symmetric networks with two auxiliary neurons, stability time ts >= C ln n ln(2 tc + 2) | lower bound Omega(log n / log log n) and upper bound O(log n) [1]; closing the log log n factor is stated as an open question in [1] | lower bound Omega(log n), so tc = Theta(log n) |

Status: Claim (written proof below, not formalized). The proof uses Lemma 4.4 and Lemma 4.8 of [1] and their
forms for excitatory auxiliary neurons (Section 6).
To our knowledge the bound Omega(log n) has not been stated before.

The idea, for two inhibitors: a long stability time forces one inhibitor to fire whenever some output fires, so the set of firing
outputs can only shrink, and in each step every firing output survives with one of two fixed probabilities, q
(both inhibitors fired) or r close to 1. For small q the number of firing inputs can be chosen so that the
shrinking set jumps from at least two outputs to none with high probability, and each new attempt starts from
essentially the same number of outputs; for large q many steps are needed. The product of the number of attempts
and the steps per attempt is Omega(log n) for every q. A network in which an auxiliary neuron is excitatory
cannot converge at all under a long stability time: from a suitable start either no output ever starts or at
least two outputs keep firing.

Further results in the same model: for a short stability time ts a symmetric network with two inhibitors
converges in O(sqrt(ts log n)) steps, so the long stability time in the bound above matters
([SQRT_TIME.md](SQRT_TIME.md)), and this is tight up to a factor (log log n)^{3/2} at ts = 1: lower bounds for every
stability time, for all simple networks with a fixed number of auxiliary neurons, are in
[LOWER_BOUND_SHORT.md](LOWER_BOUND_SHORT.md); and
networks with O(log n) auxiliary neurons solve winner-take-all in constant time without a history period
([CONSTANT_TIME.md](CONSTANT_TIME.md)). With A inhibitors, a symmetric network without history period needs
O(A (log^{1/A} n + log log n)) steps at constant stability time, against the exponent 1/(A - 1) outlined in [1]
([MANY_INHIBITORS.md](MANY_INHIBITORS.md)).

## 1. Model and statement

Model of [1], Section 2. Time is discrete. A network has input neurons x_1..x_n, output neurons y_1..y_n and
auxiliary neurons. A non-input neuron u fires at time t+1 with probability f(pot), where pot is the weighted sum
of the neurons that fired at time t minus a bias, f is nondecreasing, and all neurons fire independently given
the configuration at time t. Inputs are fixed over time.

WTA(n, tc, ts, delta) ([1], Def. 2.7): for every fixed input X and every initial configuration, with
probability at least 1 - delta there is a time t <= tc such that the output configuration is valid at t (exactly
one output fires, and it belongs to a firing input, if some input fires) and unchanged during t, ..., t + ts.

Class of networks, as in [1], Thm 4.14 and its proof:
- simple ([1], Def. 4.1): y_i has incoming edges only from x_i, from itself and from the auxiliary neurons;
- symmetric ([1], Def. 4.2): w(u, v) = 0 for all auxiliary u, v, read here as including u = v, so no edges
  between auxiliary neurons and no self-loops of auxiliary neurons; every output acts with the
  same weight on a given auxiliary neuron, and all outputs have the same parameters (weight from their input,
  self-loop, weights from the auxiliary neurons, bias);
- two auxiliary neurons a_1, a_2, each inhibitory (all outgoing weights <= 0) or excitatory (all outgoing
  weights >= 0); outputs are excitatory (so the self-loop weight and the weights from outputs to auxiliary
  neurons are >= 0).

**Theorem.** There are absolute constants c_0 > 0, C and n_0 such that for all n >= n_0 no network of this class
solves WTA(n, tc, ts, 1/2) with tc <= c_0 ln n and ts >= C ln n * ln(2 tc + 2).

With the O(log n) network of [1], Section 3, this gives tc = Theta(log n) for this class under long stability.
[1], Thm 4.14 has tc <= ln n / (30 ln ln n) in place of c_0 ln n, with explicit constants (ts >= 32 ln n ln 2tc,
n >= 341); it is stated for any two auxiliary neurons, with the proof given in [1] for two inhibitors.
Sections 2 to 5 treat two inhibitors and Section 6 treats excitatory auxiliary neurons. The constant C here
depends on c_0.

## 2. Notation

Fix a network of the class that solves WTA(n, tc, ts, 1/2), and put T = tc. In Sections 2 to 5 both auxiliary
neurons are inhibitory.

For an output whose input fires, let pi_s(P) be its firing probability at time t+1 when its own state at time t
is s in {0,1} and the auxiliary pattern at time t is P = (a_1, a_2). For an output whose input is silent write
pi°_s(P). These do not depend on the output (symmetry) or on the rest of the configuration (simple).
Monotonicity: pi_s(P) and pi°_s(P) are nonincreasing in a_1 and a_2 (inhibitors), and pi_1 >= pi_0.

Network constants: p_1 = pi_0(0,0), q = pi_1(1,1). After the auxiliary neurons are named for a fixed input X
(Lemma 2), r = pi_1(1,0). If q = 0 replace it by any positive number below q_1 in Section 5; all bounds that
use q are upper bounds on survival and remain valid.

For a fixed input X let g_j(k) be the probability that a_j fires at time t+1 when exactly k outputs fire at time
t. It depends on X and k only, and is nondecreasing in k. Given the configuration at time t, a_1 and a_2 fire
independently of each other and of the outputs at time t+1.

Facts from [1]:
- (L4.4) [1], Lemma 4.4: p_1 >= 1 - (1/2)^{1/tc} >= ln 2 / (2 tc).
- (L4.8) [1], Lemma 4.8 with symmetry: q <= n^{-1/(10 tc)} (n >= 20). Put beta = 1 - n^{-1/(10 tc)}, so
  1 - q >= beta, and beta >= 1 - e^{-1/(10 c_0)} when tc <= c_0 ln n.

## 3. Stability forces the roles of the two inhibitors

Let eps = 3 ln(2 tc + 2) / ts and eta = max(2 eps, eps / beta). Assume eta <= 1/10.

**Lemma 1 (two-step stability).** For every input X with at least one firing input there is a valid output
configuration Y* such that Sbar := sum_P Pr[P] S(P) >= 1 - eps, where Pr[P] is the probability of the auxiliary
pattern P after a configuration with output Y*, i.e. the product measure with marginals g_1(1), g_2(1), and
S(P) = pi_1(P) (1 - pi_0(P))^{m-1} (1 - pi°_0(P))^{n-m}, m the number of firing inputs.

*Proof.* The events E_t = {Y^t valid and Y^t = ... = Y^{t+ts}}, t = 0..tc, cover probability >= 1/2, so some
P[E_t] >= 1/(2 tc + 2), and conditioning on the configuration at time t gives a configuration C_0 with valid
output Y* from which the output stays Y* for ts steps with probability >= 1/(2 tc + 2). Let sigma be the maximum
over configurations C with output Y* of P[Y^{t+1} = Y^{t+2} = Y* | N^t = C]. By the Markov property the
probability of staying for 2 floor(ts/2) steps is at most sigma^{floor(ts/2)}, hence
sigma >= 1 - ln(2 tc + 2)/floor(ts/2) >= 1 - eps (ts >= 6). For a configuration C with output Y*,
P[Y^{t+1} = Y^{t+2} = Y* | C] = P[Y^{t+1} = Y* | C] * E[S(A^{t+1})] <= Sbar, since Y^{t+1} and A^{t+1} are
independent given C, A^{t+1} has the stated product law, and given Y^{t+1} = Y* and A^{t+1} = P the output is
again Y* with probability S(P). QED

**Lemma 2 (roles).** Let X have m firing inputs with (1 - p_1)^{m-1} <= 1/2. Then, after renaming the two
auxiliary neurons (the names may depend on X):
1. g_1(k) >= 1 - 2 eta for all k >= 1, and g_2(k) <= 2 eta for k <= 1;
2. r = pi_1(1,0) >= 1 - 5 eta;
3. pi_0(1,P_2) <= 10 eta / (m - 1) and pi°_0(1,P_2) <= 10 eta / (n - m) for both values of P_2 (the second
   only if m < n).

*Proof.* S(0,0) <= (1 - p_1)^{m-1} <= 1/2 and S(1,1) <= q <= 1 - beta. From Lemma 1,
sum_P Pr[P] (1 - S(P)) <= eps, so Pr[(0,0)] <= 2 eps <= eta and Pr[(1,1)] <= eps/beta <= eta. With
g_j = g_j(1): (1 - g_1)(1 - g_2) <= eta and g_1 g_2 <= eta. Name the neurons so that g_1 >= g_2. Then
g_2^2 <= eta, so g_2 <= sqrt(eta) <= 1/2 (eta <= 1/10 gives sqrt(eta) < 0.32), 1 - g_1 <= eta/(1 - g_2) <= 2 eta
and g_2 <= eta / g_1 <= 2 eta. Monotonicity in k gives 1. Next Sbar <= S(1,0) + Pr[(0,1)] + Pr[(0,0)] +
Pr[(1,1)] <= S(1,0) + 2 eta + eta + eta, so S(1,0) >= 1 - eps - 4 eta >= 1 - 5 eta. Each factor of S(1,0) is
then >= 1 - 5 eta, which gives 2, and (1 - pi_0(1,0))^{m-1} >= 1 - 5 eta >= 1/2 gives
pi_0(1,0) <= -ln(1 - 5 eta)/(m - 1) <= 10 eta/(m - 1); likewise for pi°_0. The bounds for (1,1) follow since
a_2 is inhibitory. QED

## 4. The structure of an execution

Fix X as in Lemma 2 and start in the configuration with no output firing, a_1 firing and a_2 silent.
Call a step t <= T + 2 *bad* if one of the following happens:
(i) at least one output fires at t-1 and a_1 is silent at t;
(ii) a_1 fires at t-1 and some output that is silent at t-1 fires at t;
(iii) at most one output fires at t-1 and a_2 fires at t;
(iv) no output fires at t-1, a_1 and a_2 are silent at t-1, and no output with firing input fires at t.
By Lemma 2 and a union bound over the outputs, a given step is bad with probability at most
2 eta + (10 eta m/(m-1) + 10 eta) + 2 eta + (1 - p_1)^m <= 34 eta + (1 - p_1)^m (m >= 2). Let G be the event
that no step up to T + 2 is bad; P[G^c] <= (T + 2)(34 eta + (1 - p_1)^m).

On G the execution has the following form. Let F_t be the set of outputs with firing input that fire at t.

- *Waiting.* While no output fires and a_1 fires, nothing changes except that a_1 may become silent (a_2 stays
  silent by (iii), no output starts by (ii)).
- *Release.* Let u be a time with no output firing at u-1 and at u, and a_1 silent at u (a_2 is silent at u by
  (iii)). At u+1 every output with firing input fires independently with probability p_1; by (iv) at least one
  does. The state of a_1 at u+1 was drawn after a configuration without firing outputs, independently of the
  outputs at u+1.
  - If a_1 fires at u+1: no output starts at u+2 (ii), and a_2 is silent at u+1 (iii), so F_{u+2} is F_{u+1}
    thinned with survival probability r. We say the attempt has start probability p = p_1.
  - If a_1 is silent at u+1: a_2 is silent at u+1 as well, so at u+2 each output with firing input fires with
    probability p_2 := p_1 pi_1(0,0) + (1 - p_1) p_1, independently, and p_1 <= p_2 <= 2 p_1. Start probability
    p = p_2.
  In both cases some output fires at u+1, so a_1 fires at u+2 (i).
- *Thinning.* From then on, as long as some output fires, a_1 fires (i), no output starts (ii), and in each
  step every output of F_t survives independently with probability q (if a_2 fired at the previous step) or r
  (if not). Which of the two happens may depend on the whole past.
- When no output fires any more, a_1 still fires at that time, so no output starts at the next step, and the
  execution is in the waiting state again.

An *attempt* is the part of the execution from a release until the next waiting state. A valid output
configuration needs |F_t| = 1. Outputs with silent input are not tracked: they may start at release steps and
survive with unknown probabilities, which can prolong an attempt and can make a_2 fire, but |F_t| = 1 stays
necessary for validity, the evolution of F_t depends on the auxiliary pattern only, and the choice between the
two step types below is allowed to be arbitrary. A valid configuration that is kept for at least one step
(ts >= 1) during the build-up, at time u+1 with a_1 silent, forces |F_{u+2}| = 1, which is N(0,0) = 1 in the
notation of Lemma 3; this is why G covers two more steps.

**Lemma 3 (lifetimes).** Consider one attempt with start probability p in [p_1, 2 p_1]. There are random
variables N(j,i), j, i >= 0, with N(j,i) ~ Bin(m, p q^j r^i), nonincreasing in j and in i, such that on G the
number |F_t| during the thinning phase equals N(j,i), where j and i are the numbers of thinning steps with
survival probability q and r made so far.

*Proof.* Define, on the whole probability space and with fresh randomness for each attempt, an idealized
process that agrees with the execution on G: give every output with firing input an independent start indicator
(probability p) and independent geometric lifetimes: the number of q-steps and the number of r-steps it survives. An output is in F_t iff it
started and has survived the q-steps and r-steps made so far; since the choice of the step type at each time
depends only on the past, this has the right law. QED

## 5. Counting

**Lemma 4 (binomial).** If Z ~ Bin(M, x), M >= 2, lambda = M x, then P[Z <= 1] <= 3/lambda and
P[Z >= 1] <= lambda.

*Proof.* P[Z = 0] <= e^{-lambda}, P[Z = 1] = M x (1-x)^{M-1} <= lambda e^{-lambda (M-1)/M} <= lambda e^{-lambda/2},
and lambda (1 + lambda) e^{-lambda/2} <= 3 for all lambda >= 0. The second claim is Markov's inequality. QED

Assume 5 eta (T + 2) <= 1/2, so r^i >= 1/2 for i <= T + 2; below, T in N(j,T) and in Q_J stands for T + 2. For an attempt and an integer J >= 0 let
Q_J = {N(j,T) <= 1 for some j <= J}. With lambda_j = m p_1 q^j / 2 <= E N(j,T), Lemma 4 gives

P[Q_J] <= sum_{j <= J} 3/lambda_j <= 6 / (m p_1 q^J (1 - q)).   (1)

If Q_J does not occur, then N(j,i) >= 2 for all j <= J and i <= T, so within the first T steps the attempt
neither succeeds nor ends before it has made J + 1 thinning steps with survival probability q; in particular
it lasts more than J steps. A success after that needs N(J+1, 0) >= 1, and

P[N(J+1,0) >= 1] <= 2 m p_1 q^{J+1}.   (2)

**Case A: q >= q_1 := 1/7000.** Take m = n (all inputs fire) and J = floor( ln(n p_1 beta / 96) / ln(1/q) ),
assuming n p_1 beta >= 96. By (1) and 1 - q >= beta, the first attempt has P[Q_J] <= 6/(n p_1 q^J beta) <= 1/16.
The first release cannot happen before time 1, so on G and outside Q_J there is no valid configuration that is kept for one
step up to time J + 1. Hence, if T <= J + 1, the probability of success by time T is at most P[G^c] + 1/16 < 1/2 as soon
as P[G^c] <= 1/4, a contradiction. So T > J + 1 >= ln(n p_1 beta/96)/ln(7000).

**Case B: q < q_1.** Put x* = sqrt(3/(q (1 - q))) >= 144.
- If x* <= (n-1) p_1: let J = floor( ln((n-1) p_1 / x*) / ln(1/q) ) >= 0 and m = ceil( x* / (p_1 q^J) ). Then
  m <= n, m >= 3.46/p_1 (so (1 - p_1)^{m-1} <= 1/2 and m >= 2), and x := m p_1 q^J lies in [x*, x* + 1],
  a subset of [x*, 2 x*]. By (1) and (2) every attempt has
  P[Q_J] + P[N(J+1,0) >= 1] <= 6/(x*(1-q)) + 4 x* q = 6 sqrt 3 * sqrt(q/(1-q)) =: s(q) <= 1/8.
  Let A_0 = floor(T/(J+1)) + 1. If none of the first A_0 attempts has Q_J, each of them lasts more than J steps,
  so together they last more than T steps; hence a success by time T happens in one of the first A_0 attempts.
  Therefore P[success by T] <= P[G^c] + A_0 s(q), and success probability >= 1/2 with P[G^c] <= 1/4 forces
  A_0 >= 1/(4 s(q)), i.e. T >= (J+1) (1/(4 s(q)) - 1) >= (J+1)/(8 s(q)).
  Since J + 1 >= ln((n-1) p_1/x*)/ln(1/q) and sqrt(q) ln(1/q) is increasing on (0, e^{-2}):
  T >= ln((n-1) p_1 / x*) / (8 * 6 sqrt 3 * sqrt(q/(1-q)) * ln(1/q)).
  If moreover q >= n^{-1/2}, then x* <= 2 n^{1/4} and sqrt(q/(1-q)) ln(1/q) <= 0.107, so
  T >= ln((n-1) p_1 / (2 n^{1/4})) / 8.9. If q < n^{-1/2}, use J >= 0: T >= 1/(8 s(q)) >= n^{1/4}/84.
- If x* > (n-1) p_1: take m = n and J = 0. Then P[Q_0] + P[N(1,0) >= 1] <= 6/(n p_1 (1-q)) + 2 n p_1 q
  <= 7/(n p_1) + 2 (x* + 1) q <= 7/(n p_1) + 8 sqrt q =: s', and as above T >= 1/(4 s') - 1.

**The term (1 - p_1)^m.** In Case A and in the last sub-case of Case B, m = n. In the first sub-case the choice of
J gives q^{J+1} < x*/((n-1) p_1), hence m p_1 >= x*/q^J > q (n-1) p_1, and also m p_1 >= x*. For q >= n^{-1/2}
this is at least sqrt(n) p_1 (n-1)/n, and for q < n^{-1/2} at least x* >= 1.7 n^{1/4}. With
p_1 >= ln 2/(2 tc) and tc <= c_0 ln n, in all cases (T + 2)(1 - p_1)^m <= (T + 2) e^{-m p_1} tends to 0.

**Conclusion.** Suppose tc <= c_0 ln n and ts >= C ln n ln(2 tc + 2). Then beta >= 1 - e^{-1/(10 c_0)},
eps <= 3/(C ln n), eta (T + 2) <= 3 (c_0 + 1) / (C min(1/2, beta)), which is <= 1/1000 for C large, and the
term (1 - p_1)^m is handled above. So P[G^c] <= 1/4 for n large, and each case gives T >= c ln n - O(ln ln n)
with an absolute c > 0 (Case A: c = 1/ln 7000 = 0.112; Case B: c = 3/(4 * 8.9) = 0.084, or a power of n). For
c_0 < 0.084 and n large this contradicts tc <= c_0 ln n. QED

Non-vacuity: the network T_{n,gamma} of [1], Def. 3.1 is symmetric with two inhibitors, and by [1], Thm 3.2 it
solves WTA(n, tc, ts, 1/2) for tc >= 144 (log_2 n + 1) and any ts when gamma is large. So the class is not
empty and the bound is tight up to the constant.

## 6. Auxiliary neurons that are excitatory

Now let each of a_1, a_2 be inhibitory or excitatory. Put b_j = a_j if a_j is inhibitory and b_j = 1 - a_j if
a_j is excitatory, and read every auxiliary pattern P in Sections 2 and 3 as the pattern of (b_1, b_2). Then
pi_s(P) and pi°_s(P) are nonincreasing in b_1 and b_2, and pi_1 >= pi_0; where the proof of Lemma 2 uses that
a_2 is inhibitory, it uses this monotonicity in b_2. Let h_j(k) be the probability that
b_j = 1 at time t+1 when exactly k outputs fire at time t. Since outputs are excitatory, h_j is nondecreasing in
k if a_j is inhibitory and nonincreasing in k if a_j is excitatory. As before p_1 = pi_0(0,0), q = pi_1(1,1).

**The two facts.** The proofs of [1], Lemma 4.4 and Lemma 4.8 carry over to this reading.
- p_1 >= 1 - (1/2)^{1/tc}: otherwise an output with firing input that is silent starts with probability below
  1 - (1/2)^{1/tc} under every auxiliary pattern (monotonicity), so on the input with one firing input and that
  output silent at time 0 the output stays silent up to time tc with probability above 1/2.
- q <= n^{-1/(10 tc)} (n >= 20): otherwise every firing output with firing input keeps firing with probability
  above n^{-1/(10 tc)} under every auxiliary pattern. Start with all inputs and all outputs firing; the number of
  outputs that fire at all times up to tc dominates a Bin(n, n^{-1/10}) variable, which is at least 2 with
  probability above 1/2, by the computation in the proof of [1], Lemma 4.8 (there for a set of more than n/2
  outputs; by symmetry all n outputs have the same q).

**Lemmas 1 and 2.** Lemma 1 and its proof are unchanged. In Lemma 2 the proof gives, with the same words,
h_1(1) >= 1 - 2 eta, h_2(1) <= 2 eta, item 2 and item 3; only the extension from k = 1 to other k depends on
the type of the neuron: h_1(k) >= 1 - 2 eta for k >= 1 if a_1 is inhibitory and for k <= 1 if a_1 is
excitatory, and h_2(k) <= 2 eta for k <= 1 if a_2 is inhibitory and for k >= 1 if a_2 is excitatory.

Take the input X in which all inputs fire (m = n; (1 - p_1)^{n-1} <= 1/2 holds when n - 1 >= 2 tc), name the
auxiliary neurons as in Lemma 2 for this X. Lemmas 5 and 6 are stated under the hypotheses of the theorem, with
n_0 and C so large that eta <= 1/10, ts >= 6, n >= 20, n - 1 >= 2 tc and 22 eta T <= 1/4 (the Conclusion of
Section 5 gives eta (T + 2) <= 1/1000).

**Lemma 5 (a_1 excitatory).** If a_1 is excitatory, the network does not solve WTA(n, tc, ts, 1/2).

*Proof.* Start with no output firing and b_1 = 1 (a_1 silent). If no output fires at time t and b_1 = 1 at time
t, then by item 3 some output fires at t+1 with probability at most n * 10 eta/(n-1) <= 20 eta, and b_1 = 1 at
t+1 with probability h_1(0) >= h_1(1) >= 1 - 2 eta. So with probability at least 1 - 22 eta T >= 3/4 no output
fires at any time up to T, while a valid configuration needs a firing output. QED

**Lemma 6 (a_1 inhibitory, a_2 excitatory).** In this case the network does not solve WTA(n, tc, ts, 1/2).

*Proof.* Here h_1(k) >= 1 - 2 eta and h_2(k) <= 2 eta for all k >= 1. Start with all outputs firing and the
pattern (1,0). Let U_{i,t} be the independent uniform variable that decides the firing of output i at time t,
and Z_{i,t} = [U_{i,t} <= r], so that an output i that fires at t-1 while the pattern at t-1 is (1,0) fires at
t if Z_{i,t} = 1. Let L be the
number of i with Z_{i,1} = ... = Z_{i,T} = 1; L ~ Bin(n, r^T) and r^T >= 1 - 5 eta T >= 1/2, so
P[L <= 1] <= (n+1) 2^{-n} <= 3/16. On {L >= 2}, as long as the pattern has been (1,0) at all earlier times, at
least two outputs fire, and then the next pattern differs from (1,0) with probability at most 4 eta, given any
configuration with a firing output. Hence with
probability at least 1 - 4 eta T - 3/16 > 1/2 at least two outputs fire at every time up to T, and no
configuration up to time T is valid. QED

So under the hypotheses of the theorem a network of the class has two inhibitory auxiliary neurons, and
Sections 3 to 5 apply. This proves the theorem for both types of auxiliary neurons.

## 7. Scope and limits

Used from [1]: the model, Lemma 4.4, Lemma 4.8. Used from the class: equal output parameters, auxiliary firing
probabilities that depend on the number of firing outputs only, outputs excitatory. Not covered: networks that are simple but not symmetric,
short stability times (ts = O(1)), more than two auxiliary neurons. The constants are not optimized; C and n_0
are not made explicit.

## 8. Numerical illustration

`sim/thinning.py` computes exactly the probability that binomial thinning with survival probability q visits
the value 1, over one full range of start values: the minimum is 0.72 for q = 0.5, 0.35 for q = 0.1, 0.070 for
q = 0.01 and 0.022 for q = 0.0025, in line with the bound of order sqrt(q) of Section 5.
`sim/ideal_chain.py` computes the worst expected convergence time, over the number of firing inputs up to n, of
an idealized network that thins by q and restarts with all outputs: for n = 4000 it is 2.07 ln n at q = 0.5,
1.60 ln n at q = 0.25, 1.84 ln n at q = 0.1 and 18 ln n at q = 0.01. These scripts illustrate the mechanism;
they are not part of the proof.

## Use of AI

The proof and the scripts were developed with Claude Fable 5.2 (Anthropic), which was also used to check them.

## References

1. N. Lynch, C. Musco, M. Parter. Winner-take-all computation in spiking neural networks. arXiv:1904.12591, 2019.

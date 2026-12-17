# Winner-take-all with A inhibitors in O(A log^{1/A} n) steps, without history period

Date: 1 Dec 2026.

## Result

In the stochastic spiking network model of [1], a symmetric network with A >= 2 inhibitors and no history
period solves winner-take-all on n inputs with convergence time O((A + ts)(log^{1/A} n + log log n)) for every
stability time ts >= 1 and failure probability 1/2. For a fixed number A of inhibitors and ts = O(1) this is
O(log^{1/A} n), against the exponent 1/(A - 1) of the networks outlined in [1], Section 5.7.2.

| Quantity | Previous best bound | Here |
|---|---|---|
| Convergence time with A inhibitors, no history period, ts = O(1) | O(A log^{1/(A-1)} n) for every ts, outlined in [1], Thm 5.32 (O(log n) for two inhibitors); O(sqrt(log n)) for two inhibitors ([SQRT_TIME.md](SQRT_TIME.md)); O(1) with O(log n) auxiliary neurons ([CONSTANT_TIME.md](CONSTANT_TIME.md)); in the related model of [2] (inhibitors fire after the outputs within a round, expected time): O(A log^{1/A} n) | O(A (log^{1/A} n + log log n)) |

Status: Claim (written proof below). Lower bounds for a fixed number of auxiliary neurons are in
[LOWER_BOUND_SHORT.md](LOWER_BOUND_SHORT.md): Omega(sqrt(log n) / (log log n)^{3/2}) for A = 2 in symmetric
networks, and c_A (ln n / ln ln n)^{1/(2^A - 1)} for networks with simple outputs. To our knowledge the exponent
1/A has not been stated before for the model of [1].

The idea. The networks of [1], Section 5.7.2, use one inhibitor for stability and A - 1 inhibitors with
growing thresholds, one thinning rate for each; this gives A - 1 rates. In the network here the inhibitor that
keeps a single firing output stable also thins, with a rate near 1/2 for a constant stability time, so A
inhibitors give A rates. The network of [SQRT_TIME.md](SQRT_TIME.md) is the case A = 2, with two thinning rates: a weak one that keeps a single
firing output stable, and a strong one that is used while many outputs fire. Here inhibitor a_j, j >= 2, fires
when at least Theta_j outputs fired, and the thresholds and the thinning rates grow together: while a_1..a_l
fire, a firing output survives a step with probability 2^{-s^{l-1}}. Each level brings the number of firing
outputs from below the next threshold to below its own threshold in about 3 s steps, the top level needs about
(log2 n)/s^{A-1} steps, and s is about (log2 n)^{1/A}.

## 1. The network

Model of [1], Section 2, with f(x) = 1/(1 + e^{-x}), as in [SQRT_TIME.md](SQRT_TIME.md), Section 1.

Let n >= 2, A >= 2, ts >= 1, s >= 2 an integer and gamma > 0. Put sigma_l = s^{l-1}, q_l = 2^{-sigma_l} and
Theta_l = 8^{sigma_l} = q_l^{-3} for 2 <= l <= A, and r = 1 - 1/(2 ts), Theta_1 = 1. The network
F_{n,A,s,ts,gamma} has inputs x_1..x_n, outputs y_1..y_n and inhibitory auxiliary neurons a_1..a_A.

| Edge or bias | Value |
|---|---|
| w(y_i, a_l), all i and l | gamma |
| b(a_l), 1 <= l <= A | (Theta_l - 1/2) gamma |
| w(x_i, y_i) | 3 gamma |
| w(y_i, y_i) | gamma + ln(2 ts - 1) |
| w(a_1, y_i), all i | - 2 gamma |
| w(a_2, y_i), all i | - ln(2 ts - 1) - ln(2^{sigma_2} - 1) |
| w(a_l, y_i), all i, 3 <= l <= A | - ln(2^{sigma_l} - 1) + ln(2^{sigma_{l-1}} - 1) |
| b(y_i) | 2 gamma |

All other weights are 0. The network is symmetric in the sense of [1], Definition 4.2. For A = 2 it is the
network E_{n,s,ts,gamma} of [SQRT_TIME.md](SQRT_TIME.md).

**Theorem.** Let n >= 2^16, L = ceil(log2 n), 2 <= A <= L, ts >= 1, and let s be an integer with
log2 L + 4 <= s <= L. Put X_A = ceil(L/(s^{A-1} - 1)), X_l = 3 s for 2 <= l < A,

    Y = sum of (X_l + 1) over 2 <= l <= A,     D = 2 Y + 5 ts s + 4,

tc >= 3 + 7 D and gamma >= 2 ln(4 (n + A)(tc + ts)). Then F_{n,A,s,ts,gamma} solves WTA(n, tc, ts, 1/2)
([1], Def. 2.7). Here D <= 2 (A - 2)(3 s + 1) + 2 L/(s^{A-1} - 1) + 5 ts s + 8.

**Corollary.** Let n be so large that L >= (log2 L + 5)^2, let 2 <= A <= L, and s = max(ceil(log2 L) + 4,
ceil(L^{1/A})). Then s <= L, L/(s^{A-1} - 1) <= 2 s, and the theorem gives a network with A inhibitors and

    tc = O((A + ts) s) = O((A + ts)(log^{1/A} n + log log n)).

*Proof of the corollary.* s <= L since ceil(log2 L) + 4 <= log2 L + 5 <= sqrt(L) <= L and
ceil(L^{1/A}) <= ceil(sqrt L) <= L. Since s >= L^{1/A}, s^{A-1} >= L/s, and s^{A-1} >= s >= 8, so
s^{A-1} - 1 >= s^{A-1}/2 >= L/(2 s). QED

## 2. Proof of the theorem

Fix an input with m firing inputs and an initial configuration; k_t is the number of firing outputs at time t.
The *level* of a number k >= 0 is the largest l in {0, ..., A} with k >= Theta_l (level 0 for k = 0); it is
nondecreasing in k since Theta_1 < Theta_2 < ... < Theta_A.

**Transition rules**, from the table (each threshold rule holds with probability at least 1 - e^{-gamma/2} per
neuron and step):

1. a_l fires at t+1 iff k_t >= Theta_l, for every l. So at every time t >= 1 the firing inhibitors are
   a_1..a_l with l the level of k_{t-1}.
2. An output with silent input is silent at t+1 (potential at most gamma + ln(2 ts - 1) - 2 gamma, which is at
   most - gamma/2, whatever the inhibitors do).

For an output with firing input and t >= 1, with l the level of k_{t-1}:

3. if l = 0, it fires at t+1 (potential at least gamma);
4. if l >= 1 and it is silent at t, it is silent at t+1 (potential at most - gamma);
5. if l = 1 and it fires at t, it fires at t+1 with probability exactly f(ln(2 ts - 1)) = r;
6. if l >= 2 and it fires at t, it fires at t+1 with probability exactly f(- ln(2^{sigma_l} - 1)) = q_l, since
   the weights of a_2..a_l add up to - ln(2 ts - 1) - ln(2^{sigma_l} - 1);

in rules 5 and 6 independently of the other neurons. Couple the network with the ideal chain in which rules 1
to 4 hold with certainty: they agree up to time tc + ts outside an event of probability at most
(n + A)(tc + ts) e^{-gamma/2} <= 1/4. The rest is about the ideal chain. If m = 0, no output fires from time 1
on. Let m >= 1.

In the ideal chain, from time 1 on only outputs with firing input fire. For t >= 1, with l the level of
k_{t-1}: if l = 0 then k_{t+1} = m; if l = 1 then k_{t+1} is Bin(k_t, r) (a *weak* step); if l >= 2 then
k_{t+1} is Bin(k_t, q_l) (a step *of level l*); for l >= 1 no output starts. Success, start, descent and fresh
times are defined as in [SQRT_TIME.md](SQRT_TIME.md), Section 2, and as there, for t >= 3 the state
(k_{t-1}, k_t) has k_t = 0, or is a start, or is a descent (k_{t-1} >= k_t >= 1), and after k_t = 0 a fresh time
v <= t + 3 follows (k_{v-1} = k_v = m). During a descent the values k_j do not increase, so the levels of the
steps do not increase.

Tail bounds for Z ~ Bin(K, p) with mean mu = K p: P[Z <= mu/2] <= e^{-mu/8}, P[Z >= 2 mu] <= e^{-mu/3}; the
second bound also holds with mu replaced by any mu' >= mu, in the form P[Z >= 2 mu'] <= e^{-mu'/3}.

**Lemma 1 (weak thinning; Lemma 1 of [SQRT_TIME.md](SQRT_TIME.md)).** Let 1 <= k_u < Theta_2 and
1 <= k_{u-1} < Theta_2. Then with probability at least 5/24 there is a success at some time in
[u, u + 5 ts s].

The proof given there uses only that all steps are weak while an output fires and the last value before the
step is below Theta_2 = 8^s, and s >= 4.

Call a time v >= 2 a *clean entry at level l*, 2 <= l <= A, if k_{v-1} and k_v lie in
[Theta_l, Theta_{l+1}), where Theta_{A+1} := infinity; call it a *weak entry* if k_{v-1} and k_v lie in
[1, Theta_2). A fresh time is a clean entry at the level of m, or a weak entry if m < Theta_2.

**Lemma 2 (one level).** Let 2 <= l <= A and let v be a clean entry at level l. Except with probability
(X_l + 1)(e^{-4^s/8} + e^{-4^s/3}) + e^{-2^s/16}, there is a time u <= v + X_l + 1 that is a clean entry at
level l - 1 (if l >= 3) or a weak entry (if l = 2).

*Proof.* Write q = q_l, Theta = Theta_l = q^{-3}. Let i > v be the first time with k_i < Theta. For
v <= j <= i the value k_{j-1} lies in [Theta, Theta_{l+1}), so the step from j to j+1 has level l. Consider
three bounds. (a) For v < j <= i: k_j is Bin(k_{j-1}, q) with k_{j-1} >= Theta, so k_j >= q k_{j-1}/2 >=
q^{-2}/2 except with probability e^{-q^{-2}/8}. (b) For v <= j < i: k_j >= Theta, so k_{j+1} <= 2 q k_j except
with probability e^{-q^{-2}/3}. (c) Given k_i >= q^{-2}/2, the value k_{i+1} is Bin(k_i, q) with mean at least
q^{-1}/2, so k_{i+1} >= q^{-1}/4 except with probability e^{-q^{-1}/16}.
If (b) holds at every step, then k_{v+x} <= k_v (2q)^x as long as v + x <= i. For l < A we have
k_v < Theta_{l+1} = 2^{3 sigma_{l+1}} and (2q)^x = 2^{-(sigma_l - 1) x}, and 3 s (sigma_l - 1) >=
3 (sigma_{l+1} - sigma_l) since sigma_{l+1} = s sigma_l and sigma_l >= s; so k_{v+X_l} < Theta. For l = A we have
k_v <= n <= 2^L and k_{v+X_A} <= 1 < Theta. Hence i <= v + X_l, and (a), (b) concern at most X_l + 1 steps;
q^{-2} >= 4^s and q^{-1} >= 2^s give the stated probability.
Put u = i + 1. Then k_{u-1} = k_i < Theta_l, k_u <= k_i, and k_u >= q^{-1}/4 = 2^{sigma_l - 2}. For l = 2 this is
at least 1, so u is a weak entry. For l >= 3 it is at least Theta_{l-1} = 2^{3 sigma_{l-1}}, because
sigma_l - 2 - 3 sigma_{l-1} = sigma_{l-1}(s - 3) - 2 >= 0 for s >= 4; so u is a clean entry at level l - 1. QED

**Lemma 3 (from a fresh time).** Let v be fresh. Except with probability 0.01 there is a weak entry
u <= v + Y.

*Proof.* Apply Lemma 2 at the levels l0, l0 - 1, ..., 2, where l0 is the level of m (nothing to do for
l0 <= 1). The time used is at most the sum of X_l + 1 over 2 <= l <= l0, which is at most Y. Lemma 2 is used
with X_l = 3s for l < A and X_A; the failure probability is at most 2 Y e^{-4^s/8} + A e^{-2^s/16}. With
2^s >= 16 L, A <= L, Y <= (A - 1)(3 s + 1) + L <= 4 L^2 and L >= 16 this is at most
8 L^2 e^{-32 L^2} + L e^{-L} <= 0.01. QED

**Lemma 4 (from a descent).** Let t >= 3 and let (k_{t-1}, k_t) be a descent. Except with probability 0.01
there is a time u <= t + Y + 1 with k_{u-1} < Theta_2 and k_u < Theta_2.

*Proof.* For 2 <= l <= A let tau_l be the first time j >= t with k_j < Theta_l, and tau_{A+1} = t - 1. Until
an output count is 0 the values k_j do not increase, and from the first 0 on the next value is 0 as well; a
value 0 is below every threshold, so it is enough to bound tau_2 while the values do not increase. Fix l and a time j > tau_{l+1} with k_{j-1} >= Theta_l and
k_j >= Theta_l. Then k_{j-1} has level l, the step from j to j+1 has level l, and k_{j+1} <= 2 q_l k_j except
with probability e^{-q_l^{-2}/3} <= e^{-4^s/3}. As in the proof of Lemma 2, this gives
tau_l <= tau_{l+1} + 1 + X_l (for l = A: k_t <= 2^L and tau_A <= t + X_A). Hence tau_2 <= t - 1 + Y, at most
Y + 1 steps are concerned, the failure probability is at most (Y + 1) e^{-4^s/3} <= 0.01, and u = tau_2 + 1
has the property. QED

**Lemma 5 (any state).** Under the hypotheses of the theorem let t >= 3. With probability at least 1/5 there
is a success at some time in [t, t + D].

*Proof.* If k_t = 0 or (k_{t-1}, k_t) is a start, a fresh time v <= t + 3 follows; by Lemma 3 and Lemma 1 a
success occurs by time v + Y + 5 ts s with probability at least 0.99 (5/24) >= 1/5. Otherwise the state is a
descent, and Lemma 4 gives u <= t + Y + 1 with k_{u-1}, k_u < Theta_2. If k_u >= 1, then u is a weak entry and
Lemma 1 gives a success by time u + 5 ts s with probability at least 5/24. If k_u = 0, a fresh time
v <= u + 3 follows and the first case applies. In all cases the success occurs by time
t + (Y + 1) + 3 + Y + 5 ts s = t + D, with probability at least 0.98 (5/24) >= 1/5. QED

**Proof of the theorem.** Apply Lemma 5 at the times 3, 3 + D, 3 + 2 D, ...: given the past, each block of D
steps contains a success with probability at least 1/5, so the first 7 blocks contain none with probability at
most 0.8^7 <= 1/4. With the coupling, the failure probability is at most 1/2, and a success at a time
t <= 3 + 7 D <= tc uses the times t, ..., t + ts <= tc + ts. The bound on D follows from
Y <= (A - 2)(3 s + 1) + L/(s^{A-1} - 1) + 2. QED

## 3. Scope

- The bound is asymptotic. The hypothesis s >= log2 L + 4 keeps the failure probabilities of the proof small
  and adds the term log log n; the simulation below uses smaller s. Under this hypothesis a_3 fires only when
  3 s^2 <= log2 n, so the third and higher levels act only for very large n.
- The gain over [1], Thm 5.32, is for short stability times: here the time is linear in ts, there it does not
  depend on ts.
- Failure probability 1/2; for failure probability delta the time grows by a factor O(log(1/delta)).
- For A = 2 and long stability times the choice of s in [SQRT_TIME.md](SQRT_TIME.md) gives the better bound
  O(sqrt(ts log n)); here the dependence on ts is linear.
- The lower bounds of [LOWER_BOUND_SHORT.md](LOWER_BOUND_SHORT.md) for A >= 3 have the exponent 1/(2^A - 1),
  so the exponent 1/A is not shown to be best possible for A >= 3.
- The constants are not optimized.

## 4. Simulation

`sim/many_inhibitors.py` (1 core, a few minutes; results in `sim/results/many_inhibitors.csv`).

Part 1, ideal chain (threshold rules exact) from the configuration in which no neuron fires, ts = 1, n = 2^L,
300 runs per input, worst mean time over the
tested numbers of firing inputs (powers of two and values around the thresholds). The column for one rate is
the network with survival probability 1/2 only; A = 2 uses s = round(sqrt L), A = 3 uses
s = round(L^{1/3}).

| log2 n | one rate | A = 2 | A = 3 |
|---|---|---|---|
| 27 | 83.0 | 44.9 | 42.6 |
| 48 | 141.9 | 62.8 | 58.2 |
| 62 | 184.1 | 74.4 | 54.2 |

Part 2, the network itself (all neurons simulated, random initial configurations), A = 3, n = 4096, s = 2
(a_2 fires from 64 firing outputs on, a_3 from 4096 on), 40 runs for each of 8 numbers of firing inputs and
ts = 1, 3: every run reached a valid output configuration that stayed fixed for ts further steps, with mean
times between 0.5 and 38.7 steps (printed by the script).

## Use of AI

The proof and the simulation were produced with Claude Fable 5.2 (Anthropic).

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-Take-All Computation in Spiking Neural Networks. arXiv:1904.12591.

[2] N. Lynch, C. Musco, M. Parter. Computational Tradeoffs in Biological Neural Networks: Self-Stabilizing
Winner-Take-All Networks. ITCS 2017. arXiv:1610.02084.

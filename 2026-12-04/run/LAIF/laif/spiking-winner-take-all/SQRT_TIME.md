# Winner-take-all with two inhibitors and stability time ts in O(sqrt(ts log n)) steps

Date: 30 Nov 2026.

## Result

In the stochastic spiking network model of [1], a symmetric network with two auxiliary inhibitors solves
winner-take-all on n inputs with stability time ts in convergence time O(sqrt(ts log n)), for
1 <= ts <= log2 n / (log2 log2 n)^2. For ts = 1 this is O(sqrt(log n)).

| Quantity | Previous best bound | Here |
|---|---|---|
| Convergence time tc of symmetric networks with two auxiliary inhibitors, stability time ts, failure probability 1/2 | upper bound O(log n) for every ts [1]; the lower bound Omega(log n / log log n) of [1], Thm 4.14 is proved for ts >= 32 ln n ln 2tc and conjectured there to hold for ts = O(1) | upper bound O(sqrt(ts log n)) for ts <= log2 n / (log2 log2 n)^2; O(sqrt(log n)) for ts = 1 |

Status: Claim (written proof below, simulation of the ideal chain up to n = 2^62 and of the network for
n = 4096). To our knowledge this network has not been stated before.

Since sqrt(ts log n) is below log n / (30 log log n) for every constant ts and large n, this hints that the
conjecture of [1] for ts = O(1) needs a stability time that grows with n. The comparison is asymptotic: with the
constants of the theorem below it starts at astronomically large n (log2 n of order 10^9 and more). Together with the lower bound Omega(log n) for long
stability times ([README.md](README.md)), the convergence time of this class depends on the stability time:
Theta(log n) for ts >= C ln n ln(2 tc + 2), and O(sqrt(ts log n)) for small ts.

The idea. With a long stability time one inhibitor is tied up: after it fires alone, a firing output must
survive with probability close to 1. With a short stability time a survival probability of 1 - 1/(2 ts) is
enough, so this inhibitor can thin the firing outputs by itself, and the second inhibitor is free for a much
stronger thinning by a factor 2^s while many outputs fire. About log n / s strong steps bring the number of
firing outputs below 8^s, and about ts s weak steps finish. With s = sqrt(log n / ts) both phases take
O(sqrt(ts log n)) steps.

Related work: in the model of [2], where the inhibitors fire after the outputs within a round, networks with
alpha inhibitors that thin the firing outputs at several rates reach expected time O(alpha log^{1/alpha} n).
The network here uses two thinning rates in the model of [1], where the inhibitors act one step late.

## 1. The network

Model of [1], Section 2: discrete time; a non-input neuron u fires at time t+1 with probability
f(sum of w(v,u) over the neurons v that fire at time t, minus b(u)), independently given the configuration at
time t; here f(x) = 1/(1 + e^{-x}). Inputs are fixed over time.

Let n >= 2, ts >= 1, s >= 2 an integer, q = 2^{-s}, r = 1 - 1/(2 ts), Theta = 8^s and gamma > 0. The network
E_{n,s,ts,gamma} has inputs
x_1..x_n, outputs y_1..y_n and two inhibitory auxiliary neurons a_1, a_2.

| Edge or bias | Value |
|---|---|
| w(y_i, a_1), w(y_i, a_2), all i | gamma |
| b(a_1) | gamma / 2 |
| b(a_2) | (Theta - 1/2) gamma |
| w(x_i, y_i) | 3 gamma |
| w(y_i, y_i) | gamma + ln(2 ts - 1) |
| w(a_1, y_i), all i | - 2 gamma |
| w(a_2, y_i), all i | - ln(2 ts - 1) - ln(2^s - 1) |
| b(y_i) | 2 gamma |

All other weights are 0. The network is a symmetric network in the sense of [1], Definition 4.2, with two
inhibitors, the class of [1], Thm 4.14.

**Theorem.** Let n >= 2^16, L = ceil(log2 n), 1 <= ts <= L/(log2 L)^2, s = ceil(sqrt(L/ts)),
X = 1 + ceil(L/(s - 1)), D = 2 X + 5 ts s + 10, tc >= 3 + 7 D and gamma >= 2 ln(4 (n + 2)(tc + ts)). Then
E_{n,s,ts,gamma} solves WTA(n, tc, ts, 1/2) ([1], Def. 2.7). Here D <= 14 + 13 sqrt(ts L), so
tc = O(sqrt(ts log n)) suffices.

## 2. Proof

Fix an input with m firing inputs and an initial configuration; k_t is the number of firing outputs at time t.

**Transition rules**, from the table (each threshold rule holds with probability at least 1 - e^{-gamma/2} per
neuron and step):

1. a_1 fires at t+1 iff k_t >= 1; a_2 fires at t+1 iff k_t >= Theta.
2. An output with silent input is silent at t+1 (potential at most gamma + ln(2 ts - 1) - 2 gamma, which is at
   most - gamma/2).

For an output with firing input:

3. if a_1 is silent at t, it fires at t+1 (potential at least gamma, or gamma - ln(2 ts - 1) - ln(2^s - 1),
   which is at least gamma/2, when a_2 fires without a_1, which happens at time 0 only);
4. if it is silent at t and a_1 fires at t, it is silent at t+1 (potential at most - gamma);
5. if it fires at t and a_1 alone fires at t, it fires at t+1 with probability exactly
   f(ln(2 ts - 1)) = 1 - 1/(2 ts) = r;
6. if it fires at t and a_1, a_2 fire at t, it fires at t+1 with probability exactly
   f(- ln(2^s - 1)) = 2^{-s} = q;

in rules 5 and 6 independently of the other neurons. Couple the network with the ideal chain in which rules 1
to 4 hold with certainty: they agree up to time tc + ts outside an event of probability at most
(n + 2)(tc + ts) e^{-gamma/2} <= 1/4. The rest is about the ideal chain. If m = 0, no output fires from time 1
on. Let m >= 1.

In the ideal chain, from time 1 on only outputs with firing input fire, and the pattern at a time t >= 1 is
P_t = ([k_{t-1} >= 1], [k_{t-1} >= Theta]). So for t >= 1: if k_{t-1} = 0 then k_{t+1} = m (rule 3); if
1 <= k_{t-1} < Theta then k_{t+1} is Bin(k_t, r) (a *weak* step); if k_{t-1} >= Theta then k_{t+1} is
Bin(k_t, q) (a *strong* step); in the last two cases no output starts. A *success* at time t is
k_t = ... = k_{t+ts} = 1 with the same output firing; then the output configuration is valid and fixed during
t, ..., t + ts.

For t >= 3 the state (k_{t-1}, k_t) is of one of three kinds: k_t = 0; or k_{t-1} = 0 < k_t = m (a start);
or k_{t-1} >= k_t >= 1 (a descent). After k_t = 0 the chain continues 0, then m, m: if k_t = 0 then
k_{t+3} = k_{t+2} = m at the latest (k_{t+1} = 0 if k_{t-1} >= 1, then m, m). Call a time v *fresh* if
k_{v-1} = k_v = m; then the step from v to v+1 is strong if m >= Theta and weak otherwise.

Tail bounds for Z ~ Bin(A, p) with mean mu = A p: P[Z <= mu/2] <= e^{-mu/8}, P[Z >= 2 mu] <= e^{-mu/3},
P[Z = 0] <= e^{-mu}.

**Lemma 1 (weak thinning).** Let 1 <= k_u = K < Theta and 1 <= k_{u-1} < Theta, and x = ceil(2 ts ln(2K)).
Then with probability at least 5/24 there is a success at some time in [u, u + x]. For s >= 4, x <= 5 ts s.

*Proof.* As long as an output fires, all steps from u on are weak and no output starts, so each of the K
outputs survives each step independently with probability r; put d = 1 - r = 1/(2 ts) <= 1/2. Let tau be the
first time at which at most one output fires. If j >= 2 outputs fire before the step to tau, the conditional
probability that exactly one survives, given that at most one does, is j r d^{j-1}/(j r d^{j-1} + d^j) =
j r/(j r + d) >= 2/3; for K = 1, tau = u. The surviving output then fires for ts further steps with
probability r^{ts} >= 1/2. Two given outputs both survive x steps with probability r^{2x}, and
r^x <= e^{-x/(2 ts)} <= 1/(2K), so tau > u + x has probability at most K^2 r^{2x}/2 <= 1/8. Hence a success
at tau <= u + x has probability at least (2/3)(1/2) - 1/8 > 1/5. With K < 8^s,
x <= ts (6 s ln 2 + 2 ln 2) + 1 <= 5 ts s for s >= 4. QED

**Lemma 2 (strong thinning).** Let L >= 16, s >= log2 L and let v be fresh. With probability at least 0.99 there is a time
u <= v + X + 1 with 1 <= k_u < Theta and 1 <= k_{u-1} < Theta.

*Proof.* If m < Theta take u = v. Let m >= Theta and let i > v be the first time with k_i < Theta. For
v <= j <= i the step from j to j+1 is strong, since k_{j-1} >= Theta, and A := k_{j-1} >= Theta = q^{-3}.
For each such j: k_j equals A or is Bin(A, q), so k_j >= q A/2 >= q^{-2}/2 except with probability
e^{-q^{-2}/8}; given this, k_{j+1} >= 1 except with probability e^{-q^{-1}/2}; and if k_j >= Theta, then
k_{j+1} <= 2 q k_j except with probability e^{-q^{-2}/3}. If the last bound holds at every step, then
k_{v+1+x} <= m (2q)^x, which is at most 1 for x = ceil(L/(s-1)), so i <= v + X and there are at most X + 1
strong steps. By a union bound all three bounds hold at all these steps except with probability
(X + 1)(e^{-4^s/8} + e^{-2^{s-1}} + e^{-4^s/3}) <= (L/3 + 3)(e^{-L^2/8} + e^{-L/2} + e^{-L^2/3}) <= 0.01
(s >= 4, 2^s >= L and L >= 16). Then u = i + 1 has
k_{u-1} = k_i in [1, Theta) and k_u in [1, k_i]. QED

**Lemma 3 (any state).** Under the hypotheses of the theorem let t >= 3. With probability at least 1/5 there
is a success at some time in [t, t + D].

*Proof.* If k_t = 0 or (k_{t-1}, k_t) is a start, a fresh time v <= t + 3 follows; by Lemma 2 and Lemma 1 a
success occurs by time v + X + 1 + 5 ts s with probability at least 0.99 (5/24) >= 1/5. Otherwise the state is
a descent. While two consecutive values k_j, k_{j+1} are at least Theta, the step from j+1 to j+2 is strong and
k_{j+2} <= 2 q k_{j+1} except with probability e^{-4^s/3}; so except with probability X e^{-4^s/3} <= 0.01
there is a time u <= t + X + 2 with k_{u-1}, k_u < Theta. If k_u >= 1, Lemma 1 gives a success by time
u + 5 ts s with probability at least 5/24. If k_u = 0, a fresh time v <= u + 3 follows and the first case
applies. In all cases the success occurs by time t + (X + 2) + 3 + (X + 1) + 5 ts s <= t + D, with probability
at least 0.98 (5/24) >= 1/5. QED

**Proof of the theorem.** s >= sqrt(L/ts) >= log2 L >= 4. Apply Lemma 3 at the times 3, 3 + D, 3 + 2 D, ...:
given the past, each block of D steps contains a success with probability at least 1/5, so the first 7 blocks
contain none with probability at most 0.8^7 <= 1/4. With the coupling, the failure probability is at most 1/2,
and a success at a time t <= 3 + 7 D <= tc uses the times t, ..., t + ts <= tc + ts. Finally
X <= 2 + (4/3) L/s <= 2 + (4/3) sqrt(ts L) and ts s <= sqrt(ts L) + ts <= 2 sqrt(ts L), which gives
D <= 14 + 13 sqrt(ts L). QED

## 3. Scope

- The stability time is at most log2 n / (log2 log2 n)^2. For longer stability times the networks of [1] with
  time O(log n) remain the best known, and for ts >= C ln n ln(2 tc + 2) the time Omega(log n) is needed.
- The bound is asymptotic: the factor 2^s pays off for large n (table below). A lower bound sqrt(ln n) / (30 (ln ln n)^{3/2}) for every
  stability time is in [LOWER_BOUND_SHORT.md](LOWER_BOUND_SHORT.md).
- Failure probability 1/2; for failure probability delta the time grows by a factor O(log(1/delta)).
- The constants are not optimized.

## 4. Simulation

`sim/sqrt_time.py`, part 1: the ideal chain for ts = 1 and n = 2^L, started with no firing neuron, 300 runs for
each of up to nine values of m (six powers of two between 2 and n, and 8^s - 1, 8^s, 2 * 8^s around the
threshold of a_2), with s the integer nearest to sqrt(L); the largest mean time over these m until the first
success, against the same network with s = 1 (halving only, the mechanism of the networks with time
O(log n)):

| L = log2 n | s | two rates | halving only |
|---|---|---|---|
| 9 | 3 | 32.4 | 34.4 |
| 16 | 4 | 44.5 | 51.7 |
| 25 | 5 | 52.8 | 79.9 |
| 36 | 6 | 56.0 | 109.4 |
| 49 | 7 | 64.9 | 142.7 |
| 62 | 8 | 72.3 | 179.6 |

The times of the two-rate network stay below 12 sqrt(L), those of halving above 2.5 L (asserted). Part 2: the
ideal chain at n = 2^60 for ts = 1, 2, 4, 8, 15 with s near sqrt(60/ts): largest mean times 60.9, 67.8, 104.5,
113.7, 144.7, below 10 sqrt(60 ts) (asserted). Part 3 simulates the network neuron by neuron for n = 4096,
s = 3, ts = 1 and 4, and m = 0, 1, 2, 300, 511, 512, 2048, 4096 from random initial configurations, 60 runs
each: every run reaches a valid output configuration that is unchanged for ts further steps. The simulations use smaller n and s than the theorem requires.

## Use of AI

The construction, the proof and the simulation were produced with Claude Fable 5.2 (Anthropic).

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-Take-All Computation in Spiking Neural Networks. arXiv:1904.12591.

[2] N. Lynch, C. Musco, M. Parter. Computational Tradeoffs in Biological Neural Networks: Self-Stabilizing
Winner-Take-All Networks. ITCS 2017, arXiv:1610.02084.

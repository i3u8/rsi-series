# Winner-take-all in constant time without a history period, with O(log n) auxiliary neurons

Date: 30 Nov 2026.

## Result

In the stochastic spiking network model of [1], Section 2 (no history period), winner-take-all on n inputs is
solved in convergence time O(log(1/delta)), independent of n, by networks with O(log n) auxiliary neurons:

- network C: ceil(log2 n) + 2 inhibitors, of which ceil(log2 n) read the inputs (Sections 1 and 2);
- network D: 4 ceil(log2 n) + 3 auxiliary neurons that read only the outputs and each other (Sections 3 and 4).

| Quantity | Previous best bound | Here |
|---|---|---|
| Number of auxiliary neurons for convergence time O(1) at constant failure probability, without history period | n - 1 by the priority network below ([1] notes that bounds for deterministic networks with Omega(n) auxiliary neurons are immediate); ceil(log2 n) + 1 inhibitors with a history period of two steps [1]; O(log n) inhibitors in the model of [2], where inhibitors fire after the outputs within a round; whether O(1) time needs history is asked in [1], Section 6.1.1 | ceil(log2 n) + 2 (reading inputs), 4 ceil(log2 n) + 3 (reading outputs only), no history period |

Status: Claim (written proofs below, with a simulation of both networks). Lean: the transition systems of both
networks, the bound 1/25 on the success probability of an attempt, and the margins of the output potentials
(Section 7). Not formalized: the probability space, the coupling with the ideal chain, Lemma 3, and the
combination into Theorems 1 and 2. To our knowledge these networks have not been stated before.

Priority network, for comparison: inhibitors a_1..a_{n-1}, where a_i fires iff output y_i fired (weight gamma,
bias gamma/2) and inhibits y_j for all j > i (weight - 2 gamma), and y_j has weight gamma from x_j and bias
gamma/2. The output of the firing input of lowest index fires alone after a constant number of steps, up to
the error e^{-gamma/2} per neuron and step. So the content of the result is the number of auxiliary neurons,
O(log n) in place of the n - 1 of this network.

The idea. In the O(log n)-inhibitor network of [1] the inhibitors estimate the number of firing outputs, which
changes from step to step, so the estimate is one step old when it acts; a history period repairs this. Here the
outputs are silent when they draw: silent outputs with firing input start with probability about 1/m, where m
is the number of firing inputs, so exactly one starts with constant probability. Network C reads m from the
inputs. Network D lets all outputs with firing input fire once, stores the level of their number in a delay
line of auxiliary neurons for a few steps, silences the outputs, and then draws.

"Constant time" is for constant failure probability: for delta = n^{-c} the bound is O(log n), in line with
the Omega(log n) high-probability bound of [2].

## 1. Network C: inhibitors that read the inputs

Model of [1], Section 2: discrete time; a non-input neuron u fires at time t+1 with probability
f(sum of w(v,u) over the neurons v that fire at time t, minus b(u)), independently given the configuration at
time t; here f(x) = 1/(1 + e^{-x}). Inputs are fixed over time. The model restricts incoming edges only for
input neurons (none), so auxiliary neurons may have incoming edges from the inputs ([1], Definition 4.1 notes
this); the networks constructed in [1] do not use such edges.

Let n >= 2, L = ceil(log2 n) and gamma > 0. The network C_{n,gamma} has inputs x_1..x_n, outputs y_1..y_n and
L + 2 inhibitory auxiliary neurons c_1, ..., c_L (counters), a_s (stability) and a_c (collision). Put
B = 2 gamma + (L + 1) ln 2.

| Edge or bias | Value |
|---|---|
| w(x_i, c_j), all i, j | gamma |
| b(c_j) | (2^j - 1/2) gamma |
| w(y_i, a_s), w(y_i, a_c), all i | gamma |
| b(a_s) | gamma / 2 |
| b(a_c) | 3 gamma / 2 |
| w(x_i, y_i) | B + gamma - ln 2 |
| w(y_i, y_i) | B |
| w(a_s, y_i), all i | - gamma |
| w(a_c, y_i), all i | - (B + gamma) |
| w(c_j, y_i), all i, j | - ln 2 |
| b(y_i) | B + gamma |

All other weights are 0. Inputs and outputs are excitatory and the auxiliary neurons are inhibitory, as the
model requires. There are no edges between auxiliary neurons, and the network is a symmetric network in the
sense of [1], Definition 4.2.

**Theorem 1.** Let n >= 2, ts >= 1, 0 < delta <= 1/2, tc >= 5 + 5 ceil(25 ln(2/delta)) and
gamma >= 2 ln(2 (n + L + 2)(tc + ts)/delta). Then C_{n,gamma} solves WTA(n, tc, ts, delta) ([1], Def. 2.7).

## 2. Proof of Theorem 1

Fix an input X with m firing inputs and an initial configuration. Let k_t be the number of firing outputs at
time t, and for m >= 1 let J = floor(log2 m) and p = 1/(1 + 2^{J+1}).

**Transition rules.** The potentials are computed from the table.

1. Counter c_j fires at t+1 iff m >= 2^j (potential (m - 2^j + 1/2) gamma, at least gamma/2 in absolute value).
   So from time 1 on exactly J counters fire (none if m = 0).
2. a_s fires at t+1 iff k_t >= 1, and a_c fires at t+1 iff k_t >= 2 (potentials (k_t - 1/2) gamma and
   (k_t - 3/2) gamma).
3. An output with silent input is silent at t+1 (potential at most B - (B + gamma) = - gamma).

For an output with firing input, at a time t >= 1 with J counters firing:

4. if it fires at t and a_c is silent at t, it fires at t+1 (potential at least
   B - ln 2 - gamma - J ln 2 >= gamma);
5. if it fires at t and a_c fires at t, it is silent at t+1 (potential at most - ln 2 - gamma);
6. if it is silent at t and a_s or a_c fires at t, it is silent at t+1 (potential at most - gamma);
7. if it is silent at t and a_s, a_c are silent at t, it fires at t+1 with probability exactly
   f(-(J + 1) ln 2) = p, independently of the other neurons.

In rules 1 to 6 the stated behaviour has probability at least 1 - e^{-gamma/2} per neuron and step. Couple the
network with the ideal chain in which rules 1 to 6 hold with certainty and rule 7 is unchanged: the two agree
up to time tc + ts outside an event of probability at most (n + L + 2)(tc + ts) e^{-gamma/2} <= delta/2. The
rest of the proof is about the ideal chain.

If m = 0, no output fires from time 1 on, which is the valid configuration. Let m >= 1. From time 1 on only
outputs with firing input fire (rule 3), and the pair (a_s, a_c) at a time t >= 1 is one of (0,0), (1,0), (1,1)
(rule 2).

Two kinds of configurations at a time t >= 1:
- *stable*: k_t = 1 and (a_s, a_c) = (1,0). By rules 2, 4 and 6 the next configuration is stable with the same
  firing output. So the output configuration is valid and fixed from t on.
- *idle*: k_t = 0 and (a_s, a_c) = (0,0).

**Lemma 1 (reaching idle or stable).** Some time t <= 5 is idle or stable.

*Proof.* Consider time 1.
- (a_s, a_c) = (1,1): k_2 = 0 (rules 5, 6). If a_s is silent at time 2, time 2 is idle. Otherwise k_3 = 0 and
  both auxiliary neurons are silent at time 3 (rule 2), so time 3 is idle.
- (a_s, a_c) = (1,0): k_2 = k_1 (rules 4, 6). If k_1 = 0, time 2 is idle. If k_1 = 1, time 2 is stable. If
  k_1 >= 2, the pattern at time 2 is (1,1), so k_3 = 0 with pattern (1,1) and k_4 = 0 with pattern (0,0):
  time 4 is idle.
- (a_s, a_c) = (0,0): if k_1 = 0, time 1 is idle. If k_1 >= 2, then k_2 >= 2 with pattern (1,1), k_3 = 0 with
  pattern (1,1), and time 4 is idle. If k_1 = 1, the pattern at time 2 is (1,0); if k_2 = 1, time 2 is stable,
  and otherwise k_3 = k_2 >= 2 with pattern (1,1), k_4 = 0 with pattern (1,1), and time 5 is idle. QED

**Lemma 2 (one attempt).** Let time t >= 1 be idle. Then one of the times t+1, ..., t+5 is idle or stable, and
with probability at least 1/25, given the configuration at time t, time t+2 is stable and the output
configuration is valid and fixed from t+1 on.

*Proof.* At t+1 each of the m outputs with firing input fires independently with probability p (rule 7), and
the pattern at t+1 is (0,0).
- k_{t+1} = 0: time t+1 is idle.
- k_{t+1} = 1: at t+2 the firing output fires again (rule 4), each of the other m - 1 outputs with firing input
  starts with probability p, and the pattern is (1,0). If none starts, time t+2 is stable. Otherwise
  k_{t+3} = k_{t+2} >= 2 with pattern (1,1), k_{t+4} = 0 with pattern (1,1), and time t+5 is idle.
- k_{t+1} >= 2: the pattern at t+2 is (1,1) and k_{t+2} >= 2, so k_{t+3} = 0 with pattern (1,1), and time t+4
  is idle.

The probability of the stable outcome is m p (1 - p)^{m-1} (1 - p)^{m-1}. With 2^J <= m < 2^{J+1}:
m p >= 2^J/(1 + 2^{J+1}) >= 1/3, and (m - 1) p/(1 - p) = (m - 1)/2^{J+1} < 1, so
(1 - p)^{2(m-1)} >= e^{-2(m-1)p/(1-p)} >= e^{-2}. Hence the probability is at least e^{-2}/3 > 1/25. QED

**Proof of Theorem 1.** By Lemma 1 some time t_0 <= 5 is idle or stable, and by Lemma 2 the attempts that start
at idle times follow each other at distances of at most 5 steps, each ending stable with probability at least
1/25 given the past. The probability that none of the first i = ceil(25 ln(2/delta)) attempts is stable is at
most (1 - 1/25)^i <= delta/2. Otherwise a valid output configuration is reached by time 5 + 5 i - 1 <= tc and
kept from then on. With the coupling, the failure probability is at most delta/2 + delta/2. QED

Content of the statement: an attempt from an idle time gives a valid configuration two steps later with
probability at least 1/25, for every n and m. The exact minimum of m p (1 - p)^{2(m-1)} over m <= 2^20 is
0.1353 (limit e^{-2}).

## 3. Network D: auxiliary neurons that read only the outputs

Let n >= 2, L = ceil(log2 n), gamma > 0 and B = 3 gamma + (L + 1) ln 2. The network D_{n,gamma} has no edge
from an input to an auxiliary neuron. Its 4 L + 3 auxiliary neurons:

| Neuron | Type | Incoming weights | Bias | Fires at t+1 iff |
|---|---|---|---|---|
| a_s | inhibitory | gamma from every y_i | gamma / 2 | k_t >= 1 |
| a_c | inhibitory | gamma from every y_i | 3 gamma / 2 | k_t >= 2 |
| G | excitatory | - gamma from every i_j, from a_s and from a_c | - gamma / 2 | no i_j, a_s, a_c fires at t |
| e_j, j <= L | excitatory | gamma from every y_i, (n + 1) gamma from G | (2^j - 1/2) gamma + (n + 1) gamma | G fires at t and k_t >= 2^j |
| d1_j | excitatory | gamma from e_j | gamma / 2 | e_j fires at t |
| d2_j | excitatory | gamma from d1_j | gamma / 2 | d1_j fires at t |
| i_j | inhibitory | gamma from each of e_j, d1_j, d2_j | gamma / 2 | e_j, d1_j or d2_j fires at t |

Output y_i: weight B + 2 gamma from x_i, B from itself, - 2 gamma from a_s, - (B + 2 gamma) from a_c,
- (gamma + 2 ln 2) from i_1, - ln 2 from i_j for j >= 2, and bias B + gamma. All other weights are 0. The
sign rules of the model hold: every outgoing weight of an inhibitory neuron is <= 0 and every outgoing weight
of an excitatory neuron is >= 0.

**Theorem 2.** Let n >= 2, ts >= 1, 0 < delta <= 1/2, tc >= 13 + 9 ceil(25 ln(2/delta)) and
gamma >= 2 ln(2 (n + 4 L + 3)(tc + ts)/delta). Then D_{n,gamma} solves WTA(n, tc, ts, delta).

## 4. Proof of Theorem 2

Notation as in Section 2. The last column of the table holds with probability at least 1 - e^{-gamma/2} per
neuron and step (each potential is at least gamma/2 in absolute value). For the outputs:

1. an output with silent input is silent at t+1 (potential at most - gamma);

and for an output with firing input:

2. if it fires at t and a_c is silent at t, it fires at t+1 (potential at least
   B - 2 gamma - (L + 1) ln 2 = gamma);
3. if it fires at t and a_c fires at t, it is silent at t+1 (potential at most - gamma);
4. if it is silent at t and a_s or a_c fires at t, it is silent at t+1 (potential at most - gamma);
5. if it is silent at t and none of a_s, a_c, i_1..i_L fires at t, it fires at t+1 (potential gamma);
6. if it is silent at t, a_s and a_c are silent at t, and exactly i_1..i_J fire at t for some J >= 1, it fires
   at t+1 with probability exactly f(-(J + 1) ln 2) = 1/(1 + 2^{J+1}), independently of the other neurons.

As in Section 2, couple the network with the ideal chain in which the table and rules 1 to 5 hold with
certainty and all other firing probabilities are unchanged (this includes outputs under other patterns of the
i_j, which occur only before time 5); they agree up to time tc + ts outside an event of probability at most
(n + 4 L + 3)(tc + ts) e^{-gamma/2} <= delta/2. The rest is about the ideal chain. For m = 0 no output fires
from time 1 on. Let m >= 1.

**Lemma 3 (the stored level is exact).** If G fires at a time t >= 1, then k_t = m. Hence at every time t >= 5
either no i_j fires or exactly i_1, ..., i_J fire, J = floor(log2 m); for m = 1 no i_j fires.

*Proof.* If G fires at t, none of a_s, a_c, i_j fired at t-1, so at time t every output with firing input fires
(rules 2 and 5) and no other output does (rule 1). So for t >= 2 the vector (e_j)_j at time t is zero or equal
to the vector ([m >= 2^j])_j. The same holds for d1 from time 3, for d2 from time 4, and for (i_j)_j, a
componentwise maximum of these, from time 5. QED

**The abstract system.** Describe the configuration at a time t >= 5 by
(min(k_t, 2), a_s, a_c, G, [some e_j fires], [some d1_j fires], [some d2_j fires], [some i_j fires]). By the
table, rules 1 to 5 and Lemma 3, the next abstract state is determined by the current one, except for the
number of outputs that start in a step of rule 6. Call a state *stable* if k_t = 1 and (a_s, a_c) = (1,0), and
*sampling* if k_t = 0, a_s and a_c are silent, some i_j fires and some e_j, d1_j or d2_j fires (so some i_j
fires at t+1 as well). The script `sim/const_time_outputs.py` enumerates all 384 abstract states for m >= 2
(256 for m = 1) and all outcomes of the steps of rule 6, and asserts:

- (S1) every successor of a stable state is stable (the same output keeps firing, by rules 2 and 4);
- (S2) for m >= 2, from every state a stable or sampling state is reached within 8 steps, and after a sampling
  state the next stable or sampling state is reached within 9 steps, whatever the outcomes of rule 6; for
  m = 1, from every state a stable state is reached within 6 steps (the enumeration for m = 1 also contains
  states with a firing i_j, which Lemma 3 excludes from time 5 on);
- (S3) from a sampling state at time t, if exactly one output starts at t+1 and no output starts at t+2, the
  state at t+2 is stable; a_s, a_c are silent and some i_j fires at t+1, so both steps are steps of rule 6.

**Lemma 4 (one attempt).** Let m >= 2 and let the state at a time t >= 5 be sampling. With probability at least
1/25, given the configuration at time t, the state at t+2 is stable and the output configuration is valid and
fixed from t+1 on.

*Proof.* By Lemma 3 exactly i_1..i_J fire at t and at t+1, with J = floor(log2 m) >= 1. By rule 6 each output
with firing input starts at t+1 with probability p = 1/(1 + 2^{J+1}), and at t+2 the outputs that fire keep
firing (rule 2) and each other output with firing input starts with probability p. The probability that
exactly one starts and then none is m p (1 - p)^{2(m-1)} >= 1/25, as in Lemma 2, and then the state at t+2 is
stable by (S3). QED

**Proof of Theorem 2.** For m = 1 a stable state is reached by time 5 + 6 by (S2). Let m >= 2. By (S2) a stable
or sampling state occurs by time 13, and sampling states follow each other at distances of at most 9 steps
until a stable state occurs; by Lemma 4 each sampling state leads to a stable state with probability at least
1/25 given the past (the outcome of the two draws after a sampling time t is known at the next sampling time,
which is at least t + 3 if an output started at t + 1, and uses new draws otherwise). So after i = ceil(25 ln(2/delta)) sampling states the probability that no stable state
has occurred is at most delta/2, and otherwise a valid output configuration is reached by time
13 + 9 (i - 1) + 1 <= tc and kept from then on by (S1). With the coupling, the failure probability is at most
delta. QED

One regular cycle of D from a configuration in which nothing fires, for m >= 2: all m outputs with firing
input fire for two steps (G fires at both, the e_j store the level of m); a_c silences them; a_s and a_c fire
once more and keep them silent for another step while the level moves along the delay line; then the outputs draw at two consecutive steps with
probability p. After the delay line has emptied, the cycle starts again unless a single output fires.

## 5. Scope

- Network C reads the inputs with its counters; network D has edges between auxiliary neurons and uses
  excitatory auxiliary neurons. Both are within the model of [1], Section 2; C is a symmetric network in the
  sense of [1], Definition 4.2, and D is not.
- The time is constant for constant delta and O(log(1/delta)) in general.
- The weights grow with gamma = O(log(n (tc + ts)/delta)); in D one weight is (n + 1) gamma.
- The lower bounds of [1], Section 4 concern one or two auxiliary neurons and are not affected.
- The constants are not optimized.

## 6. Simulation

`sim/const_time.py` (network C) and `sim/const_time_outputs.py` (network D) simulate the networks neuron by
neuron for n = 16, 256, 4096, several numbers m of firing inputs from 1 to n, and 200 runs each from random
initial configurations of all non-input neurons, with ts = 300. Every run reaches a valid configuration that is
kept for 300 steps. Mean convergence times (files `sim/results/const_time.csv`,
`sim/results/const_time_outputs.csv`):

| Network | n | m = 1 | m = 2 | m = n - 1 | m = n | largest mean over the tested m |
|---|---|---|---|---|---|---|
| C | 16 | 4.6 | 7.0 | 17.6 | 11.1 | 17.6 |
| C | 256 | 4.8 | 7.3 | 22.7 | 12.0 | 22.8 |
| C | 4096 | 4.9 | 7.2 | 23.8 | 12.3 | 24.6 |
| D | 16 | 4.3 | 19.8 | 35.6 | 26.3 | 35.6 |
| D | 256 | 4.7 | 20.2 | 41.5 | 31.5 | 48.8 |
| D | 4096 | 4.8 | 21.9 | 42.9 | 29.5 | 43.5 |

The scripts assert that all runs converge, and `sim/const_time_outputs.py` also runs the exhaustive check of
the abstract system used in Section 4.

## 7. Lean

`lean/WinnerTakeAll/ConstTime.lean` (Lean 4 with Mathlib, standard axioms; `lean/axioms.txt`).

- `NetC.next`: the transition system of network C on states (number of firing outputs cut at two, a_s, a_c).
  `NetC.reach`: from every state every path meets an idle or stable state within four steps (Lemma 1).
  `NetC.attempt`, `NetC.success`: after an idle state the next idle or stable state comes within five steps,
  and one start followed by no start gives a stable state (Lemma 2 without its probability).
  `NetC.stable_next`: a stable state stays stable with the same count.
- `NetD.next`: the abstract system of Section 4. `NetD.stable_next` is (S1); `NetD.reach`, `NetD.again` and
  `NetD.reach_one` are (S2); `NetD.success` is (S3).
- `attempt_prob`: for 2^J <= m < 2^(J+1) and p = 1/(1 + 2^(J+1)), m p (1 - p)^(2(m-1)) >= 1/25, the bound of
  Lemma 2 and Lemma 4. `sigmoid_level`: f(-(J+1) ln 2) = 1/(1 + 2^(J+1)).
- `potC_*`, `potD_*`: the bounds on the output potentials in the transition rules of both networks.
- `NetC.reach_sharp`, `NetD.reach_sharp`: three and seven steps do not suffice, so the step counts are not met
  trivially. `NetD.not_all_stable`: some paths never become stable, so the draws are needed.
  `NetD.drawsTwice_not_all`, `attempt_prob_lt_one`: the property of (S3) fails for some state, and the
  probability of `attempt_prob` is below one for m = 3.

## Use of AI

The constructions, the proofs, the simulations and the Lean file were produced with Claude Fable 5.2 (Anthropic).

## References

[1] N. Lynch, C. Musco, M. Parter. Winner-Take-All Computation in Spiking Neural Networks. arXiv:1904.12591.

[2] N. Lynch, C. Musco, M. Parter. Computational Tradeoffs in Biological Neural Networks: Self-Stabilizing
Winner-Take-All Networks. ITCS 2017, arXiv:1610.02084.

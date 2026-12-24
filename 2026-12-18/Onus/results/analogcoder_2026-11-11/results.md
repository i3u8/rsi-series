# PD-RL results: ext:analogcoder (analogcoder-14-d8caf4e)

**in-sample, full-benchmark scoring as in MILO; held-out claims come from other benchmarks**

| dataset | model | effort | n test tasks x k | H0 pass% [CI] | H-PD pass% [CI] | delta pp [CI] | reading | accepted changes | cost |
|---|---|---|---|---|---|---|---|---|---|
| ext:analogcoder | claude-opus-5-5 | high | 19 x 5 | 78.9 [62.1, 92.6] | 82.1 [65.3, 95.8] | +3.2 [-3.2, 10.5] | not proven | 0 (H-PD = H0) | $50.32 |

Paired final on the test split: H0 vs H-PD, 19 task(s) x k=5 per arm. Pass rates and the delta are means over tasks; 95% CIs from a hierarchical bootstrap (tasks, then runs; seed 20261110, 2000 resamples), cross-checked by a paired sign-flip permutation test (p_gain 0.2744, p_loss 0.8867, exact). Reading: 'proven gain' only when the whole delta CI is above 0 AND the permutation p_gain is below 0.025; 'proven loss' likewise below 0; otherwise 'not proven' (both tests must agree).

| arm | runs | cost | cost per run | input | cache read | cache write | output | thinking (part of output) |
|---|---|---|---|---|---|---|---|---|
| H0 | 95 | $10.5657 | $0.1112 | 908 | 3968059 | 511841 | 360464 | 89472 |
| H-PD | 95 | $10.1987 | $0.1074 | 916 | 3934691 | 463834 | 354448 | 80443 |

**in-sample, full-benchmark scoring as in MILO; held-out claims come from other benchmarks.** Every oracle-valid task is scored in the final, the tasks the search used and the check split included, so this is not a held-out estimate.

Breakdown of the same final by registered task group (descriptive; the headline above is over all tasks):

| group | tasks | H0 pass rate | H-PD pass rate | delta (pp) | 95% CI (pp) | reading |
|---|---|---|---|---|---|---|
| headroom tasks (>= 1 prior H0 failure; searched and checked) | 4 | 20.0 | 25.0 | 5.0 | [-15.0, 30.0] | not proven |
| always-pass tasks (every prior H0 run passed) | 11 | 94.5 | 96.4 | 1.82 | [-5.45, 10.91] | not proven |
| tasks without a prior H0 record (final only) | 4 | 95.0 | 100.0 | 5.0 | [0.0, 20.0] | not proven |

No change was accepted, so H-PD is the same harness as H0: any delta here is run-to-run noise, not an effect.

A/B on val: accepted=False lower bound=-0.1 permutation p_gain=0.3125 k_ab=5 protected=['p1', 'p15', 'p5']
Protected tasks (pre-registered fixed subset of the always-pass tasks (distinct from the check split)), candidate minus incumbent pass rate; each holds when >= -0.2 (the non-inferiority margin: at k=5 a margin of 0.2 lets one run in five regress): p1 +0.00, p15 +0.00, p5 +0.00.

Followed change (secondary): the share of B runs whose transcript shows the behaviour the change asks for (its expected_behaviour spec), beside the share that had the change in context and the share of A runs that show the same behaviour without it (control).
- dispose H1 (The agent writes a separate testbench that includes the delivered file and runs sweep, AC or transient analyses across a range before finishing.): followed 0/35 (0.00); in context 1.00; control 0.00; not accepted; note to the next fixer: previous change was in context but not acted on in 35/35 runs; make the instruction more direct, place it earlier, or phrase it as a required step
- dispose_r2c1 H2 (The agent runs a functional PySpice analysis beyond op(): a DC sweep of a named source, an AC analysis or a transient. It does this from a verification script and checks the results against the spec.): followed 35/35 (1.00); in context 1.00; control 0.06; not accepted
Run total cost (cost guard): $50.3165.
Round 1: agreed classes ['no-self-verification']; candidates: H1 (no-self-verification): rejected; incumbent after: H0.
Round 2: agreed classes ['no-self-verification', 'interface-mismatch']; candidates: H2 (no-self-verification): rejected; incumbent after: H0.

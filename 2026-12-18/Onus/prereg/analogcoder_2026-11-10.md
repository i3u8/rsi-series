# Pre-registration: PD-RL on AnalogCoder, Aida+ and plain Claude (2026-11-10, full benchmark)

Split mode: full_benchmark (in-sample)

This document fixes the protocol of the first paper result BEFORE any of its runs. It
replaces the earlier version of the same date (split mode prior, test 10 / val 5 / search 4),
which no run used: under it no real fix could be accepted (one val task with headroom). The
user chose this full-benchmark protocol on 2026-11-10.

**Recorded hash.** Both run configs pin this file by sha256 (`prereg_sha256` in
`loop/pdrl_loop/configs/paper_analogcoder_{aidaplus,claude}.json`). The launch gate
(`fleet/launch_run.sh` -> `pdrl_loop prereg-check`) refuses a config when this file is absent
or has another hash, when it lacks the line `Split mode: full_benchmark (in-sample)` above
(the only thing that allows the split overlap of section 4), and when the registered check
split could never accept a change (`plan.acceptance_power`). A run refuses to start when this
file is present with another hash, halts at the split when the oracle pool or the sizes are
not the registered ones, and records the path and hash in its manifest (`preregistration`).
Any change to this file is a new pre-registration with a new hash, made before the run it
governs.

## 1. What is compared

Two agents, each in its own run, under the same protocol:

| Arm | Agent | Model | Effort | Config |
|-----|-------|-------|--------|--------|
| Aida+ | the product agent, product chat path, agent-package harness | the product default, pre-registered as `claude-opus-5-5` (stage 0 halts at $0 if prod resolves to any other model) | medium | `paper_analogcoder_aidaplus` |
| Claude | plain caged `claude -p` (ext-bench bare driver), text harness | `claude-opus-5-5` | high (as analogcoder-6) | `paper_analogcoder_claude` |

Per arm, PD-RL searches for a better harness H-PD starting from H0 (Aida+: the pristine
`agent_packages` tree; Claude: the neutral open start harness), then scores H-PD against H0
on the WHOLE benchmark. The two arms differ only in agent, model, effort, their own prior H0
record (so their own headroom tasks) and their own runtime limits (run ceiling, final per-run
ceiling, turn limit; `_differences` in each config). No claim compares the two arms
statistically; their H0 and H-PD levels are reported side by side as description.

## 2. Hypotheses

- **Primary (per arm).** Delta = pass rate of H-PD minus pass rate of H0 over all 19 tasks,
  paired by (task, rep). H1: Delta > 0. Tested on the final stage only. **In-sample:** the
  final scores the tasks the search and the A/B used (full-benchmark scoring, as MILO,
  arXiv 2609.38349, scores its benchmark including its search tasks). Held-out claims come
  from other benchmarks, never from this run.
- **Secondary (per arm, descriptive).** (a) The same delta on the headroom tasks and on the
  always-pass tasks separately (section 8). (b) Followed-change rate: the share of scored
  B-arm A/B runs (and of scored H-PD final runs) whose transcript shows the behaviour the
  candidate change asks for (section 7), beside the in-context rate and the A-arm control
  rate. Neither enters the acceptance rule.

## 3. Tasks and exclusions

AnalogCoder has 24 tasks. Recorded exclusions: **p23, p24** (`adapters/exclusions.json`, kept
in every report). **p18, p19, p20** fail the dataset's own grader with their reference
solution (gold bias mismatch; oracle on pdrl-eda 2026-11-09: 19 of 22 pass) and are never
scored. The pool is the 19 oracle-valid tasks: p1-p17, p21, p22 (`expect_pool` in both
configs). The run re-runs the oracle (or reads the VM oracle file of the same day) and
records it; any other pool halts the split (`SplitMismatch`) before any agent run.

## 4. Splits (split mode full_benchmark)

Rule (`loop.FULL_BENCHMARK_RULE`, `loop.full_benchmark_split`), from the pre-registered prior
H0 record of the SAME agent (frozen into the configs, `prior_h0`):

- **Headroom tasks** = every pool task with at least one failure in that record.
  **Search = check (val) = the headroom tasks.**
- **Always-pass tasks** = every pool task whose prior H0 runs all passed.
- **No prior record** (deterministic rule): neither headroom nor protected; scored in the
  final only, and reported as their own group.
- **Protected** = 3 always-pass tasks, the ones with the most prior runs first, ties broken
  by a shuffle with seed **20261110**; distinct from the check split.
- **Final = all 19 tasks.**

The search / check / protected tasks are also final tasks. This overlap is allowed only in
this mode and only under a pre-registration that declares it (the line under the title);
every other split mode keeps the guard that only a `--smoke` run may share a task between the
final and the search. Registered sizes (`--sizes` search/check/final): Aida+ 5/5/19, Claude
4/4/19; other sizes halt the split.

Prior H0 records (`python -m pdrl_loop prior-h0 --only-runs <run>`):

- **Aida+**: run `analogcoder-10-4a1af41` (the 2026-11-09 screen, =
  `_results/analogcoder_screen_2026-11-09.json`), 36 H0 tries. p8 and p9 have one try each.
- **Claude**: the 35 H0 records of run `analogcoder-6-4121224` (effort high). p2, p6, p13 and
  p17 have none.

Resulting splits (from the dry run; the run writes them to `split.json` with their hash before
any agent run):

| Arm | Search = check (prior passes/runs) | Protected | Always-pass, not protected | No prior record |
|-----|------------------------------------|-----------|----------------------------|-----------------|
| Aida+ | p4 1/2, p8 0/1, p9 0/1, p12 0/2, p16 1/2 | p1, p5, p21 (2/2) | p2, p3, p6, p7, p10, p11, p13, p14, p15, p17, p22 (2/2) | none |
| Claude | p8 0/3, p9 1/3, p12 0/3, p22 2/3 | p1, p5, p15 (3/3) | p3, p4, p11, p16, p21 (1/1); p7, p10, p14 (3/3) | p2, p6, p13, p17 |

## 5. Procedure (per arm)

Up to **2 rounds, 1 candidate per round**. Round 1: H0 on the headroom tasks at k_search 2;
round 2: the incumbent on the headroom tasks at k_search 2 (fresh runs). The jury (Claude,
GPT, Kimi) reads the stripped transcripts (no grader output); a finding class needs 2 of the 3
seats. With agreement, the fixer (claude-opus-5-5, effort high) proposes one harness change
plus a declarative unit test and an `expected_behaviour` spec (required). The leak check
rejects any change, test string or spec that names a task, module, testbench string or graded
value. The fixer sees transcripts and pass/fail only, never grader output; after a rejected
A/B whose candidate was in context but followed in fewer than half of its scored B runs, the
next round's fixer of the SAME finding class also gets the note "previous change was in
context but not acted on in N/M runs; make the instruction more direct, place it earlier, or
phrase it as a required step" (a fixer of another class never gets it). No agreement: no
fixer, no A/B that round. No failed search run: the search stops. Rounds stop early on budget
(section 10).

## 6. Acceptance rule (each A/B)

A/B: the headroom (check) tasks + the 3 protected tasks, k_ab **5** per arm, candidate (B)
against FRESH runs of the current incumbent (A), interleaved. The criteria are hashed into the
A/B report before its first run. Accept iff ALL of:

1. the one-sided lower bound (alpha 0.05) of the mean per-task gain over the headroom tasks
   from a hierarchical bootstrap (tasks, then runs within task and arm; 2000 resamples, seed
   20261110) is > 0;
2. the paired sign-flip permutation test on the headroom (task, rep) pairs gives one-sided
   p_gain < 0.05;
3. every protected task holds: B pass rate - A pass rate >= -0.2 (non-inferiority margin, not
   a test: at k 5 one run in five may regress).

An accepted candidate becomes the incumbent at once. No multiplicity correction across the up
to 3 A/Bs.

**Power, checked before any run** (`plan.acceptance_power`, printed by the dry run, enforced
by the split and the launch gate). Best case (every headroom task fixed in all 5 B runs, the
control at its prior rate): Aida+ lower bound 0.64, Claude 0.50, both p_gain < 0.0001:
acceptable. A realistic fix, three headroom tasks fixed in 4 of 5 runs and the rest equal:
Aida+ (p4, p8, p9) lower bound 0.08, Claude (p8, p9, p12) 0.15, both p_gain 0.001: accepted.
Identical arms are never accepted (the lower bound of a zero gain is 0, not > 0). Unit tests
pin all three (`tests/test_paper_analogcoder.py`).

## 7. Followed-change measure

Each candidate's `expected_behaviour` spec (1-6 regex patterns over the agent's own tool calls
and text; `behaviour.py`) is matched against every run's raw transcript: `followed_change`
true/false for A/B arm B and for the final H-PD arm; null for H0, for the A/B control arm A and
for an H-PD equal to H0. The A arm is matched as well, as a negative control (`control_rate`:
the behaviour without the change). A spec regex with nested or alternation-holding quantified
groups, or with more than one unbounded wildcard, is a rejected fixer attempt; matching runs in
a child process with a 20 s limit, past which the run's value is null (`match_timeout`), so a
slow pattern can never hold back a paid run's record. Reported per A/B (ab report,
results.json, results.md): followed n/m, rate, in-context rate (Aida+: the prompt audit; the
text harness renders every file into the prompt, so it is 1.0 by construction,
`in_context_basis` says which), control rate; and the final H-PD rate.

## 8. Final stage and statistics

Paired H0 vs H-PD on **all 19 tasks** at k_final **5** per arm (190 runs), fresh runs, both
arms at the same FIXED per-run ceiling (reserved before the search starts). Statistic: mean
over tasks of the per-task pass-rate difference. 95% CI from the hierarchical bootstrap
(tasks, then runs); paired sign-flip permutation p (exact up to 14 differing pairs, else 20000
seeded Monte Carlo flips). Reading words, exactly:
**"proven gain"** only when the CI lies above 0 AND one-sided p_gain < 0.025; **"proven loss"**
only when the CI lies below 0 AND p_loss < 0.025; otherwise **"not proven"** (`reading_basis`
records which test held). When nothing was accepted, H-PD is H0 and the delta is run-to-run
noise; the report says so.

The headline is over all 19 tasks. Beside it, the same statistic on each registered group:
headroom tasks, always-pass tasks, and (Claude) tasks without a prior record (results.json
`breakdown`, results.md table). Every results file carries the label **"in-sample,
full-benchmark scoring as in MILO; held-out claims come from other benchmarks"**.

Floors (refused below them): final tasks >= 10, k_final >= 3, k_ab >= 5, tolerance <= 0.2, at
least one protected task.

## 9. Infra errors (not task failures)

A run is infra when the grader errored, the driver left no workspace copy, the CLI or cage
failed before any model call, or the runner flagged it (Aida+: pre-model driver error, model or
effort drift from stage 0, a package read outside the harness copy, a candidate probe failure).
Each is retried up to 2 times; a slot still infra drops its whole (task, rep) pair from both
arms, counted and listed. An A/B whose candidate reached no scored B run's context is infra
(`candidate_not_in_context`), never a rejection. A non-empty product store halts the run.
Timeouts, budget ceilings after model calls and wrong answers stay failures.

## 10. Caps (USD, model spend; user decision 2026-11-10: Aida+ <= $255, Claude <= $120, $375 in all)

The user asked for about $240 (Aida+) and $110 (Claude), adjustable within 10% so that 2 rounds
fit at the high per-run estimate, never above $260 / $120; the caps below are the smallest that
do so for Aida+ and the limit for Claude.

| Arm | Cap | Per-run reservation (search) | Fixed final per-run ceiling | Final reserve (190 runs) | Rounds that fit (dry run, low / high per-run estimate) |
|-----|-----|------------------------------|-----------------------------|--------------------------|--------------------------------------------------------|
| Aida+ | 255 | $1.00 ceiling + $1.64 call bound | $0.82 | 2 x 19 x 5 x $0.82 + $1.64 = $157.44 | 1 round: cap needed $193.73 / $207.08; 2 rounds: $227.73 / $254.58; both fit at the high estimate |
| Claude | 120 | $0.75 ceiling + $1.64 call bound | $0.42 | 2 x 19 x 5 x $0.42 + $1.64 = $81.44 | 1 round: cap needed $96.34 / $101.73; 2 rounds: $108.98 / $119.83; both fit at the high estimate |

**Final ceilings, derivation.** The rule: 1.25 x the most expensive PASSING run on record for
the agent, rounded up to the cent, so that no past passing run would have been cut.
- Aida+: the most expensive passing run is $0.649128 (analogcoder-10-4a1af41, h0 p15; all 36 of
  that screen's runs cost <= $0.65; the smoke runs analogcoder-8-7140564 and
  analogcoder-9-71ea3a2 had no passes in 18 runs). 1.25 x $0.649128 = $0.8114 -> **$0.82**.
- Claude: the most expensive passing run is $0.674573 (analogcoder-6-4121224, final p22; the
  next is $0.378, and analogcoder-3/-4/-5 stay below $0.37). 1.25 x $0.674573 = $0.8432 ->
  $0.85, which needs a reserve of 190 x $0.85 + $1.64 = $163.14 (and a run ceiling >= $0.85)
  and a cap of about $202 for 2 rounds: over the $120 limit. Even 1.25 x the second most
  expensive pass ($0.47) does not fit 2 rounds. The ceiling is therefore **$0.42**, the highest
  that fits 2 rounds at the high estimate under $120; it is above 178 of the 179 passing runs of
  analogcoder-6 (section 11).

**Rounds.** 2 rounds fit both arms at the high estimate. A 3rd round would need Aida+
$261.73-302.08 and Claude about $122-138 (low-high), over the limits, so `rounds` = 2.

Per round: Aida+ 5 x 2 = 10 search runs + 2 x (5 + 3) x 5 = 80 A/B runs; Claude 4 x 2 = 8 +
2 x (4 + 3) x 5 = 70; plus 3 judge and up to 2 fixer calls ($0.50 each). Estimates per run:
Aida+ $0.35-0.50 (screen mean $0.35, max $0.65), Claude $0.13-0.20 (analogcoder-6 mean
$0.12). Before each fixer call and each round the loop checks the step's expected cost
(the metered mean so far, at least the estimate) against what is left above the final reserve
and stops the search cleanly (`budget_stop`) when it does not fit; the final then runs with
what was accepted, from the reserve, which the search can never touch. The cost guard never
lets a reservation cross the cap; an overspend halts the run. What the reserve does NOT cover:
the agent CLI checks its budget only after each model call, so a final run can end above its
$0.82 / $0.42 ceiling by part of one call. The reserve holds one worst-case call ($1.64) for
that in total, not per run (190 per-run call bounds would not fit any cap). Should the final's
overages add up past it, the guard refuses the next final run (never a cap crossing) and the
run halts as `CapExceeded` before the final is complete; it is then reported as halted, not as
a result. So under these caps both rounds run when the runs cost up to the high estimate, and
a mid-A/B budget stop is recorded as a rejection.

## 11. Limitations, registered before the run

- **In-sample.** The final scores the very tasks the search failed on and the A/B accepted
  on. A gain on the headroom tasks is partly selection: a change accepted because it moved
  those tasks is then scored on them again (with fresh runs). The always-pass breakdown is the
  closest thing to an out-of-search check inside this benchmark; held-out claims come from
  other benchmarks.
- **Small check split.** 5 (Aida+) / 4 (Claude) headroom tasks: a change must move about three
  of them in most runs to be accepted; a change that fixes one task perfectly is not.
- **Prior records are thin.** Aida+ p8 and p9 have one prior try each; Claude's p3, p4, p11,
  p16, p21 one each; four Claude tasks have none. A task's group can be wrong; the fresh H0
  runs of the final show it, and the group of every task is fixed here, not after the run.
- **Fixed final ceiling (Claude only).** Scoring all 19 tasks at k 5 (190 final runs) inside
  the $120 Claude cap needs a final per-run ceiling ($0.42) below one prior passing run of
  analogcoder-6 ($0.675, final p22; 1 of its 179 passes). A run like it would fail in the final,
  in both arms alike (the paired comparison stays fair; the absolute pass rate can be slightly
  below an uncapped run's). The Aida+ ceiling ($0.82) is above every prior Aida+ run, so it
  cuts no past pass.

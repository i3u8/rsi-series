# Field-study analysis (`pdrl_analysis`)

Analysis tooling for a set of paired A/B experiments, each comparing a base harness with a
changed harness on the same cases. It answers two questions:

1. **Per experiment:** how large is the change, how sure is it, and does the propose / dispose
   accept rule keep it?
2. **Across experiments:** how often would noise be kept as an improvement, and how many real
   gains kept, by each acceptance rule the paper compares (Table XIV): naive keep-the-best,
   CI only, CI + controls, adapted RRSI and propose / dispose?
3. **Per suite:** is a suite's mean gain real when each harness change counts once (the
   change-level suite reading)?

Standard library only, $0, offline. The statistics are the loop's own functions in
`pdrl_loop.stats` (`paired_final`, `sign_flip_test`, `decide`, `wilson_lcb`); this package adds
the file format, the roles and the simulator around them.

**Data status.** Only a small synthetic example ships
(`examples/synthetic_pairs.csv`, drawn from a seeded generator, `synthetic.py`). The real
field-study data is not in this repository; it is to be added, anonymised, after the author's
review. No number in this directory describes a real experiment.

## Input schema

One CSV, one row per (experiment, case, rep): the base and the branch outcome of that pair.

| Column | Type | Meaning |
|---|---|---|
| `experiment_id` | text | one A/B experiment (one harness change, one run of it) |
| `case_id` | text | the case (task); unique within its experiment |
| `case_role` | `finding`, `control` or `other` | `finding`: a case the change is meant to fix (the gain is measured here). `control`: a case the change must not move. `other`: neither |
| `rep` | integer | the repetition; the base and the branch run of one rep form a pair |
| `base_score` | number in [0, 1], or empty | outcome under the base harness: 1 / 0 for a pass / fail checker, or a judge-panel mean |
| `branch_score` | number in [0, 1], or empty | outcome under the changed harness |

Rules the loader enforces (`paired.load_pairs`): every column above is present (extra columns
are ignored); a case has one role within an experiment; a (experiment, case, rep) appears once;
a score outside [0, 1] is refused. A row with an empty score on either side is an incomplete
pair (for example an infra error) and is dropped from both arms. An experiment that marks no
case as `finding` is measured on all its non-control cases, and the output says so
(`gain_basis`).

## Method

- **Delta** = mean over cases of (mean over reps of branch - mean over reps of base).
- **95% interval:** hierarchical percentile bootstrap: cases are resampled with replacement,
  then reps within each case and arm. Fixed seed.
- **Permutation test:** paired sign-flip on the (case, rep) differences, one-sided p for a
  gain and for a loss; exact up to 14 differing pairs, else 20,000 seeded Monte Carlo flips.
- **Reading:** "proven gain" only when the interval lies above 0 AND p_gain < 0.025; "proven
  loss" only when it lies below 0 AND p_loss < 0.025; otherwise "not proven".
- **Accept rule with controls** (`paired.accept`): proven gain on the gain cases AND every
  control case holds, meaning its branch mean is no more than 0.2 below its base mean (a
  non-inferiority margin; `--tolerance`).
- **Acceptance rules** compared by the simulator (output key prefix in brackets):
  - *naive* [`naive`]: keep when the mean gain is above 0.
  - *CI only* [`ci_only`]: the one-sided 97.5% hierarchical bootstrap lower bound of the paired
    gain is above 0. Controls are ignored.
  - *CI + controls* [`ci_controls`]: CI only AND every control holds under rule T (no control
    case's mean falls by more than 0.2).
  - *adapted RRSI* [`rrsi`]: keep when the mean gain exceeds a noise tolerance, the |1st
    percentile| of 2,000 random half-splits of that experiment's own base reps
    (`false_win.rrsi_delta`; reported per experiment under `rrsi`). No significance test and no
    control check.
  - *propose / dispose* [`pd`]: the accept rule above (lower bound > 0, sign-flip p_gain <
    0.025, controls hold under rule T).
- **False-win simulator** (`false_win.false_win_study`): every comparison is built from the
  base arm only, so any gain is noise.
  - `split_half`: each case's base reps are split at random into two halves, one as pseudo
    base and one as pseudo branch. Keys `naive_positive_delta_rate`, `ci_only_accept_rate`,
    `pd_accept_rate`, `rrsi_accept_rate` (with Wilson intervals). Controls are not split, so
    `pd_*` here is the interval + permutation reading only (`columns` says so).
  - `best_of_k`: one shared pseudo-incumbent and k pseudo-candidates, each drawing a case's
    reps with replacement from its base reps. *Naive* keeps the best candidate when its mean
    beats the incumbent's; every other rule tests that best candidate. Reported for each k
    (default 1, 4, 8): `naive_keep_best_false_win_rate`, `ci_only_false_win_rate` (controls
    ignored), `ci_controls_false_win_rate`, `rrsi_false_win_rate`, `pd_false_win_rate`, with a
    95% interval over experiments for naive, RRSI and PD (`best_of_k_columns` labels them).
  - `controls`: the real base vs branch comparison on control cases, as natural nulls.
  - `power` (optional): every rule on the real data of chosen experiments and on bootstrap
    replicates of it, to show what each rule costs in real gains kept:
    `<rule>_accepts_real_data`, `<rule>_wilson95` and `replicate_<rule>_accept_rate_mean`
    for `<rule>` in naive, ci_only, ci_controls, rrsi, pd.
  The new rules read what the accept rule already computed (or, for RRSI, their own seeded
  RNG), so adding them changed no earlier number.
- **Change-level suite reading** (`suites.suite_cluster_reading`): input one record per
  experiment (`suite`, `change_id`, `gain`, in round order). Each change counts once (its last
  round by default, `per_change="mean"` for the mean of its rounds). Per suite: `mean_gain`,
  `ci95_over_changes` (percentile bootstrap over changes), `p_gain` (one-sided sign-flip test
  over changes, exact up to 16 changes), `p_floor`, `holds` (lower bound > 0 AND p_gain <
  0.025) and `can_reach_alpha`. With n changes the smallest attainable p is 1/2^n, so a suite
  of 5 changes or fewer can never reach p < 0.025.

Limits: the percentile bootstrap is too narrow with few cases, which is why the permutation
test must agree; the bootstrap resamples the reps of each arm separately (the loop's registered
method), so only the permutation test uses the rep-by-rep pairing; `best_of_k` assumes the reps of a case are independent draws; a null built
from one experiment's base arm inherits that experiment's case mix.

## Commands

```bash
uv run python -m pdrl_analysis analyse --pairs src/pdrl_analysis/examples/synthetic_pairs.csv
uv run python -m pdrl_analysis false-win --pairs src/pdrl_analysis/examples/synthetic_pairs.csv \
  --n-sim 200 --ks 1,4,8 --power-on accepted
uv run python -m pdrl_analysis suites --gains gains.csv   # columns suite, change_id, gain
uv run python -m pdrl_analysis example --check    # the shipped example regenerates exactly
```

Each prints JSON (`--out FILE` writes it). From Python:

```python
from pdrl_analysis import load_pairs, analyse, false_win_study, suite_cluster_reading
data = load_pairs("pairs.csv")
per_experiment = analyse(data)
noise = false_win_study(data, ks=(1, 4, 8), power_on=per_experiment["accepted"])
suites = suite_cluster_reading(
    [{"suite": "s1", "change_id": "c1", "gain": 0.4}, {"suite": "s1", "change_id": "c2", "gain": 0.1}]
)
```

## The synthetic example

Six made-up experiments (`synthetic.DESIGN` has each case's pass probabilities), 130 rows:

| Experiment | Built as | Reading | Accepted |
|---|---|---|---|
| `syn-01-clear-gain` | large gain, controls steady | proven gain | yes |
| `syn-02-no-change` | same pass rate in both arms | not proven | no |
| `syn-03-gain-control-drops` | large gain, one control falls | proven gain | no (control moved) |
| `syn-04-small-gain` | small gain, 3 reps | not proven | no |
| `syn-05-loss` | large loss | proven loss | no |
| `syn-06-judge-scores-no-roles` | judge-panel scores, no case marked as a finding | proven gain | yes |

`examples/synthetic_expected.json` holds the full output for these rows (analysis at 2,000
bootstrap draws; simulator at 40 simulations per experiment for best-of-k, 20 split-half draws per
experiment and 50 replicates per experiment for power; each part reports its own counts). On the null comparisons of this
example the naive rule keeps noise in about 41% of single-candidate tries and 81% of
best-of-8 tries; propose / dispose keeps it in 0% and about 2%. These figures only show the
tool working on made-up rows.

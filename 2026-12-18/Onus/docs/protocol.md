# PD-RL protocol

This is the protocol the loop implements. A paper run fixes its parameters in a
pre-registration document (`prereg/`) pinned by sha256 in its config; the document wins where
it is more specific.

## Arms and harness

- **Agent.** The bare Claude Code CLI (`claude -p`), one caged process per run, with exactly six
  generic tools (Bash, Read, Write, Edit, Glob, Grep), no web tools, no MCP servers, no user
  settings or memory (`pdrl_bench/ext_common/bare_driver.py`). Other agents need an agent plugin
  (`pdrl_loop/plugins.py`).
- **Harness.** A directory of text: `system_prompt.md`, `skills/<name>.md`, `tools.json`
  (`{"guidance": {tool: note}}`). It renders to one system prompt; with no skills and no notes
  it is `system_prompt.md` byte for byte, so H0 equals the bare baseline. A candidate is ONE
  file edit of at most 6000 added characters (`harness.py`).
- **H0** is the dataset's neutral base prompt. **H-PD** is the last accepted candidate, or H0.

## Stages

1. **split.** Only oracle-valid tasks (the reference solution passes the dataset's own grader,
   checked at $0) enter any split. Search, check (val) and test are drawn with a recorded seed,
   optionally stratified by the benchmark's category. Protected tasks are drawn distinct from
   the check split. Split modes:
   - `default`: seeded draw of fixed sizes.
   - `screen`: test first; every other eligible task is screened by H0 (`screen_k` runs);
     tasks with headroom (H0 pass rate < 1) go to val, then search; saturated tasks only to
     the protected split.
   - `prior`: groups from a recorded prior H0 record (`--prior-h0`, frozen into the config).
   - `full_benchmark`: search = check = the headroom tasks from the prior record; protected =
     always-pass tasks; the final scores every oracle-valid task (in-sample). Allowed only under
     a pinned pre-registration that declares `Split mode: full_benchmark (in-sample)`.
   - `smoke`: one task reused across stages; results are stamped as no claim.
2. **h0.** H0 on the search tasks (`k_search` runs each).
3. **jury.** Three judges (Claude, GPT, Kimi; one seat each) read the stripped transcripts and
   name finding classes. A class needs 2 of the 3 seats. Fewer than 2 seats answering: the
   silent seats are retried once, then the round is `jury_quorum_failed`. No failed search run:
   no judge is called and the search stops. Each seat has its own output cap
   (`jury.SEAT_MAX_TOKENS`, Kimi 32,000; `--judge-max-tokens-seat kimi=32000` overrides): a
   reasoning model spends its reasoning inside that cap. A seat whose reply has no parseable
   JSON (an empty reply, or an explicit `null` findings field) is asked once more with "answer
   in the required JSON now" (`retried_empty`; the first reply is kept in
   `raw/<seat>.first.txt`); still none, it is a missing vote under the same 2-of-3 rule. The
   cost guard reserves each call at its seat's cap, and the round pre-check prices the jury per
   seat, twice for the retry. A quorum retry refused at the final-stage reserve is a budget
   stop, not `jury_quorum_failed`.
4. **fix.** For an agreed class, the fixer proposes one harness change, a declarative unit test
   (`must_contain` / `must_not_contain` over the rendered prompt) and, where required, an
   `expected_behaviour` spec (regexes over the agent's own tool calls and text). Rejected
   attempts (leak, shape, size, no-op, slow regex) are retried up to the attempt limit.
5. **dispose.** Paired A/B on the check split plus the protected tasks: candidate (B) vs fresh
   runs of the current incumbent (A), interleaved, `k_ab` per arm. The acceptance criteria are
   hashed into the A/B report before its first run. Full profiles run up to `rounds` rounds of
   search -> jury -> fix -> dispose, `max_candidates` per round, each against the current
   incumbent; an accepted candidate becomes the incumbent at once.
6. **final.** Paired H0 vs H-PD on the test split (all tasks in `full_benchmark` mode),
   `k_final` per arm, fresh runs, both arms at one fixed per-run ceiling reserved before the
   search starts.
7. **results.** `results.json`, `results.md`, `final_results.json`.

## Statistics

- **Statistic.** Mean over tasks of the per-task pass-rate difference (B - A, or H-PD - H0).
- **CI.** Hierarchical bootstrap: resample tasks, then runs within task and arm (seeded,
  `n_boot` resamples, default 2000).
- **Permutation test.** Paired sign-flip over (task, rep) pairs; exact up to 14 differing
  pairs, else seeded Monte Carlo.
- **Acceptance (A/B).** Accept iff the one-sided lower bound (alpha, default 0.05) of the gain
  over the check tasks is > 0, the permutation p_gain < alpha, and every protected task holds:
  B - A >= -`tolerance` (a non-inferiority margin, not a test). Comparisons use a 1e-9 margin,
  so an exact-zero gain is never accepted through rounding. No multiplicity correction.
- **Power check.** Before any run, `plan.acceptance_power` checks that a realistic fix could be
  accepted on the registered check split; an unpowered protocol halts at the split unless the
  config allows it.
- **Reading.** "Proven gain" only when the final CI lies above 0 AND one-sided p_gain < 0.025;
  "proven loss" symmetrically; otherwise "not proven". `reading_basis` records which test held.
- **Floors** (full profiles): final tasks >= 10, k_final >= 3, k_ab >= 5, tolerance <= 0.2, at
  least one protected task.

## Full method (config `full_method`)

Everything above is the propose/dispose core, which every pinned config ran. A config with a
`full_method` object adds the parts of the paper's method the core leaves out
(`loop.full_loop`); without it none of this runs.

| Piece | What it does | Module |
|---|---|---|
| Mining | Each seat returns issues: runs, severity, category, what happened, what a senior engineer expected, root cause, general fix. A finding needs two counted seats on the SAME issue (same category, a shared run, content overlap >= `same_issue_min_overlap`), or an outside seat's high-severity issue confirmed by the in-house seat on the named runs. Every jury file (core too) records each seat's answer status (`seat_health`: answered, answered_empty, answered_after_retry, reasoning_exhausted, unparseable, error). | `findings.py` |
| Staging + synthesis | Each confirmed finding becomes a staged case (golden-set schema, `expert_status: pending`) and N synthesized variants of its task's family; each variant's reference is graded by the benchmark's own grader ($0) before use and dropped when it fails or copies the source task. Variants are the A/B check set; the original task stays for the final. Stored under `staged/`, never shown to the jury, the fixer or the agent outside their A/B runs. | `staging.py`, adapter `variants.py` |
| Failing-then-passing | The fixer rejects a test that passes on the incumbent; the A/B re-checks it at acceptance. | `fixer.py`, `full_loop._ab_core` |
| Grader evidence | On by default (`full_method.jury.grader_evidence`). Each run the jury reads (calibration, mining, confirm) carries the grader's own evidence after its stripped, leak-checked transcript, labelled as grader output: what the grader reports as wrong (for example its failure output or the parts that differ from the reference, never the reference itself). Jury only: the agent never sees it; findings copied from it are scrubbed before staging and the fixer. The judge still names WHY (the cause class); the evidence says WHAT. | `evidence.py` |
| Calibration | Held-aside graded runs: each seat says pass/fail with the outcome hidden; catch rate and kept-pass rate with n and Wilson 95% CI; floors and minimum n fixed in the config. With grader evidence on, pass/fail becomes an evidence-reading check (same floors) and a seat must also reach `cause_floor` cause agreement: the share of grader-failed runs where its cause class equals another seat's (chance level and a chance-corrected value reported, not gated). Only calibrated seats count; a resume refuses a calibration recorded under another protocol. | `calibration.py` |
| Controls | Nearest always-pass tasks (same category, then circuit family, then size), qualified by `k_base` base runs that all pass (SD <= `max_sd`). MOVED/HELD: pass/fail, any rep that passed on A and fails on B; scored, CI excludes 0 or abs(delta) > 2 x base SD. No non-inferiority margin; every control must be HELD. | `controls.py`, `fullstats.py` |
| Clustered A/B | Variants of one finding are one cluster: the statistic is the mean over clusters, the bootstrap resamples clusters then tasks then runs, the sign-flip weights each pair by its cluster; `effective_n` = clusters. | `fullstats.py` |
| A/A + sham-harm | The dispose step with candidate = incumbent (an accept is a false accept) and with a deliberately harmful instruction (detected = rejected and a control MOVED or the gain < 0). | `full_loop._null_checks` |
| Stopping + breadth | Up to `max_candidates` per round from distinct confirmed findings; stop after two rounds with no new high-severity finding, or at `rounds`. | `full_loop` |
| Per-kind metrics | Final and A/B results per task kind under each kind's own metric, never only a combined pass (for example a benchmark mixing transcription and sizing tasks reports each under its own metric). | `kinds.py` |

Split mode `functional` searches and finals ONE task (in-sample) and is stamped
"FUNCTIONAL CHECK, no claim": a pipeline check of the full method, not an improvement claim.

## Followed-change measure

Each candidate's `expected_behaviour` spec is matched against every run's raw transcript:
`followed_change` for A/B arm B and the final H-PD arm, and for arm A as a negative control
(`control_rate`). Matching runs in a child process with a time limit (null on timeout). After a
rejected A/B whose candidate was in context but followed in fewer than half of its B runs, the
next fixer of the same class is told so. For a text harness every file is in the prompt, so the
in-context rate is 1.0 by construction; a runner that captures the session prompt checks it
against that prompt.

The spec is grounded in what the agent really does:

- The fixer prompt carries verbatim excerpts of the tool calls the agent made in the round's
  failing runs (`behaviour.tool_excerpts`: tool name + JSON input, never output, leak terms
  redacted, at most 30 items / 7,000 chars), and the patterns are asked for on those idioms.
- Before the A/B the spec is checked on the round's incumbent runs (`behaviour.validate_on`,
  `spec_validation` in fix.json and the state). No match there is a `spec_unvalidated`
  warning; the A/B still runs.
- After the A/B, a spec that matched no B run, no A run and none of those incumbent runs is
  unreliable: `rate` and `control_rate` are null with `null_reason: spec_matched_nothing`,
  `reliable: false`, and no "not acted on" note goes to the next fixer. `ab_report.json`,
  `results.json` and `results.md` report it (results.md marks the A/B UNRELIABLE; the final
  H-PD rate is null when every accepted change's spec matched nothing). The other unreliable
  reasons: `no_spec` (nothing to measure), `no_matchable_runs` (no scored B or control
  transcript could be matched), and `spec_baseline_unchecked` (0 in both arms but the pre-A/B
  check was unavailable: the rates stand and the note is sent, flagged).

## Leak guards

- Judges and the fixer see stripped transcripts and pass / fail only: test runs cut, verdict
  lines removed, any tool-output line that echoes a grader or testbench string redacted. A line
  the agent's own tools printed in any run of the batch is environment output, not grader
  output.
- A proposed change, unit test or behaviour spec that names a task, module, testbench string or
  graded value, or quotes a reference solution, is rejected.

## Infra errors

A run is infra when the grader errored, the driver left no workspace copy, the CLI or cage
failed before any model call, or the runner flagged it. It is retried (`--infra-retries`, default
2) as a fresh run under the cost guard; a slot still failing is dropped from both arms of every
paired comparison and listed (`n_excluded_infra`). A runner exception before any model call
that persists halts the run. Timeouts, budget ceilings after model calls and wrong answers are
failures.

## Cost guard

One hard cap per run (`--cap-usd`), enforced before each call:

- every agent run reserves its ceiling (`run_ceiling_usd`) plus one call bound (full context +
  the enforced output cap at the model's price); judges and the fixer reserve their bound;
- the final stage's reserve (`final_reserve_run_usd` x runs + one call bound) is kept back from
  the start; a search reservation that would eat into it is refused and the search stops
  cleanly (`budget_stop`), then the final and results run;
- a call that settles above its reservation sets `overspend_stop`: every later reservation is
  refused until the bound is fixed and the run is resumed with `--clear-overspend` (recorded);
- a model with no price is refused.

Resume a halted run with the same `--run-id` (finished stages and runs are reused; the ledger is
replayed), or start a new run id from it with `--seed-from` (its spend counts against the new cap).

## Logging contract

Run id: `<dataset>-<attempt>-<loop code hash>` (7 hex of a sha256 over the loop package). The run
dir holds `manifest.json` (identity, config, models, harness hash, split, VM, repo sha and dirty
state, grader hash, licence, exclusions, pre-registration, status, spend), `events.jsonl`,
`calls.jsonl` (one row per model call; sum the `is_total=false` rows), `ledger.jsonl`,
`runs.jsonl` (one row per agent run), per-stage JSON, `results.*`, `stage_markers.log`, and
`transcripts/` (raw, audit only; never committed). `repo_state/` archives the diff when `src/` was
dirty.

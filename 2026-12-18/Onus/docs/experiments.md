# Experiment catalogue (plain Claude, AnalogCoder)

Every experiment this repository can run with the bare Claude agent (`claude -p` in the Linux
cage, text harness) on AnalogCoder, the one benchmark adapter it ships: what it is, its config,
the command, how big a cap to pass, what it costs and how long it takes, and what it writes. For
the one published paper result, the step-by-step reproduction is
[`docs/reproduce/analogcoder_2026-11-11.md`](reproduce/analogcoder_2026-11-11.md); the
protocol itself is [`docs/protocol.md`](protocol.md). Other benchmarks need their own adapter
under `src/pdrl_bench/<name>/` (the generic `pdrl_loop.adapters.ext` loads any of them).

## One entry point

```bash
bash scripts/run_experiment.sh analogcoder KIND [--cap USD --yes-spend] [--task-list FILE] \
     [--vm NAME] [--machine TYPE] [--keep-vm] [--print-only] [-- extra pdrl_loop run args]
```

| KIND | Cost | Config | What runs |
|---|---|---|---|
| `plan` | $0, local | `--for screen\|smoke\|full\|paper` (default full) | the dry run: split, runs per stage, the cap each round count needs; no cloud, no key |
| `verify` | $0 model; VM time | none | create + provision a VM, then the oracle and cage checks (`fleet/verify_eda.sh`), then teardown |
| `screen` | paid | `screen_claude` | H0 on every eligible task, k = 2, then stop |
| `smoke` | paid | `smoke_v2` | the whole loop at toy sizes (3/3/3, k 1-2): a pipeline check, labelled SMOKE |
| `full` | paid | `full_claude` | the full loop (5/4/10, up to 4 rounds x 2 candidates, k_ab 5, k_final 3), not pre-registered |
| `paper` | paid | `paper_analogcoder_claude` | the pre-registered paper run; refused unless its config pins a prereg (`prereg_path` + `prereg_sha256`) |

The VM is an EDA VM, n2-standard-16 (n2-standard-32 when the run has parallel tries, see
below); `--machine TYPE` (or `PDRL_MACHINE_TYPE`) overrides it. `--task-list FILE` (task ids,
one per line) restricts the pool.

A paid kind is refused without `--cap USD` (no default cap exists) and without `--yes-spend`.
The paid path is: `net_fw` -> `create_vm` (with a dead-man limit of 6 h smoke, 12 h screen,
36 h full / paper) -> `provision_vm` -> `$0 verify` -> `push_keys` -> `api_preflight` (< $0.01)
-> a local dry run against the oracle the VM just produced -> `launch_run` -> `follow_run`
(re-followed up to 3 times when the stream drops) -> `teardown_sync` -> `teardown_all <vm>` ->
`teardown_verify`. Any failure once the VM exists still syncs and tears down (`--keep-vm` keeps
it). `--print-only` prints every command and exits without any cloud call. Extra arguments after
`--` go to `pdrl_loop run` (and to the dry run), e.g. `-- --exclude p1,p2`.

Prerequisites (GCP project and service account in `fleet/fleet.env`, quota, `PDRL_KEYS_CMD`,
the pinned AnalogCoder clone under `$PDRL_EXT_SRC/src/`): README and the reproduce doc,
sections 1-2.

## $0 checks (no cloud, no key)

| Check | Command |
|---|---|
| Every published number regenerated from its saved records and compared; prereg hashes; every config's plan; the analysis example | `bash scripts/reproduce.sh check` |
| Every experiment with its config, prereg hash, expected spend, cap, $0 or paid | `bash scripts/reproduce.sh list` |
| Unit and integration tests, incl. every config's dry run and the published result | `uv run pytest -q` |
| Offline self-checks of the loop | `uv run python -m pdrl_loop selftest` |
| A published result re-derived from its per-run table | `uv run python -m pdrl_loop rebuild-results --published results/analogcoder_2026-11-11` |
| Pre-registration hash and A/B power | `uv run python -m pdrl_loop prereg-check --config paper_analogcoder_claude --repo .` |
| Plan of any experiment | `bash scripts/run_experiment.sh analogcoder plan --for <kind> --cap <USD>` |
| Plan, by hand | `python -m pdrl_loop run --adapter ext:analogcoder --config <cfg> --cap-usd <USD> --dry-run --oracle-run results/oracle_2026-11-11/oracle_analogcoder.json` |
| Whole launch / follow path with a fake model, on a VM ($0 model; VM time) | `bash fleet/dryrun_vm.sh eda` |

The oracle record in [`results/oracle_2026-11-11/`](../results/oracle_2026-11-11/README.md)
lets every config dry-run from a checkout with no clone. A paid run always uses the oracle its
own VM produced.

## AnalogCoder: measured cost and size

Per-run cost is the measured agent-run cost (cost-guard ledger) of plain Claude, effort high.
"Run" = one agent try at one task. Time is wall time per run on one VM, runs serial within a
stage (with parallel tries a stage takes about runs / parallel x this; see "Parallel tries").
Judges and fixer add about $0.5 per call, about 5 calls per round.

| Benchmark | Adapter | Licence | Oracle pool (2026-11-11) | Model | Cost per run, mean (max) | Time per run | Source |
|---|---|---|---|---|---|---|---|
| AnalogCoder | `ext:analogcoder` | MIT | 19 of 22 (p23/24 excluded) | Opus 5.5 | $0.11 ($0.39 final; $0.675 once) | ~0.75 min | paper run analogcoder-14 |

## Experiments

The caps below are what to pass as `--cap`. Each comes from the dry run's `cap needed` at the
high per-run estimate (the cost guard reserves every run's ceiling plus one worst-case call,
and the final stage's whole reserve from the start, so the cap is well above the expected
spend). Always run `plan` first: it prints the arithmetic for your pool.

| Kind | Config | Runs | Expected spend | Cap | Time |
|---|---|---|---|---|---|
| Screen | `screen_claude` | 38 (19 tasks x 2) | ~$4.2 | 20 | ~30 min |
| Smoke | `smoke_v2` | about 27-36, 5 judge / fixer calls | $4.43 measured | 9 | 30-90 min |
| Full | `full_claude` | 240 at 1 candidate per round, up to 400 at 2; 4 rounds | $36-92 | 105 | ~4 h |
| Paper | `paper_analogcoder_claude` | 346 at 2 rounds | see below | 120 | ~5.5 h |

**Screen.** Output: `split.json` (per-task H0 pass rate, headroom vs saturated), `runs.jsonl`,
the spend. A screen is the prior H0 record a later `prior`, `full_benchmark` or `held_out` run
registers.

**Smoke.** Output: a run dir whose `results.md` is labelled SMOKE (no claim).

**Full.** Final 2 arms x 10 tasks x 3. The run stops a round that would not fit (budget stop)
and the final always runs from its reserve. Output: run dir with `results.md` / `results.json`
(H0 vs H-PD on the held-out test split), `ab_report.json`, `rounds.json`, the harness diffs.
Not pre-registered: a paper claim needs a pinned prereg. `full_analogcoder` is the older
AnalogCoder-only form of `full_claude` (same protocol, its own run ceilings).

**Paper.**

| Config | Status | Design | Cap | Spend | Time |
|---|---|---|---|---|---|
| `paper_analogcoder_claude` | registered (`prereg/analogcoder_2026-11-10.md`, sha256 pinned); run 2026-11-11 | full benchmark, in-sample: 19 tasks, check = 4 headroom, 3 protected, 2 rounds, k_ab = k_final = 5 | 120 | $50.32 | ~5.5 h |

### The full method (`full_method`)

The configs above run the propose/dispose core. A config with a `full_method` object runs the
full PD-RL method (`loop.full_loop`, protocol "Full method"): judge calibration on grader labels
(with the judges reading each run's grader evidence and calibrated on cause agreement; protocol
"Grader evidence"), RLNVR mining (same-issue 2-of-3, outside-high confirmed in-house, per-seat
status), staged cases with synthesized variants validated by the benchmark grader (fail-first),
nearby controls with the MOVED/HELD rule, the failing-then-passing test enforced, a clustered
A/B, the stopping rule, and the A/A and sham-harm checks. Without `full_method` none of it runs
and every decision is unchanged, so the pinned configs reproduce as before; the only artifact
field it adds there is `seat_health` in each jury file (each seat's answer status). No shipped
config sets `full_method`: the paper's single end-to-end check of it ran on one task of a public
analog benchmark whose adapter is not in this repository, and its records are not released.

## Parallel tries

`parallel` (config key, or `--parallel N`; default 1 = serial) runs up to N agent tries of a
stage at once (a thread pool; each try is its own caged `claude -p`, API-bound). It changes the
wall time only:

- **Same run, same numbers.** The (rep, task, arm) slots, their order (an A/B alternates the
  arm order across reps), the run ids, the per-try records and their order in `runs.jsonl` and
  the agent rows of `calls.jsonl` are those of the serial run: each finished try is first
  written to `runs_unordered.jsonl` (crash safety) and committed in slot order. Stats, the jury's
  input, results and resume therefore match the serial run. A resume commits a try found only
  in `runs_unordered.jsonl` without paying for it again. On an error no new try starts; the
  tries already running finish and are kept, then the stage stops as the serial run would.
- **The cap stays hard.** Every try in flight holds its own reservation (its ceiling + one
  worst-case call), and a reservation that does not fit on top of all open ones is refused. The
  final reserve holds one call bound per final try in flight (min(N, final tries)), the search
  pre-check leaves room for N tries' full reservations, and the dry run's `cap needed`,
  `final-stage reserve` and `smallest workable cap` include the same terms (N = 1 gives the
  serial numbers). Expect a higher cap for the same expected spend.
- **Grading.** AnalogCoder grading is limited host-wide by lock files
  (`grade_slots`, `--grade-slots`; default one per CPU when N > 1, else 1 = the single lock of
  every recorded run). With more than one slot each grader runs with `OMP_NUM_THREADS=1`
  (and OpenBLAS / MKL / numexpr / vecLib at 1 thread), so concurrent ngspice decks no longer
  oversubscribe the CPU (the cause of the 300 s ngspice timeouts that made grading serial).
- **Before a paid parallel run ($0 oracle re-check).** `fleet/verify_eda.sh` (part of every
  paid path and of `run_experiment.sh analogcoder verify`) grades the AnalogCoder oracle
  twice: serial, then with `--grade-slots $(nproc)` and one thread per grader, and prints
  `grade_parallel analogcoder ... verdicts_identical=true|false`. A paid run with parallel
  tries launches only when it is `true`. To check ahead of time: `bash
  scripts/run_experiment.sh analogcoder verify --machine n2-standard-32` ($0 model; VM time).
  AnalogCoder already showed identical verdicts with `OMP_NUM_THREADS=1`
  (`adapters/exclusions.json`).
- **Machine.** A run with N > 1 gets an n2-standard-32 VM (`--machine` overrides).
- The analog stage-0 cage tool probe runs once (under a lock). A failed probe now fails every
  later try at $0, serial runs included; before this change an infra retry after a failed probe
  went ahead without a verified cage.
- A runner that does not declare itself parallel-safe (product-agent plugins) runs serial
  whatever N says (recorded as a `parallel` event; the manifest records `parallel` and
  `grade_slots`).

## Outputs, results and comparison

- **Run dir** (`$PDRL_STORE/<run id>/`, pulled by `follow_run.sh`): `manifest.json` (identity,
  models, cap history, code commit, prereg), `split.json`, `runs.jsonl`, `calls.jsonl`,
  `ledger.jsonl`, `ab_report.json` and `rounds/`, `harness/`, `results.json`,
  `final_results.json`, `results.md`; transcripts and grader logs (never published).
- **Results** are written by the loop's last stage on the VM from the run's own files;
  `python -m pdrl_loop rebuild-results --run DIR` regenerates them at $0.
- **Publishable copy:** `python -m pdrl_loop publish-results --run DIR --out results/<name>
  --oracle <oracle file>` (aggregates, per-run pass/fail table, harness diffs; machine paths,
  VM host and GCP project scrubbed; no transcripts, task text or grader output), then
  `rebuild-results --published results/<name>` re-derives every number from the table.
- **Across runs:** `python -m pdrl_loop summarize --runs $PDRL_STORE --out FILE.md`.
- **Live tracker:** `PDRL_TRACKER_OUT=<file.json>` with `follow_run.sh`.

## Reproducing each published record

`bash scripts/reproduce.sh check` runs every "$0 regeneration" below and exits 1 on a mismatch.
"From scratch" re-runs the agent: it is paid, its numbers will differ run to run, and it needs
the prerequisites of the [reproduce guide](reproduce/analogcoder_2026-11-11.md), sections 1-2.

| Record | $0 regeneration (what is recomputed) | From scratch | Spend / cap | Config; pre-registration |
|---|---|---|---|---|
| [`results/analogcoder_2026-11-11`](../results/analogcoder_2026-11-11/README.md) | `--only analogcoder`: final, breakdown, both A/B decisions and spend from `runs.csv` + `model_calls.csv` (39 checks), and the headline quoted in the docs | `bash scripts/run_experiment.sh analogcoder paper --cap 120 --yes-spend` | $50.32 measured / cap 120 | `paper_analogcoder_claude`; `prereg/analogcoder_2026-11-10.md`, sha256 `42a148b822b3c51da537e86a64bbe6fb5bbf612c8874672849e8365ce749c489` |
| [`results/oracle_2026-11-11`](../results/oracle_2026-11-11/README.md) | `--only oracle_records`: the README counts from the record, and the paper run's copy of it | `bash scripts/run_experiment.sh analogcoder verify` | $0 model; VM time | none |

Limits of the $0 path, stated once: the oracle record needs the pinned clone and grader (a VM).
Screens, smokes and full runs have no published record: `reproduce.sh list` gives their
commands, caps and prereg hashes, and `check` dry-runs each plan. The analysis module
(`src/pdrl_analysis/`) ships with a synthetic example, regenerated by `--only analysis_example`.

## Rules that hold for every experiment

- Infra errors are retried (`--infra-retries`, 2) and never count as task failures.
- Every paid call reserves its worst case against the one hard cap before it starts; an
  unpriced model is refused; a cap raised on a resume is recorded.
- A halted run continues under a new id with `--seed-from <halted run dir>` (finished stages
  and agent runs reused), within the same cap.
- No research-only licences: the benchmark's licence is re-checked from the pinned clone and
  recorded in the manifest.
- Teardown always ends with `teardown_verify.sh` showing every fleet list empty.

<p align="center">
  <img src="docs/assets/onus-banner.png" alt="Onus: guilty until proven better. Self-improving tool-using agents without verifiers." width="100%">
</p>

<h1 align="center">
  <img src="docs/assets/onus-logo.png" alt="" width="40" align="center">
  Onus: Guilty Until Proven Better
</h1>

<p align="center"><b>Self-Improving Tool-Using Agents Without Verifiers</b></p>

<p align="center">
  <a href="https://arxiv.org/abs/2612.21080"><img src="https://img.shields.io/badge/arXiv-2612.21080-DE0A03?style=for-the-badge&labelColor=0B0F12" alt="arXiv 2612.21080"></a>
  <a href="https://arxiv.org/pdf/2612.21080"><img src="https://img.shields.io/badge/paper-PDF-16889A?style=for-the-badge&labelColor=0B0F12" alt="Paper PDF"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache%202.0-A8CED4?style=for-the-badge&labelColor=0B0F12" alt="License: Apache 2.0"></a>
  <a href="https://aidachip.com"><img src="https://img.shields.io/badge/by-AIDAChip-F2F2F2?style=for-the-badge&labelColor=0B0F12" alt="by AIDAChip"></a>
</p>

<p align="center">
Yousef A. Radwan, Ahmad Yehia, Aly O. Abdelkareem, Abdelrahman Mohamed, Hesham Omran,
Mohamed Elhoseiny, Abduallah Mohamed
</p>

<p align="center">
<a href="https://arxiv.org/abs/2612.21080"><b>Paper</b></a> ·
<a href="#reproduce-the-published-results"><b>Reproduce</b></a> ($0, offline) ·
<a href="#citation"><b>Cite</b></a>
</p>

<p align="center">
  <img src="docs/assets/onus-method.png" alt="Onus in one round: LLM judges from three vendors propose a change from a failure at least two of them agree on; the change is kept only if its test flips, a paired evaluation shows a gain on the cases it targets, and negative controls still pass." width="100%">
</p>

*Onus in one round (Fig. 1 of the paper). Left, judges propose: LLM judges from three vendors
read the agent's runs, and an issue at least two of them raise becomes one change to the agent's
package, with a test the current agent fails. Right, evidence decides: the change is kept only if
its test flips, a paired evaluation shows a gain on the cases the current agent fails, and
negative controls still pass. Otherwise the current version stays and the loop proposes again.*

## Overview

Tool-using LLM agents do open-ended expert work that no trusted verifier can score, and teams
using frontier models through an API cannot change the weights; they can change only the agent's
package: its prompts, skills, tool grants, approval gates and code. Most self-improving agents keep
the change that scores best or that an LLM judge prefers, so they can keep changes that only look
better. **Onus** is training-free and treats every change as *guilty until proven better*: the
judges' findings only propose; a change stays only if its test flips from fail to pass and a
pre-registered paired evaluation shows a statistically supported gain on the cases it targets
while negative controls still pass.

On the recorded runs of 126 paired evaluations from an industrial chip-design platform, keeping
the best-scoring candidate accepts pure noise in 30% of single-candidate comparisons (58% for the
best of eight); Onus accepts it in 0.07% (0.81%). See the paper for the full results and limits.

> **Naming.** The method was called PD-RL (Propose–Dispose RL) during development. Package names
> (`pdrl_loop`, `pdrl_analysis`, `pdrl_bench`) and the rest of this README keep that name;
> PD-RL and Onus are the same method.

**Licence.** Apache 2.0 — see [`LICENSE`](LICENSE) and [License](#license) below.

## What is in this repository

This repository holds what the paper uses, and nothing else:

- **the method**: the released loop and its statistics (`src/pdrl_loop/`): the jury, staging
  and fail-first, the paired evaluation, controls, the A/A and sham-harm checks, the cost guard
  and the stopping rule;
- **the analysis module** (`src/pdrl_analysis/`): paired readings, the accept rule with
  controls, the false-win resampling study (naive, CI only, CI + controls, adapted RRSI and
  propose / dispose, on nulls and on real gains) and the change-level suite reading;
- **the AnalogCoder reproduction**: the AnalogCoder adapter (`src/pdrl_bench/analogcoder/`),
  the published records of the paper run (`results/`), and `scripts/reproduce.sh`, which
  regenerates every published number at $0;
- **docs** (`docs/`).

Adapters and records for other benchmarks used in earlier internal runs are not part of it.

## Status

- **Extracted from** `AIDAChip-Inc/Technical_Architecture` at commit
  `9349e8dcd23db9cdd51286ef5b5396f992c66499` (origin/main, 2026-11-11), package
  `aida-evaluation/pdrl/` plus the benchmark adapters it imports. It includes the merged PD-RL
  PRs #8005 (`--screen-only`), #8127 (AnalogCoder paper run) and #8196 (paper-run infra fixes).
- **#8234 synced.** The measurement fixes of `AIDAChip-Inc/Technical_Architecture` PR #8234
  are ported from its final head, commit `ce4963e06d` (followed-change grounding and the
  `spec_unvalidated` / `spec_matched_nothing` checks, per-seat judge output caps with one
  empty-reply retry, teardown key-shred logging and absence checks, the `tracker` command).
  The package-fixer half of that PR (excerpts for the agent-package fixer) belongs to the
  product plugin; here a plugin's `propose_package` receives them as the `excerpts` keyword.
- **Fresh history.** No monorepo history was carried over.
- **Bare Claude only.** Paper runs use the bare Claude Code CLI (`claude -p` in a sandbox, text
  harness). The product-agent runner (the Aida+ arm: product child process, agent-package
  harness, package fixer, its host lock and MCP policy) stays in the monorepo and is not here.
  A non-bare agent can be added through the agent-plugin interface (`src/pdrl_loop/plugins.py`);
  none ships.
- **Source of truth.** This repository is now the main copy of PD-RL code: every PD-RL change
  lands here first. `AIDAChip-Inc/Technical_Architecture` keeps only the product-agent plugin
  (the plugin-interface agent) and no longer carries PD-RL changes of its own.
- **Licensed under Apache 2.0** ([`LICENSE`](LICENSE)). The upstream licence text of the vendored
  AnalogCoder adapter is in [`LICENSES/`](LICENSES/README.md), with provenance in
  `src/pdrl_bench/PROVENANCE.md`; no benchmark data is committed.

## How the loop works

One iteration per dataset:

```
split -> h0 -> jury -> fix -> dispose (A/B) -> final -> results
```

- **split.** Search / val (check) / test task sets, drawn only from tasks whose reference
  solution passes the dataset's own grader (a $0 *oracle* check). Protected tasks are picked
  here too. Modes: `default`, `screen` (H0 screens every eligible task and headroom tasks go to
  val and search), `smoke`, `prior`, `full_benchmark` (in-sample, as MILO scores its benchmark;
  only under a pinned pre-registration that declares it), `held_out` (check and test both get
  headroom tasks from the agent's prior H0 screen; no test task is ever searched, checked or
  protected).
- **h0.** The agent runs the starting harness H0 on the search tasks. For the bare agent, H0 is
  the neutral system prompt, byte-identical to the bare baseline.
- **jury (propose, part 1).** Three judges (Claude, GPT, Kimi) read the H0 transcripts with all
  grader output stripped (test runs cut, verdict lines and any tool line that echoes a grader /
  testbench string redacted). A finding class needs 2 of the 3 seats to agree.
- **fix (propose, part 2).** A fixer model writes ONE harness change for the agreed class, a
  declarative unit test and an `expected_behaviour` pattern (the followed-change measure). A
  leak check rejects any change that names a task or quotes a reference solution, testbench
  string, design name or graded spec value.
- **dispose.** A paired A/B on the check split: candidate vs fresh incumbent runs, k runs per
  arm. Accepted only when the hierarchical-bootstrap lower bound of the gain is above 0 AND the
  paired sign-flip permutation test agrees (one-sided p < alpha) AND every protected task holds
  within the non-inferiority margin. Full profiles repeat search -> jury -> fix -> dispose for
  several rounds against the current incumbent.
- **final.** Paired H0 vs H-PD (the last accepted harness, or H0) on the test split.
- **results.** Pass rates, paired delta with 95% bootstrap CI, permutation p, costs and tokens
  per arm. "Proven gain / loss" only when the CI and the permutation test (p < 0.025 one-sided)
  agree; otherwise "not proven".

**Infra errors are not task failures.** A grader error, a missing workspace copy or a CLI /
cage failure before any model call is retried (`--infra-retries`, default 2); a slot that
still fails is dropped from BOTH arms of every paired comparison and reported.

The protocol in detail: [`docs/protocol.md`](docs/protocol.md).

## Safeguards

- **Cost guard, fail closed.** Every paid call (agent runs, judges, fixer) reserves its worst
  case against one hard USD cap (`--cap-usd`) before it starts. A model without a price in
  `prices.json` is refused. Each agent run reserves its ceiling plus one call bound (a full
  context plus the enforced output cap, `cost.call_bound_usd`). The final stage's budget is kept
  back from the start, so the search can never eat it; an overspent reservation stops every
  later reservation. A dry run (`--dry-run`) prints the plan and the cap each round count needs.
- **Leak guards.** In the core loop grader output never reaches a judge or the fixer. In the
  full method the judges (only) also read each run's labelled grader evidence (what is wrong in
  the delivered answer; `pdrl_loop/evidence.py`), the transcripts themselves still stripped and
  leak-checked; findings are scrubbed of copied evidence before the fixer, which never sees it.
  Proposed changes are checked against task ids, reference solutions, testbench strings and
  graded values.
- **Sandbox.** Each agent run is caged: bubblewrap on Linux (`src/pdrl_loop/sandbox/`) with a
  key-injecting egress proxy (the agent only sees a placeholder key), Seatbelt on macOS
  (`src/pdrl_bench/ext_common/isolation.py`). A $0 fail-closed probe runs before any paid turn.
- **Pre-registration.** A paper config pins its protocol document by sha256
  (`prereg_sha256`); a document with another hash refuses the run, and `fleet/launch_run.sh`
  runs `prereg-check` before shipping anything.
- **Provenance.** Every run dir records the repo sha and an archived diff when `src/` is dirty,
  the loop code hash (in the run id), the grader code hash, licences and exclusions.

## Layout

| Path | What |
|------|------|
| `src/pdrl_loop/` | the loop (`python -m pdrl_loop ...`), stdlib only so it ships to a VM as-is |
| `src/pdrl_loop/adapters/` | datasets: `ext.py` (the generic benchmark adapter: any `pdrl_bench.<name>`; AnalogCoder ships), `exclusions.json` |
| `src/pdrl_loop/sandbox/` | Linux cage, egress proxy, analog tool exposure |
| `src/pdrl_loop/configs/` | run profiles: `paper_analogcoder_claude` (the pre-registered paper run), and the generic `screen_claude`, `smoke_v2`, `full_claude`, `full_analogcoder` |
| `src/pdrl_loop/plugins.py` | the optional agent-plugin interface (non-bare agents) |
| `src/pdrl_loop/tests/` | `selftest*.py`, the $0 offline self-checks (`python -m pdrl_loop selftest`) |
| `src/pdrl_bench/` | the vendored AnalogCoder adapter + shared adapter base, bare driver and macOS cage (`ext_common/`) ([provenance and licences](src/pdrl_bench/PROVENANCE.md)) |
| `prereg/` | pre-registration documents, pinned by sha256 in the configs that run them |
| `fleet/` | local-side GCE fleet scripts; `fleet/remote/` runs on the VMs |
| `scripts/run_experiment.sh` | one entry point per experiment kind on AnalogCoder (plan, verify, screen, smoke, full, paper; [catalogue](docs/experiments.md)) |
| `scripts/run_env.sh` | local launcher (EDA env + driver python) |
| `scripts/reproduce.sh` | `check`: every published number regenerated at $0 and compared; `list`: every experiment with config, prereg hash, cost ([below](#reproduce-the-published-results)) |
| `src/pdrl_analysis/` | the analysis module: paired readings, accept rule with controls, false-win resampling; synthetic example only ([README](src/pdrl_analysis/README.md)) |
| `docs/` | protocol, [experiment catalogue](docs/experiments.md), results summaries, [reproduction guides](docs/reproduce/analogcoder_2026-11-11.md) |
| `results/` | published artifacts: the AnalogCoder paper run and its $0 oracle record |
| `tests/` | pytest suite ($0, offline) |

Data, state and secrets never enter the repo (`.gitignore` blocks them in case one is pointed
inside the tree):

| Env var | Default | Holds |
|---------|---------|-------|
| `PDRL_STORE` | `$HOME/pdrl-runs` | run dirs, `index.jsonl`, fleet records, `_results/` |
| `PDRL_STATE` | `$PDRL_STORE/_fleet_state` | fleet ssh key, known_hosts, VM records (mode 700) |
| `EXT_BENCH_ROOT` | `$PDRL_STORE/_ext_bench_root` (`scripts/run_env.sh`) | pinned benchmark clones, PDK, grader venvs |
| `PDRL_EXT_SRC` | `$PDRL_STORE/_ext_bench_root` | the clones pushed to an EDA VM |
| `PDRL_KEYS_CMD` | unset | a command that prints `export NAME=value` key lines (your secret manager); or pass `--keys-from-env` |
| `PDRL_PROJECT`, `PDRL_ACCOUNT` | unset (required for gcloud) | GCP project and fleet service account, in `fleet/fleet.env` ([example](fleet/fleet.env.example)) |
| `PDRL_REGION`, `PDRL_ZONE` | `us-west1`, `us-west1-b` | where VMs are created |
| `PDRL_DISK_TYPE` | `pd-ssd` | the VM boot disk type (`fleet/create_vm.sh`). `PDRL_DISK_TYPE=pd-standard` avoids the regional SSD quota when it is used up; the first boot is slower, which `provision_vm.sh` absorbs by retrying the first ssh on a timeout |
| `PDRL_EXTRA_HOME_DENIES` | unset | extra secret files the macOS cage must deny (`:`-separated) |

## Experiments

Every experiment kind on AnalogCoder (screen, smoke, full and paper runs, the $0 checks),
with configs, caps, measured costs and times: [`docs/experiments.md`](docs/experiments.md).
One command runs any of them end to end (VM, keys, $0 verify, launch, follow, teardown); paid
kinds need an explicit cap and `--yes-spend`:

```bash
bash scripts/run_experiment.sh analogcoder plan --for paper --cap 120         # $0, local
bash scripts/run_experiment.sh analogcoder paper --cap 120 --yes-spend        # paid
```

## Run the tests ($0, offline)

Needs [`uv`](https://docs.astral.sh/uv/) and Python 3.11 or newer (uv fetches one). `ngspice`
is optional: the tests that grade with it skip when it is missing.

```bash
git clone https://github.com/AIDAChip-Inc/PD-RL && cd PD-RL
uv sync --group dev
uv run pytest -q                  # tests/ + the vendored adapters' tests (these skip without clones)
uv run python -m pdrl_loop selftest
uv run ruff check .
bash scripts/reproduce.sh check   # every published number, regenerated and compared (below)
```

## Reproduce the published results

One entry point, $0 (no model call, no VM, no key):

```bash
bash scripts/reproduce.sh check   # regenerate every published number and compare; exit 1 on a mismatch
bash scripts/reproduce.sh list    # every experiment: config, pre-registration hash, spend, cap, $0 or paid
```

`check` rebuilds each number below from the saved per-run records and compares it with the
published files, verifies every pinned pre-registration hash, dry-runs the plan of every
shipped config and regenerates the analysis module's synthetic example. A step that needs a VM
(the oracle check of the pinned clone) is reported as SKIP with the reason, never as a pass. CI
runs it on every pull request (job `reproduce`).

The paper's table and figure numbers are not fixed yet, so results are named by content:

| Result | $0 regeneration | Published record | Run it again from scratch (paid) |
|---|---|---|---|
| AnalogCoder paper run: final H0 vs H-PD, per-group breakdown, both A/B decisions, spend | `reproduce.sh check --only analogcoder` | [`results/analogcoder_2026-11-11/`](results/analogcoder_2026-11-11/README.md) | `run_experiment.sh analogcoder paper --cap 120 --yes-spend`; spent $50.32; config `paper_analogcoder_claude`; prereg sha256 `42a148b8...c489` ([guide](docs/reproduce/analogcoder_2026-11-11.md)) |
| AnalogCoder oracle pool (which tasks have a passing reference solution) | counts: `reproduce.sh check --only oracle_records` | [`results/oracle_2026-11-11/`](results/oracle_2026-11-11/README.md) | $0 model but VM time: `run_experiment.sh analogcoder verify` |
| Platform evaluation: paired readings, accept rule, false-win resampling and power (naive keep-best-of-k, CI only, CI + controls, adapted RRSI, propose / dispose), change-level suite reading | tooling and a synthetic example only: `reproduce.sh check --only analysis_example` | none yet: the anonymised dataset is released separately ([`src/pdrl_analysis/`](src/pdrl_analysis/README.md)) | not applicable |

Commands are `bash scripts/...`. What `check` cannot do, and says so: re-running an agent
(paid) and regenerating the oracle record (it needs the pinned benchmark clone and grader on a
VM).

## $0 dry run (fake model, real graders)

Needs an `EXT_BENCH_ROOT` with the pinned clone and grader venv of the dataset (built on the VM
by `fleet/remote/provision_eda.sh`):

```bash
EXT_BENCH_ROOT=/path/to/ext_bench_root bash scripts/run_env.sh \
  run --adapter ext:analogcoder --config smoke_v2 --cap-usd 0 --fake-model \
      --runs-root "$HOME/pdrl-runs/_dryrun"
```

`--fake-model` runs every stage at $0 with deterministic stand-ins for the agent, judges and
fixer; grading still uses the real grader.

## A smoke on GCE

Configure `fleet/fleet.env` (project, service account) and `PDRL_KEYS_CMD` first. Every gcloud
call goes through `G` in `fleet/common.sh` (service account only, project pinned, logged to
`$PDRL_STORE/_fleet/gcloud_commands.log`); VMs carry the labels `project=pdrl-eval,purpose=...`,
have no service account and no scopes, `--max-run-duration` with DELETE (4 h default) and an
in-guest dead-man shutdown.

```bash
F=fleet
bash $F/net_fw.sh                                  # dedicated VPC; tcp:22 only from your /32
bash $F/create_vm.sh pdrl-eda eda n2-standard-16 us-west1-b 100
bash $F/provision_vm.sh pdrl-eda                   # EDA toolchain, ngspice, sky130A, grader venvs, cage, $0 selftest
bash $F/push_keys.sh pdrl-eda                      # keys -> ~/.pdrl/model_keys.env on the VM (mode 600)
bash $F/api_preflight.sh pdrl-eda                  # one tiny metered call per model, through the cost guard
bash $F/verify_eda.sh                              # $0: versions, cage probes, oracle on every candidate task
RID=$(bash $F/launch_run.sh pdrl-eda ext:analogcoder --config smoke_v2 --cap-usd 9 \
        --model claude-opus-5-5 --effort high)
bash $F/follow_run.sh pdrl-eda "$RID"              # pulls the run dir after every stage
bash $F/teardown_sync.sh && bash $F/teardown_all.sh && bash $F/teardown_verify.sh
```

`teardown_all.sh` shreds each VM's key file first (one `KEYS <vm> result=...` line per VM),
then deletes instances, disks, firewall rules, subnet and VPC, and saves its full log under
`$PDRL_STORE/_fleet/teardown/<utc stamp>/teardown_all.log`. A resource counts as deleted when a
re-list by its exact name (and zone or region) no longer shows it, with one delete retry; the
gcloud exit code alone is not trusted. It exits 1 on any FAIL, including a reachable VM whose
key file was not shredded. With `PDRL_TRACKER_OUT=<file.json>` set, `follow_run.sh` refreshes
the live tracker after every pull (`PDRL_TRACKER_LABEL` names the entry); the tracker keeps
notes and status overrides across refreshes and is written under a lock as strict JSON.

`launch_run.sh` computes the run id locally, ships `src/` and `fleet/remote/` into a fresh,
never-reused `~/pdrl/code/<loop hash>-...` dir on the VM and starts the run detached from it; the
VM refuses the run when its loop code hash differs. `bash $F/dryrun_vm.sh eda` runs the same
path with `--fake-model` into a separate dry-run store.

**Cost cap.** `--config smoke_v2` sets the per-run ceiling and its `_cap_sizing` block the
`--cap-usd` to pass (measured AnalogCoder smoke spend: $4.43). Run `--dry-run` first: it prints
the estimate per round count and whether the cap fits. GCE compute is not metered by the loop (smoke fleet: about $6 for
~9 VM-hours at on-demand list price).

## Pre-registration and the paper run

`prereg/analogcoder_2026-11-10.md` registers the AnalogCoder paper run (full benchmark,
in-sample; 2 rounds x 1 candidate; k_ab = k_final = 5; acceptance and caps as registered). It
also covered an internal arm (an AIDAChip product agent) whose runner is not in this
repository and whose results are not published here; this repository carries the plain-Claude
arm (`--config paper_analogcoder_claude`). The document is kept byte-identical because its
sha256 is pinned in the config:

```bash
python -m pdrl_loop prereg-check --config paper_analogcoder_claude --repo .
python -m pdrl_loop run --adapter ext:analogcoder --config paper_analogcoder_claude \
  --cap-usd 120 --dry-run --oracle-run <oracle_analogcoder.json>
```

Result of the 2026-11-11 run (aggregate numbers only):
[`docs/results/analogcoder_2026-11-11.md`](docs/results/analogcoder_2026-11-11.md). In short:
no harness change passed the acceptance test; the final delta (+3.2 points, 95% CI -3.2 to
+10.5) was not proven.

**Reproduce it:** [`docs/reproduce/analogcoder_2026-11-11.md`](docs/reproduce/analogcoder_2026-11-11.md)
(clean machine to compared numbers). The published per-run table and aggregates are in
[`results/analogcoder_2026-11-11/`](results/analogcoder_2026-11-11/README.md);
`python -m pdrl_loop rebuild-results --published results/analogcoder_2026-11-11` re-derives
every published number from that table at $0 (also a test).

The AnalogCoder prompts end with a short harness note. Its wording is `neutral` by default;
the paper config sets `"harness_note": "branded"` to reproduce the wording that run was
registered with, and `--harness-note branded` is refused without a pinned pre-registration
([adapter README](src/pdrl_bench/analogcoder/README.md)).

## Other commands ($0)

```bash
python -m pdrl_loop rebuild-results --run "$PDRL_STORE/<run_id>"     # regenerate results from the run's own logs
python -m pdrl_loop annotate --run "$PDRL_STORE/<run_id>" --note "..."  # append provenance only
python -m pdrl_loop tracker --run [LABEL=]"$PDRL_STORE/<run_id>" --out tracker.json \
  [--status LABEL=TEXT] [--note LABEL=TEXT]                                # live tracker, read-only
python -m pdrl_loop summarize --runs "$PDRL_STORE" --out "$PDRL_STORE/_results/comparison.md"
python -m pdrl_loop prior-h0 --runs "$PDRL_STORE" --adapter ext:<ds> --csv fail
```

## Datasets, licences, exclusions

| Adapter | Licence | Always excluded | Notes |
|---------|---------|-----------------|-------|
| `ext:analogcoder` | MIT | p23, p24 (upstream gold fails, `adapters/exclusions.json`) | p18-p20 fail the oracle; grading serialised |
Licences are re-checked at preflight from the pinned clone and recorded in every manifest. No
research-only licences. MILO, B12 and GEPA numbers appear only as cited context rows
(`citations.json`).

## Contributing

See [`CONTRIBUTING.md`](CONTRIBUTING.md).

## License

Apache 2.0 — see the [LICENSE](LICENSE) file for details.

The vendored AnalogCoder adapter (`src/pdrl_bench/analogcoder/`) reproduces and runs upstream
AnalogCoder code and text, which remain under their own MIT licence
([laiyao1/AnalogCoder](https://github.com/laiyao1/AnalogCoder)); the upstream licence text is in
[`LICENSES/`](LICENSES/README.md), with provenance in `src/pdrl_bench/PROVENANCE.md`.

## Citation

```bibtex
@article{radwan2026onus,
  title   = {Onus: Guilty Until Proven Better -- Self-Improving Tool-Using Agents Without Verifiers},
  author  = {Radwan, Yousef A. and Yehia, Ahmad and Abdelkareem, Aly O. and Mohamed, Abdelrahman and
             Omran, Hesham and Elhoseiny, Mohamed and Mohamed, Abduallah},
  journal = {arXiv preprint arXiv:2612.21080},
  year    = {2026}
}
```

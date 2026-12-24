# Reproduce the AnalogCoder paper result (plain Claude, 2026-11-11)

This is the exact path from a clean machine to a re-run of the pre-registered PD-RL AnalogCoder
experiment with the plain Claude agent (bare `claude -p` in the Linux cage), and to a
comparison of your numbers with ours. The internal product-agent arm of the same
pre-registration is not in this repository and is not covered.

| | |
|---|---|
| Our run | `analogcoder-14-d8caf4e`, continued with `--seed-from` from the halted `analogcoder-13-6d1a2e8` |
| Published files | [`results/analogcoder_2026-11-11/`](../../results/analogcoder_2026-11-11/README.md) |
| Summary | [`docs/results/analogcoder_2026-11-11.md`](../results/analogcoder_2026-11-11.md) |
| Config | `src/pdrl_loop/configs/paper_analogcoder_claude.json` |
| Pre-registration | `prereg/analogcoder_2026-11-10.md`, sha256 `42a148b822b3c51da537e86a64bbe6fb5bbf612c8874672849e8365ce749c489` (pinned in the config; a changed byte refuses the run) |
| Headline | H0 78.9%, H-PD 82.1%, +3.2 points, 95% CI -3.2 to +10.5, permutation p_gain 0.27: not proven (no change accepted, so H-PD = H0) |
| Spend | $50.32 model spend (cap $120), ~6.7 VM-hours (~$5.30 at list price) |
| Wall time | ~5.5 h for the run (split to results), ~30 min before it for VM create + provision + $0 checks |

## 0. $0 checks you can do right now (no cloud, no keys)

```bash
git clone https://github.com/AIDAChip-Inc/PD-RL && cd PD-RL
uv sync --group dev
uv run pytest -q                                     # includes tests/test_published_analogcoder.py
bash scripts/reproduce.sh check                      # every published record, this one included
uv run python -m pdrl_loop rebuild-results --published results/analogcoder_2026-11-11
uv run python -m pdrl_loop prereg-check --config paper_analogcoder_claude --repo .
uv run python -m pdrl_loop run --adapter ext:analogcoder --config paper_analogcoder_claude \
  --cap-usd 120 --dry-run --oracle-run results/analogcoder_2026-11-11/oracle_analogcoder.json \
  --runs-root /tmp/pdrl-dry
```

- `rebuild-results --published` recomputes every published number (final, breakdown, both A/B
  decisions, spend) from the shipped per-run table with the loop's own statistics code and
  checks them against the published JSON (39 checks; exit 1 on any mismatch).
- `prereg-check` verifies the document hash and the A/B power of the registered check split.
- The dry run prints the split the run will draw (19 tasks; headroom = search = check p8, p9,
  p12, p22; protected p1, p5, p15), the runs per stage (346 at 2 rounds) and the cap
  arithmetic (`cap needed $108.98-$119.83`, fits $120). It makes no model call.

## 1. Prerequisites

**Workstation** (macOS or Linux): bash, git, jq, rsync, ssh, `gcloud` SDK, `uv`, Python 3.12+.
Nothing paid runs on the workstation; it ships code to the VM, launches, follows and pulls.

**GCP.** A project with the Compute Engine API enabled and a fleet service account that
`gcloud` can act as (`gcloud auth activate-service-account` or impersonation), with roles to
create instances, networks, subnets and firewall rules (for example `roles/compute.instanceAdmin.v1`,
`roles/compute.networkAdmin`, `roles/compute.securityAdmin`). Configure it once:

```bash
cp fleet/fleet.env.example fleet/fleet.env     # gitignored
# set PDRL_PROJECT=<project id> and PDRL_ACCOUNT=<service account email>
# optional: PDRL_REGION (us-west1), PDRL_ZONE (us-west1-b), PDRL_STORE ($HOME/pdrl-runs)
```

Every gcloud call goes through `G` in `fleet/common.sh` (that account only, project pinned,
logged to `$PDRL_STORE/_fleet/gcloud_commands.log`).

**Quota** in the region: N2 CPUs >= 16 (one n2-standard-16), pd-ssd >= 100 GB, 1 external IP,
1 VPC network. On-demand (the fleet does not use spot).

**Model keys.** `PDRL_KEYS_CMD` is a command that prints `export NAME=value` lines (your secret
manager); `fleet/push_keys.sh` writes them to `~/.pdrl/model_keys.env` (mode 600) on the VM and
never prints values. The run uses direct routes and needs:

| Name | Used by |
|---|---|
| `ANTHROPIC_API_KEY` | the agent (`claude -p`, Opus 5.5), the Claude judge seat, the fixer |
| `OPEN_AI_API` | the GPT judge seat (`gpt-6-sol`) |
| `KIMI_API` | the Kimi judge seat (`kimi-k3`) |

`OPENROUTER_API_KEY` is needed only with `--route openrouter`. Prices come from
`src/pdrl_loop/prices.json`; an unpriced model is refused.

## 2. Benchmark at the pinned commit

The benchmark is never committed; the VM gets a clone from your workstation's store.

```bash
. fleet/common.sh                                     # sets PDRL_STORE, PDRL_EXT_SRC
mkdir -p "$PDRL_EXT_SRC/src"
git clone https://github.com/laiyao1/AnalogCoder "$PDRL_EXT_SRC/src/analogcoder"
git -C "$PDRL_EXT_SRC/src/analogcoder" checkout 591a865427bc1e271c8b1f3c88d8be13c350df4f
```

AnalogCoder is MIT at that commit (the LICENSE file first appears there; do not move the pin
back). The adapter is built against that pin (`src/pdrl_bench/analogcoder/adapter.py`,
`PINNED_COMMIT`) and every run manifest records the licence found in the clone;
p23 and p24 are always excluded (`src/pdrl_loop/adapters/exclusions.json`).

## 3. VM, provisioning, keys

```bash
F=fleet
bash $F/net_fw.sh                                     # dedicated VPC; tcp:22 only from your /32
PDRL_PURPOSE=full PDRL_DEADMAN_MIN=2160 PDRL_MAX_RUN_DURATION=36h \
  bash $F/create_vm.sh pdrl-acp-claude eda n2-standard-16 us-west1-b 100
bash $F/provision_vm.sh pdrl-acp-claude               # EDA toolchain, ngspice-46, grader + agent venvs, cage, claude CLI 2.1.280, $0 selftest
bash $F/push_keys.sh pdrl-acp-claude
bash $F/api_preflight.sh pdrl-acp-claude              # one tiny metered call per model (< $0.01)
```

The default dead-man limits (4 h) are shorter than this run: our VM was created with a 36 h
`--max-run-duration` and a 2160 min in-guest shutdown, as above.

## 4. $0 oracle and cage verification

```bash
bash $F/verify_eda.sh pdrl-acp-claude
```

It prints one line per check; for this experiment the AnalogCoder lines must read:

- `cage_check analogcoder rc=0` (the Linux cage blocks the network, other workspaces and the
  benchmark's reference and checker files),
- `cage_tools analogcoder rc=0` (ngspice and PySpice usable inside the cage),
- `oracle analogcoder ...` with 19 of 22 candidate tasks passing and p18, p19, p20 failing the
  benchmark's own grader with the reference solution.

The other datasets' lines fail when their clones are absent; that does not matter here. The
script ends with `PDRL_ORACLE_DIR=<VM dir>`: the oracle file for the run is
`<VM dir>/oracle_analogcoder.json` (a local copy lands under
`$PDRL_STORE/_fleet/verify/pdrl-acp-claude-<utc>/oracle/`). Compare it with ours:
`results/analogcoder_2026-11-11/oracle_analogcoder.json` (`n_pass` 19, `failed` p18-p20). A
different pool changes the registered split, and `expect_pool` in the config halts the run.

## 5. Dry run

```bash
uv run python -m pdrl_loop run --adapter ext:analogcoder --config paper_analogcoder_claude \
  --cap-usd 120 --dry-run --oracle-run "$PDRL_STORE/_fleet/verify/<dir>/oracle/oracle_analogcoder.json"
```

Check that it prints `registered sizes match: True`, `registered pool matches: True`,
`(document verified: True)` and `rounds=2: ... fits low/high: True/True`. Optionally run the
whole launch / follow path at $0 with `bash fleet/dryrun_vm.sh eda` (fake model, `smoke_v2`
config, separate dry-run store).

## 6. Launch

```bash
RID=$(bash $F/launch_run.sh pdrl-acp-claude ext:analogcoder \
        --config paper_analogcoder_claude --cap-usd 120 \
        --oracle-run <VM dir>/oracle_analogcoder.json)
echo "$RID"                                           # analogcoder-<n>-<loop code hash>
```

That is the exact command line of our launch (run `analogcoder-13-6d1a2e8`). Agent, model
(`claude-opus-5-5`), effort (`high`), sizes, k, rounds, run ceiling ($0.75), final run ceiling
($0.42), timeout (1800 s), the branded harness note and the pinned pre-registration all come
from the config. `launch_run.sh` runs `prereg-check` first and refuses a changed document; the
VM refuses the run if its loop code hash differs from the one in the run id.

**To match our jury exactly**, add `--judge-max-tokens-seat kimi=8000` (our run's Kimi output
cap; see "What changed since our run"). Without it the current default (32,000 for Kimi)
applies.

**If the run halts** (a budget or overspend stop, an infra fault), continue it as we did, under
a new run id within the same cap, reusing every finished stage and agent run:

```bash
RID2=$(bash $F/launch_run.sh pdrl-acp-claude ext:analogcoder \
        --config paper_analogcoder_claude --cap-usd 120 \
        --oracle-run <VM dir>/oracle_analogcoder.json \
        --seed-from /srv/pdrl-runs/$RID [--clear-overspend])
```

`--clear-overspend` only clears an overspend stop; it is recorded in the manifest.

## 7. Follow, results, teardown

```bash
PDRL_TRACKER_OUT=$PDRL_STORE/_results/tracker.json bash $F/follow_run.sh pdrl-acp-claude "$RID"
```

`follow_run.sh` pulls the run dir to `$PDRL_STORE/<run id>/` after every stage. The loop's last
stage (`results`) writes `results.json`, `final_results.json` and `results.md` on the VM from
the run's own `runs.jsonl`, `ab_report.json` and cost ledger; nothing is computed elsewhere.
They can be regenerated at $0 at any time (`python -m pdrl_loop rebuild-results --run
$PDRL_STORE/<run id>`).

```bash
bash $F/teardown_sync.sh pdrl-acp-claude             # final pull + file-count verification
bash $F/teardown_all.sh pdrl-acp-claude              # key shred, then instance and disk; network when no fleet VM is left
bash $F/teardown_verify.sh                           # every list empty
```

## 8. Compare your numbers with ours

```bash
uv run python -m pdrl_loop publish-results --run "$PDRL_STORE/$RID" --out my_results \
  --oracle <local copy of your oracle file>
uv run python -m pdrl_loop rebuild-results --published my_results       # your own consistency check
```

Then compare `my_results/results.md` with `results/analogcoder_2026-11-11/results.md`.

**What should match exactly:** the oracle pool (19 tasks), the split (`split.json`
`groups`, `split.protected`), the registered sizes, the criteria hash in `ab_report.json`, and
the start harness (`harness/H0/system_prompt.md`, sha256 `3e614638...`).

**What will differ, and by how much.** The agent, judges and fixer are stochastic, so the jury
findings, the candidate changes and their A/B outcomes will differ from ours. Ranges for the
final, from our per-task pass rates (H0 and H-PD pooled, 10 runs per task) with 5 fresh runs
per task per arm:

| Quantity | Ours | Expected re-run range (95%) |
|---|---|---|
| H0 pass rate, 19 tasks | 78.9% | about 76% to 84% |
| Final delta when no change is accepted | +3.2 points | about -6 to +6 points |
| H0 on the 4 headroom tasks | 20% | about 10% to 35% |
| Model spend | $50.32 | about $45 to $75 (dry-run estimate $49.98-$74.20) |

These ranges assume our per-task rates are the true ones; tasks that passed 10 of 10 can still
fail, so real spread is a little wider. A model or CLI update moves them further: pin
`claude-opus-5-5` and CLI 2.1.280 (`PDRL_CLAUDE_CLI_VERSION`, the default). A change accepted
in your run is possible by chance (two rounds at one-sided alpha 0.05); the reading of the
final still needs both the CI and the permutation test (p < 0.025).

## Code: what ran and what this repository holds

| | Source monorepo commit | Loop code hash |
|---|---|---|
| Seed run `analogcoder-13-6d1a2e8` (split, h0, jury, fix; halted) | `ac15091564` | `6d1a2e8` |
| Continued run `analogcoder-14-d8caf4e` (fix, dispose, final, results) | `5f1fa4cdea` | `d8caf4e` |

`5f1fa4cdea` and its successor `733ae4639d` (one more resume fix: a guard-refused round-2+
fixer is reopened on resume; not exercised in this run) are the head of the paper-run fixes
PR (#8196 in the source monorepo). Its squash merge (`1a156ec76d`) has the same PD-RL tree as
`733ae4639d` and is in the extraction source (`9349e8dcd2`, see README "Status"). On top of it
this repository carries the measurement fixes of the follow-up PR (#8234, final head
`ce4963e06d`). The run manifests record the monorepo commit, the shipped tree sha256 and the
loop and grader hashes; `results/analogcoder_2026-11-11/manifest.json` is the scrubbed copy.

## Deviations recorded in the report (protocol unchanged), and what changed since

1. **Infra fixes mid-run.** The first attempt of this arm halted after its round-1 jury: a
   Kimi judge call cost $0.2286 against a $0.2178 reservation (the per-call bound was an
   estimate), which tripped the overspend stop. With the fixes (jury leak-guard checked per
   batch, so a simulator banner the agents print is no longer flagged as grader output; the
   call worst case is a real bound; a guard-refused fixer halts instead of recording "no
   candidate") the run was continued with `--seed-from` under a new id within the same $120
   cap, with `--clear-overspend` (recorded). The round-1 fixer re-ran on the same jury finding
   (`fix_reopened` in state). No agent run was repeated, no stage changed. All three fixes are
   in this repository.
2. **Followed-change measure, round 1.** The H1 `expected_behaviour` pattern required a SPICE
   `.include` plus `.dc/.ac/.tran`; this agent loads the deliverable through PySpice, so the
   measure was 0/35 in both arms by construction, and the round-2 fixer was told the change
   was not acted on. The stronger round-2 change was followed 35/35 and did not raise the pass
   rate, so the conclusion stands. Current code checks a spec on the incumbent's own runs
   before the A/B (`spec_unvalidated`), nulls a spec that matched nothing
   (`spec_matched_nothing`, no "not acted on" note) and shows the fixer the agent's own tool
   calls. The followed-change measure is secondary: it never enters the accept decision.
3. **Kimi seat empty.** Kimi returned no finding in either round (its 8,000-token output went
   to reasoning); Claude + GPT met the 2-of-3 quorum. Current code gives the Kimi seat 32,000
   tokens and retries a seat once on an empty or unparseable reply. A re-run with current
   defaults can therefore get a third vote; `--judge-max-tokens-seat kimi=8000` restores our
   cap (the one retry still applies).
4. **Branded harness note.** The AnalogCoder prompts of this run carry the branded note
   wording it was registered with (`"harness_note": "branded"` in the config, allowed only
   under the pinned pre-registration). New experiments use the neutral wording.

## What cannot be reproduced from this repository alone

- **The run itself** needs paid API keys and a GCP project (about $50 of model spend and
  $5 of compute). Everything else in this document is $0.
- **Transcripts, task text, grader output and jury inputs** are not published; only aggregates,
  the per-run outcome table, the judges' general summaries and the harness diffs are.
- **The prior H0 record** that defines the headroom / always-pass groups (35 H0 records of an
  earlier run, `analogcoder-6-4121224`) is pinned in the config as per-task counts, not as
  runs; it is part of the pre-registration and need not be re-run.
- **The internal product-agent arm** of the same pre-registration runs outside this repository.

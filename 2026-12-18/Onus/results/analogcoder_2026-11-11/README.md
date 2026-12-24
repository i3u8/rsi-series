# AnalogCoder paper run, 2026-11-11: published artifacts (plain Claude)

Run `analogcoder-14-d8caf4e` (continued with `--seed-from` from the halted
`analogcoder-13-6d1a2e8`), bare caged `claude -p`, Opus 5.5, effort high, config
`paper_analogcoder_claude`, pre-registration `prereg/analogcoder_2026-11-10.md`. Summary:
[`docs/results/analogcoder_2026-11-11.md`](../../docs/results/analogcoder_2026-11-11.md). How to
run it again: [`docs/reproduce/analogcoder_2026-11-11.md`](../../docs/reproduce/analogcoder_2026-11-11.md).

Written by `python -m pdrl_loop publish-results --run <run dir> --out <this dir> --oracle <oracle
file>`. Only aggregates, task ids and per-run outcomes are here: no transcript, no task text, no
grader output, no jury input. Run-store and code paths, the VM host and the GCP project are
replaced by placeholders (`$PDRL_STORE`, `<code>`, `<vm-host>`); paths of the source monorepo are
mapped to this repository's layout (`manifest.json` `_published` says exactly what changed).
AnalogCoder is MIT-licensed at the pinned commit (`src/pdrl_bench/PROVENANCE.md`), so its task
ids (`p1`..`p24`) can be published.

| File | What |
|---|---|
| `runs.csv` | one row per agent run (346): run id, stage, arm, harness, task id, rep, attempt, passed, infra class, cost, wall time, turns, timeout / ceiling flags, tokens |
| `model_calls.csv` | the 8 judge and fixer calls: stage, role, model, tokens, cost |
| `results.json`, `results.md` | the run's results block and report (final H0 vs H-PD, breakdown, A/B summary, followed change, cost by arm) |
| `split.json` | the full-benchmark split: pool, task groups (headroom / always-pass / no prior record), prior H0 record, registered sizes |
| `rounds.json` | per round: agreed finding class and the judges' general summaries, the candidate, the decision |
| `ab_report.json`, `ab_report_r2.json` | round 1 and round 2 A/B: criteria, paired outcomes, protected deltas, bootstrap and permutation results |
| `harness/H0/` | the start harness (`system_prompt.md`, neutral, byte-identical to the bare baseline) |
| `harness/H1.diff`, `harness/H2.diff` (+ `H1/`, `H2/`) | the two candidate changes to `system_prompt.md`; neither was accepted |
| `manifest.json` | run identity: models, effort, CLI version, cap, code commit, config hash, grader hash, prereg hash (scrubbed) |
| `oracle_analogcoder.json` | the $0 reference-solution check the run's pool came from (19 of 22 pass; host dropped) |

## Check the numbers ($0)

```bash
python -m pdrl_loop rebuild-results --published results/analogcoder_2026-11-11
```

This recomputes, from `runs.csv` and `model_calls.csv` alone and with the loop's own pairing and
statistics code, the final (H0 78.9%, H-PD 82.1%, +3.2 points, 95% CI -3.2 to +10.5, permutation
p_gain 0.27, not proven), the per-group breakdown, both A/B decisions (lower bounds -0.10 and
-0.30, both rejected) and the spend ($48.42 agent runs + $1.90 judges and fixer = $50.32), and
checks each against `results.json` and `ab_report*.json`. It exits 1 on any mismatch.
`tests/test_published_analogcoder.py` runs it in CI.

The code commit in `manifest.json` (`repo.git_sha`) is a commit of the source monorepo: see
the reproduce doc, section "Code", for how it maps to this repository.

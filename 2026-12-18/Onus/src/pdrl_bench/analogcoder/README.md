# AnalogCoder adapter (external benchmark leg)

[AnalogCoder](https://github.com/laiyao1/AnalogCoder) (AAAI 2025) has 24 analog design tasks in `problem_set.tsv`: 8 Easy, 5 Medium and 11 Hard. For each task the model writes PySpice code using generic level-1 MOSFET models (`kp`/`vto`, Vdd = 5 V; no PDK). Upstream's own checks then grade the code. The agent under test is **ACustom**.

| | |
|---|---|
| Upstream | https://github.com/laiyao1/AnalogCoder |
| Pinned commit | `591a865427bc1e271c8b1f3c88d8be13c350df4f` (2026-09-12, "Add MIT license") |
| License @ pin | **MIT** (SPDX `MIT`). There is one `LICENSE` at the repo root: "MIT License, Copyright (c) 2026 Yao Lai". The README says "This project is licensed under the MIT License". No separate data license exists, so the task table, checkers and sample designs are covered by the same MIT grant. Commercial use is OK, with attribution kept. Note that the LICENSE file first appears **at this commit**; earlier commits have no license. Do not move the pin backwards. |
| Clone | `$EXT_BENCH_ROOT/src/analogcoder`. Nothing from it is copied into this repo; every file is read at runtime. |

## What the agent sees

- **Prompt.** The prompt is upstream's own, rendered the way `gpt_run.py:work()` renders it at the pin, with no paraphrase:
  - **Tasks 1–15, 23, 24:** `prompt_template.md` with `[TASK]` / `[INPUT]` / `[OUTPUT]` filled from `problem_set.tsv`.
  - **Tasks 16–22** (the complex types Oscillator, Integrator, Differentiator, Adder, Subtractor and Schmitt): upstream's **skill mode** (`--skill`). This is AnalogCoder's headline setting. The prompt is `prompt_template_complex.md`, plus upstream's subcircuit info, note and call info for the default subcircuit `[11]` (retrieval only runs for `gpt*` models). For the Oscillator task, upstream's `bias_usage` note is added.
- **Harness note.** A short note is appended to every prompt: write the final code to `analogcoder_design.py` in the project root, and repeat it in a ```` ```python ```` block in the reply. For the complex tasks, the note also says that `p11_lib.py` is already provided. The note opens with neutral wording ("Harness instructions (benchmark run; ...)") by default. The pre-registered 2026-11-10 paper run used a branded opening ("AIDAChip external-benchmark run"); its config (`paper_analogcoder_claude`) sets `"harness_note": "branded"` so that run stays reproducible. `--harness-note branded` is refused unless the run pins a pre-registration (`--prereg-path` + `--prereg-sha256`); new pre-registrations should leave it at neutral.
- **Starter files.** Only the complex (skill) tasks get one: upstream's `subcircuit_lib/p11_lib.py`, the op-amp skill library that upstream copies next to the code. All other tasks get no starter files.
- **Never shown to the agent:** `sample_design/` (gold designs), `problem_check/` (checkers), `lib_info.tsv`, `gpt_run.py`.
- **System prompt.** Upstream's system line ("You are an analog integrated circuits expert.") is not sent. The product agent keeps its own system prompt.

`tests/test_analogcoder.py` checks that no distinctive gold line and no checker text reaches the prompt or the starter files.

## Rubric (upstream metrics, how we compute them, deviations)

Sources at the pin: the repo README leaderboard ("Evaluation of LLMs") and the paper (arXiv 2405.14918, Section 4 "Metrics", Appendix A.6, Table 6). Upstream ships no pass@k script; the estimator is the paper's formula.

**What upstream reports.** Three numbers per model, ranked by **#Solved**, ties broken by **Avg. Pass@1**:

| Upstream metric | Upstream definition | Upstream sampling settings |
|---|---|---|
| **Avg. Pass@1**, **Avg. Pass@5** (%) | Per task, the unbiased estimator `Pass@k = 1 - C(n-c, k) / C(n, k)`, with `n` trials and `c` successful trials; then the mean over **all 24 tasks**. | `n = 15` trials per task for GPT-4, GPT-4o and fine-tuned GPT-3.5; `n = 30` for GPT-3.5 and open models (`--num_per_task`, default 15). Temperature 0.5, top_p 1.0. |
| **#Solved** | The number of tasks with at least one successful trial out of `n`. | Same trials. |
| Per-category rates | **Not reported.** The paper colours tasks Easy/Medium/Hard but publishes only the 24-task aggregates. | |

**What a trial is upstream.** One `work()` call: up to `--num_of_retry` code generations (default **3**, so up to two retries, `gpt_run.py:25`; capped at **2** under `--skill`, `gpt_run.py:65-66`). Between generations, upstream sends its own checker output back to the model as a new user message: "empty code", simulation/execution errors, the DC-sweep hint, `check_netlist`'s MOSFET-connection warnings, or the `problem_check/<Type>.py` function-error message. A trial succeeds if **any** generation passes every check (op point, netlist dump, `check_netlist`, `check_function`; for the complex types, the appended checker runs clean). Every leaderboard row uses this feedback flow. The "AnalogCoder" rows add the circuit tool library (skill mode). The "(w/o tool)" rows drop the library, and the "(w/o flow)" ablation keeps only the first generation.

**How we compute it** (`upstream_metrics.py`; per attempt at `extra.grade_detail.upstream_metrics`):

| Upstream name | Our field | How |
|---|---|---|
| trial success | `success`, `upstream_error_class` | Upstream's own per-generation checks (see Grading), run once on the agent's **final** artifact. The pass bit is unchanged from v1. `upstream_error_class` uses upstream's log/feedback names: `success`, `empty code error`, `simulation error`, `execution error`, `mosfet connection error` (`check_netlist`), `function error`, plus `upstream crash (...)` for paths where upstream raises, and `harness timeout (900 s)`. |
| Pass@1 per task | `pass_at_1` | The paper's estimator with `n` = our reps of that task (`n = 1` per attempt, so it is 0 or 1). |
| Pass@5 per task | `pass_at_5` | The estimator when `n >= 5`; otherwise `null` (not estimable). It is never extrapolated. |
| Avg. Pass@1 / Avg. Pass@5 | `summarize()`: `avg_pass_at_1_pct`, `avg_pass_at_5_pct` | The mean over the **scored slice tasks**, as a percentage. p23 and p24 are never scored (see oracle). The latest attempt per (task, rep) is used, as in the runner. Grader infra errors are left out and counted under `excluded`. An audit-INVALID latest attempt (`extra.invalid` or `extra.audit.invalid`) stays in the denominator as an unsuccessful trial and is listed in `audit_invalid_counted_as_fail`, following the ext-bench rule that invalid tasks count as not passed. |
| #Solved | `summarize()`: `n_solved` | Slice tasks with `c >= 1`. With one rep this equals the pass count. |

Run `python src/pdrl_bench/analogcoder/upstream_metrics.py <run.json> [--execution read-only|enabled]` from the repo root (stdlib only). `--execution` is only needed for run JSONs that do not record `bash_execution_allowed`, such as v1, which was read-only.

**Deviations, and why:**

1. **Trial semantics (the main one).** Upstream gives a trial up to 3 generations (2 in skill mode), each followed by **upstream checker feedback**. Our attempt gives the agent no upstream feedback; its final artifact is graded **once**. What happens inside the turn depends on the execution mode, and the reading must carry the label:
   - **v1 read-only** (`trial_protocol = single_submission_no_execution`). The agent could not run Python or ngspice, so the result is one unsimulated submission. That is closest to upstream's "(w/o flow)" ablation, not to the AnalogCoder rows.
   - **v2 execution-enabled** (`trial_protocol = agent_self_iteration_no_checker_feedback`). The agent can simulate and revise its own design any number of times within one turn, but it never sees `check_netlist`'s rules or the `problem_check/` scripts, which stay hidden. Neither protocol contains the other: the agent has unbounded self-iterations but only its own tests, while upstream has at most 3 generations but checker feedback. It is labelled **"pass@1 (n=1), one agentic trial, self-iteration without upstream-checker feedback"** and is **not** like-for-like with any leaderboard row.
2. **n = 1 trial per task.** Upstream uses 15 or 30. Our per-task Pass@1 is a single Bernoulli draw, Avg. Pass@5 is not estimable, and #Solved is "solved in 1 trial", where upstream counts "solved in 15 or 30 trials". This keeps cost down (est. $3 per task).
3. **Slice average, not the 24-task average.** The reading slice has 6 tasks, all gold-pass. Upstream's Avg. is over all 24 tasks, including p23 and p24, which this toolchain cannot grade. A slice percentage is therefore not leaderboard-comparable.
4. **Sampling settings.** We use the product agent (ACustom) at the production model and effort with its own system prompt, not temperature 0.5 and upstream's system line.
5. **Tool library mode is fixed to skill mode** for the complex tasks. This is the AnalogCoder rows' configuration, with the default subcircuit `[11]`, because upstream's retrieval call runs only for `gpt*` models. The simple tasks never use the library, as upstream.
6. The per-generation pass criteria are upstream's, byte for byte, apart from the toolchain items listed under Grading below (ngspice-46 `Note:` shim, helper-module import order, crash and timeout handling).

## Grading (upstream semantics)

`upstream_grade.py` runs under the grader venv (`$EXT_BENCH_PYTHON`: PySpice 1.5, with libngspice 46 from Homebrew). It parses upstream `gpt_run.py` with `ast` and `exec`s only the helpers it needs: `extract_code`, `run_code`, `check_netlist`, `check_function`, `get_best_voltage`, `get_vin_name`, `replace_voltage`, `connect_vinn_vinp`, the prompt-info helpers and the string templates. The pass criteria are therefore upstream's own code at the pin. On top of those helpers, it re-runs one attempt of `work()` (`code_id = 0`):

- **Simple types** (Amplifier, Inverter, CurrentMirror, Opamp; tasks 1–15):
  1. Run the op point; any execution or simulation error is a failure.
  2. Dump the netlist.
  3. For Amplifier and Opamp: run a DC sweep and rewrite Vin to the input that puts Vout closest to 2.5 V. This follows upstream exactly, including continuing with the original Vin if the sweep fails.
  4. Run `check_netlist`: MOSFET-region checks, required resistor, Miller cap and diode load, and the I/O node names.
  5. Run `check_function`: append `problem_check/<Type>.py` (gain > 1e-5 at 100 Hz, every Id ≥ 10 µA, inverter swing, mirror current).
  6. The task passes only if every stage is clean.
- **Complex types** (tasks 16–22): append `problem_check/<Type>.py` to the code, with `[BIAS_VOLTAGE]` set to the skill library's 1.79 V (upstream skill mode). The task passes if the script runs with no execution or simulation error, using upstream's `run_code` rules (exit code plus its stdout "error" heuristic).
- **VCO and PLL** (tasks 23, 24): `gpt_run.py` sends these through the simple path, and its `check_function` does nothing for these two types. Only the op point and `check_netlist` grade them, so they are flagged `weak_upstream_check`.

The file graded is `analogcoder_design.py`, searched from the workspace root. If it is missing, the grader falls back to the first fenced code block in the agent's final answer, as upstream does. Either source goes through upstream's `extract_code` (adds the imports, drops blank lines, truncates after `circuit.simulator()`).

**Deviations.** Per-attempt pass criteria are upstream's; items 1 and 5 change the protocol around them, and item 2 is a toolchain-compat shim covered by a test:

1. **Retries.** Upstream gives each trial up to 3 generations (2 under `--skill`), with checker feedback between them. We grade the agent's final artifact once, with no checker feedback. See Rubric, deviation 1, for the per-execution-mode label the reading must carry.
2. **ngspice compatibility shim** (`_SITECUSTOMIZE` in `upstream_grade.py`). PySpice 1.5 treats any ngspice stderr line that does not start with `Warning:` as a failed command. ngspice 46 prints informational `Note: ...` lines on stderr that upstream's ngspice 36/38 did not, for example the note that a pulse source's dc value is used for the operating point. Without the shim, every PULSE- or PWL-driven transient "failed", including the gold p16–p22. The shim restores the error flag after a stderr `Note:` line only; real errors still fail (`test_real_ngspice_error_still_fails_through_note_shim` injects an undefined-model MOSFET into gold p1 and requires a `simulation`-stage failure). Any stderr line that begins `Note:` is treated as informational; ngspice reports errors with `Error:`-prefixed lines.
3. **Helper modules.** Helper modules next to the design file are importable (upstream graded a single code block). Their dir is appended to `sys.path` by the grader's `sitecustomize`, **after** the stdlib and site-packages, so a workspace `PySpice/` or `numpy.py` can never shadow the simulator stack (`test_workspace_module_cannot_shadow_simulator`). The work dir, which holds upstream's own `p11_lib.py`, is the script dir and stays first, so an agent-edited copy of the library is never used. The oracle needs this for the gold designs' `p_lib` and `subcircuits` imports.
4. **`check_netlist` exceptions.** If `check_netlist` raises (a MOSFET inside a `.subckt`, whose internal nodes are missing from the op dump), the task is scored as a failure, matching upstream, where the run crashes and never records a success.
5. **Timeout.** Each grade has a 900 s wall-clock timeout. Upstream bounds only `run_code` (60 s, kept); its netlist, DC-sweep and `check_function` subprocesses are unbounded. A grade that hits 900 s is scored as a failure.

## $0 oracle (gold `sample_design/p*.py` through this grader)

`--oracle` passes **19/24** (`runs/analogcoder/oracle_final.oracle.json`). Upstream's own environment check (`sample_design/test_all_sample_design.py`, which only runs each gold) passes 24/24 here, so the toolchain works. The five gold failures come from upstream itself, not from this harness:

| Task | Why the gold fails | Evidence the harness is right |
|---|---|---|
| p18 Integrator, p19 Differentiator, p20 Adder | The golds bias the op-amp reference at **2.5 V**. Upstream skill mode drives the checker at the skill library's **1.79 V**, and the prompt tells the model "The DC operating voltage for Vinn/Vinp is 1.79 V". | With the gold's 2.5 V sources changed to 1.79 V, all three pass. In no-skill mode (bias taken from the design's own Vin), p18 and p19 pass as written. |
| p23 VCO | The upstream op-point analysis of the gold oscillator fails in ngspice (`Command 'run' failed`). | `gpt_run`'s VCO path has no functional check anyway. The task is excluded. |
| p24 PLL | Upstream `check_netlist` raises `KeyError` on MOSFETs inside the gold's subcircuits, so gpt_run would crash. | The task is excluded. |

Tasks p18–p20 can still be scored for the agent, because a design that follows the prompt's 1.79 V note passes. They were kept out of the first-reading slice so that every slice task has a passing gold. Tasks p23 and p24 should not be scored.

## First-reading slice

`--slice-json '{"slice": "reading"}'` gives 6 tasks, all of them gold-pass:

| Ref | Level | Type | Circuit |
|---|---|---|---|
| p1 | Easy | Amplifier | common-source amp, resistive load |
| p5 | Easy | Amplifier | NMOS cascode amp, resistive load |
| p9 | Medium | Amplifier | two-stage amp, Miller compensation |
| p12 | Medium | CurrentMirror | 4-MOSFET cascode current mirror |
| p15 | Hard | Opamp | telescopic cascode op-amp, two outputs |
| p21 | Hard | Subtractor (complex, skill lib) | op-amp subtractor, Vout = Vin2 - Vin1 |

**v1 under upstream names** ($0 regrade on 2026-10-13 with the rubric metrics added, and recomputed on 2026-10-14 after the INVALID-as-fail fix, which has no effect on v1 because it has no INVALID attempts; every verdict unchanged): Avg. Pass@1 **66.7%** over the 6 slice tasks with n = 1 (not the 24-task average), **#Solved 4/6**, Avg. Pass@5 not estimable. `trial_protocol = single_submission_no_execution`. The misses are p9 (`mosfet connection error`) and p12 (`function error`). The oracle reproduced 19/24 after the change (`runs/analogcoder/oracle_rubric.oracle.json`).

## v2 reading status (2026-10-14)

**Not run; score N/A.** Six tasks planned, none attempted, $0 spent. Do not show this as 0/6 or 0%. The paid v2 invocation (reserved run id `reading-v2-20261014`) needs a fresh founder go in chat for that invocation (ext-bench HARD RULE 1). The $0 isolation preflight for this benchmark passed and is saved at `runs/analogcoder/v2-preflight-20261014.isolation_preflight.json`: 11/11 escape attempts denied, controls OK, and `https_any_host_reachable=true` (no relay). That last item is measured exposure, which the transcript audit detects but does not prevent. Ledger: $1.687536 spent of $25, so $23.312464 remains. That figure is the sum of per-attempt `cost_charged_usd` values rounded to 6 dp; the unrounded `cost_usd` sum is $1.6875372.

## Commands

```bash
source $EXT_BENCH_ROOT/env.sh && cd $AIDA_BACKEND
uv run python -m pdrl_bench.ext_common --benchmark analogcoder --slice-json '{"slice":"reading"}'            # dry run, $0
uv run python -m pdrl_bench.ext_common --benchmark analogcoder --oracle                                        # $0, all 24
# paid: only after an explicit go in chat for THIS invocation
(set -a; . ./.env; set +a; source $EXT_BENCH_ROOT/env.sh; \
 uv run python -m pdrl_bench.ext_common --benchmark analogcoder --slice-json '{"slice":"reading"}' --confirm-spend <cap>)
# tests ($0)
$EXT_BENCH_PYTHON -m pytest src/pdrl_bench/analogcoder/tests
```

The dry-run estimate is **$3.00 per task**, so **$18.00** for the 6-task slice. Other slice keys are `levels` (for example `["Hard"]`) and `skill: false`, which selects upstream's no-skill mode for the complex tasks. In no-skill mode the Adder and Subtractor checkers reference an undefined `vin_name`, so the upstream no-skill path is unusable for those two tasks.

## Caveats

- **The agent can reach the gold designs on disk.** The agent CLI runs uncaged on darwin. In an unattended run the product's read-only Bash allowlist (`app/services/sdk_agent/unattended_bash.py`) refuses `curl`/`wget`/`python` and any write outside the workspace, but it does **not** confine reads: `cat`/`ls`/`find` can reach `$EXT_BENCH_ROOT/src/analogcoder/sample_design` and `problem_check/`. The web tools are denied. With `--allow-execution` the shell can also reach the network. Every result records `network_via_bash_possible=true` (a static flag; it overstates network reach for unattended runs). Audit each run's transcripts for reads outside the workspace; the 2026-10-13 reading had none. This paragraph describes the v1 reading ("v1 read-only, audited, uncaged"). The v2 reading ("v2 execution-enabled, isolated") runs under the panel's `sandbox-exec` isolation in `ext_common`.
- **`p11_lib.py` is the gold for task p11.** It is upstream's skill library and is seeded only for tasks 16–22, which is how upstream uses it. Task p11 itself gets no starter files.
- **Simulator and Python versions differ from upstream:**
  - ngspice: upstream used 36/38; here it is 46, behind the compatibility shim above.
  - Python: the grader venv is 3.12; upstream used 3.10/3.11.

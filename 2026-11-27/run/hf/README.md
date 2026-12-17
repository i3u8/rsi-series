---
license: cc-by-4.0
pretty_name: "Which Failure Does an Intervention Repair? Execution ledger and root-cause labels"
language:
- en
tags:
- agents
- llm-evaluation
- agent-skills
- harness
- failure-analysis
size_categories:
- 100K<n<1M
configs:
- config_name: executions
  data_files: ledger/executions.parquet
  default: true
- config_name: root_cause_all_failures
  data_files: labels/root_cause_all_failures.parquet
- config_name: root_cause_paper_source_cohort
  data_files: labels/root_cause_paper_source_cohort.parquet
---

# Which Failure Does an Intervention Repair? Execution ledger and root-cause labels

This is the data release for **Which Failure Does an Intervention Repair? When Agent Interventions Help, and Where Self-Evolving Skills Stall** (Zihan Jin, Gaoyuan Du, Jiate Li, Dongze Ye, Shawn Li, Yue Zhao, Defu Cao; University of Southern California and Amazon). A shorter version, *The Same Skill, a Different Harness: Tracing Where Agent Recovery Breaks*, appears at the NeurIPS 2026 Workshop on Interpreting Agent Behavior; both papers use this data.

Code: <https://github.com/Zihan-Zoe/same-skill-different-harness>

The study is a matched factorial evaluation of agent interventions: the model, the skill, the execution harness (H0 minimal, H1 answer interface, H2 error feedback and retries, H3 reflection; H4 is a privileged diagnostic), and the inference budget, changed one axis at a time on the same test instances. This dataset contains one row per execution with its score, tokens, and cost, so the paper's performance tables and cost comparisons can be recomputed without calling a model.

**What is not included:** benchmark questions, contexts, workbooks, gold answers, model outputs, trajectories, and judge rationales. Download the benchmarks from their own sources (`splits/SOURCES.md`) and rebuild the splits with the scripts in the code repository.

## Files

| Path | Rows | Contents |
|---|---|---|
| `ledger/executions.parquet` | 718,848 | One row per execution (model × benchmark × task × skill × harness × budget × repeat) with its native score, tokens, and cost. |
| `labels/root_cause_all_failures.parquet` | 391,670 | Root-cause labels for every failed execution, with the labeling layers kept separate. |
| `labels/root_cause_paper_source_cohort.parquet` | 3,939 | The root labels used in the paper's root-conditioned analyses: failed NoSkill + H1 + Medium executions, repeat 1, on the eight main benchmarks. |
| `skills/` | | The frozen skill artifacts, by benchmark and skill method, with `SHA256SUMS`. |
| `splits/` | | Split identifiers and manifests (train, method-validation, harness-validation, test), plus `SOURCES.md` with benchmark sources and versions. |
| `build_hf_ledger.py` | | The script that produced the parquet files from the frozen internal export and checked them against the paper's matrix. |
| `examples/reproduce_pilot.py` | | Reruns the paper's benchmark-level pilot analysis from this ledger. |

## Coverage

- **Models:** Qwen3.5-9B (served locally with vLLM), Claude Sonnet 4.6, Claude Sonnet 5, GPT-5.6-sol (`GPT-5.6` in the files).
- **Benchmarks:** Spreadsheet (SpreadsheetBench verified), LiveMath (LiveMathematicianBench), UCSB SOP (SOPBench), Amazon (Amazon SOP-Bench, aircraft inspection), SimpleQA, SQuAD v1.1, Hotpot Context, Hotpot FullWiki, and BigCode (BigCodeBench-Hard, appendix-only). Together they have 1,872 test instances.
- **Skills:** NoSkill, Direct, SkillOpt, Trace2Skill. All skills were built once by Qwen3.5-9B from training data and reused unchanged for every model.
- **Harnesses:** H0–H3, plus H4 (diagnostic; it uses privileged evaluator feedback and is not a deployable harness, flagged by `diagnostic_h4`).
- **Budgets:** `Default` (the main run) for H0–H4. `Low`, `Medium`, `High` for H1 and H2 only; for the three API models the budget sweep has one repeat. `Default` is a separate configuration, not `Medium`.
- **Repeats:** 3 per cell (1 for the API-model budget sweep). Decoding: seed 42, temperature 0; thinking disabled for Qwen3.5-9B.

## Schema

### `executions`

| Column | Type | Meaning |
|---|---|---|
| `execution_id` | string | Unique execution id; joins to the label files. |
| `benchmark` | string | Benchmark name (see Coverage). |
| `task_id` | string | Benchmark-native task id; matches `splits/`. |
| `model` | string | Target model. |
| `skill` | string | `NoSkill`, `Direct`, `SkillOpt`, or `Trace2Skill`. |
| `harness` | string | `H0`–`H4`. |
| `budget` | string | `Default`, `Low`, `Medium`, or `High`. |
| `repeat` | int | 1–3. |
| `score` | float | Native primary score in [0, 1]. Binary except Amazon (continuous field accuracy). SQuAD and HotpotQA use exact match; SimpleQA uses one common Qwen3.5-9B final-answer grader for all models. |
| `success` | bool | Whether the execution reached full success. |
| `total_tokens` | int | Tokens over all of the agent's model calls in this execution (input + output). Grader calls are excluded. |
| `input_tokens` | int | `total_tokens` − `output_tokens`. |
| `output_tokens` | int | Completion tokens over the agent's model calls. |
| `logged_model_calls` | int | Number of model calls with recorded usage. |
| `cost_usd` | float | `total_tokens` × the model's blended USD per token (see Tokens and cost). 0 for Qwen3.5-9B. |
| `diagnostic_h4` | bool | True for H4 rows. |

A cell's performance in the paper is the mean over repeats of the per-repeat mean `score`:

```python
import pandas as pd
df = pd.read_parquet("ledger/executions.parquet")
cell = (df.groupby(["model", "benchmark", "skill", "harness", "budget", "repeat"])["score"].mean()
          .groupby(["model", "benchmark", "skill", "harness", "budget"]).mean() * 100)
```

Recomputed this way, all 3,456 repeat-level values behind the paper's complete matrix cells match the paper's source matrix exactly.

### `root_cause_all_failures`

One row per failed execution. Labels come from four layers that are kept separate and never overwrite one another:

| Column | Meaning |
|---|---|
| `strict_primary_root`, `strict_root_tier`, `strict_critical_step` | Deterministic, evidence-backed root (AgentRx-style). Null when no critical causal step could be established. |
| `probable_primary_root`, `probable_inference_tier`, `probable_decision_rule` | Probable root for every failure; `probable_inference_tier` says whether it is evidence-backed or heuristic. |
| `judge_root`, `judge_sampling_weight` | AgentRx-style local Qwen judgment for an 8,000-row stratified sample, with its inverse-probability weight. Model-assisted, not human gold. |
| `livemath_three_root` | Exhaustive LiveMath audit restricted to reasoning, procedural, and state/grounding roots. |

### `root_cause_paper_source_cohort`

The 3,939 failures used for the paper's root-conditioned results (2,225 assigned, 1,714 `undetermined`). Columns: `execution_id` (joins to `executions`), `benchmark`, `task_id`, `model`, `source_score`, `root`, `root_origin` (whether the label is a frozen evidence label or an AgentRx judgment).

Root categories: `execution_tool`, `procedural`, `evaluation_answer_contract`, `state_grounding`, `horizon_termination`, `reasoning_planning`, `factual_knowledge_recall`, `unjustified_abstention_calibration`, and `undetermined`.

## Tokens and cost

Token counts come from the usage each provider returned for every agent call. They are null for **Spreadsheet** and **UCSB SOP**, whose runtimes did not record per-call usage. A call that failed at the provider without returning usage counts as 0 tokens.

`cost_usd` uses one blended rate per model, derived from the provider usage audit of the API budget sweep: the tokens of each class (input, output, cache read, cache write) priced at list price, summed, and divided by the total tokens. The rates are Sonnet 4.6 $4.286 × 10⁻⁶, Sonnet 5 $3.052 × 10⁻⁶, and GPT-5.6-sol $4.276 × 10⁻⁶ per token. Qwen3.5-9B was served locally and is priced at 0; wall-clock and accelerator time were not logged uniformly and are not included.

These are the same token counts and rates as in the paper's cost analyses. Rerunning the paper's benchmark-level pilot analysis on this ledger reproduces all of its reported values (for example, 57.4 for the pilot against 53.5 for always using GPT-5.6-sol).

## License

The ledger, labels, skills, and split manifests are released under CC BY 4.0. Task ids refer to third-party benchmarks that keep their own licenses (for example, Amazon SOP-Bench is CC BY-NC 4.0); no benchmark content is redistributed here.

## Citation

```bibtex
@misc{jin2026whichfailure,
  title  = {Which Failure Does an Intervention Repair? When Agent Interventions Help, and Where Self-Evolving Skills Stall},
  author = {Jin, Zihan and Du, Gaoyuan and Li, Jiate and Ye, Dongze and Li, Shawn and Zhao, Yue and Cao, Defu},
  year   = {2026}
}
```

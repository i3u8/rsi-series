# Online signal cascade: preregistration

Written 2026-11-18 before any cascade outcome was computed. Rules below are fixed; nothing is tuned on test outcomes.

## Question

Can a gold-free rule built from the paper's finding ("recovery needs a visible signal"; "missing capability needs a stronger
model") buy most of a stronger model's accuracy at a fraction of its cost, in an online setting where a policy sees only
its own trajectory?

Why not H1 -> H2 escalation: H2 already retries in-episode only when an error is visible, and costs about the same as H1
when nothing fails (median +0% tokens, Figure quality-cost). Re-running H2 after H1 pays twice for what H2 does inline.
The expensive axis is the model, so the cascade escalates across models.

## Setting

- Online: per task, configurations run one at a time; a policy observes only the trajectory it ran (answer text, error
  field, tool events, recovery counters, validity flags). It never sees gold answers, evaluator fields, graders,
  `exact_match`, `f1`, `hard`, `soft`, `grade`, `attempted`, or `evaluation`.
- Simulated by replay: every configuration was already run on the same task instance and repeat (Default budget, test
  split). A policy "runs" a configuration by reading that record.
- Benchmarks: the six with token telemetry (LiveMath, Amazon SOP, SimpleQA, SQuAD, Hotpot Context, Hotpot FullWiki).
  Spreadsheet and UCSB SOP have no token telemetry and are excluded.
- Harness H2 throughout. Skill held fixed between base and target; primary skill = Trace2Skill (the paper's fixed
  reference configuration Trace2Skill+H2); all four skills reported as secondary.

## Signals (base run only; all gold-free)

- `ERROR`: the record's `error` field is non-empty.
- `NOANSWER`: final answer empty or missing; LiveMath `predicted_label` missing; Amazon final attempt `valid` is false.
- `TOOLERR`: last FullWiki tool call has a non-empty `error`; last Amazon tool event has `success` false.
- `ABSTAIN`: QA answer (SimpleQA, SQuAD, Hotpot) matches a fixed abstention pattern
  (`i don't know|i do not know|cannot (be )?determin|not enough information|unable to (find|determine|answer)|unknown|no answer|cannot answer|not (provided|mentioned|stated) in`), case-insensitive.
- `LONG`: SQuAD or Hotpot answer longer than 20 words (the H1/H2 interface asks for a short answer; a long answer is a
  visible contract violation, e.g. the fact-extraction worksheet in the paper's opening case).
- `RECOVERED`: any `recovery_attempts` > 0 during the run (an error was surfaced, even if later fixed).

Rule R1 (primary): escalate if any of ERROR, NOANSWER, TOOLERR, ABSTAIN, LONG.
Rule R2 (secondary): R1 or RECOVERED.

## Policies

For skill s and target model T in {Sonnet 4.6, Sonnet 5, GPT-5.6-sol}:
- Fixed: Qwen3.5-9B+s+H2; T+s+H2.
- Cascade R1/R2: run Qwen+s+H2; if the rule fires, also run T+s+H2 and return T's answer; else return Qwen's.
- Random escalation at the same per-benchmark rate (expected value): tests whether the signal beats chance.
- Oracle escalation (escalate iff Qwen fails; needs gold): headroom only, not a deployable policy.

## Cost

- Primary: mean total tokens per task, summed over every run the policy makes (base + target when escalated).
- Secondary: USD using per-model $/token derived from the provider cost audit; Qwen local runs priced at 0 and,
  as a sensitivity check, at the cheapest API rate.

## Metrics and inference

- Equal-weight macro accuracy over the six benchmarks (native score, 0-100), escalation rate, mean cost.
- Missed failures (Qwen wrong, not escalated) and unnecessary escalations (Qwen right, escalated).
- Paired differences vs each fixed policy with a 95% task-instance cluster bootstrap (2,000 draws, seed 42), repeats kept
  together.

## Success criterion (fixed in advance)

The cascade succeeds if, for some target T, it is within 1 point of T+s+H2 macro accuracy at lower cost, or if it beats
Qwen+s+H2 by at least 5 points while costing less than half of T+s+H2. Otherwise it is reported as a negative result.

## Deviation (recorded before any cascade outcome was computed)

- Per-record scores were validated against the paper's H2 matrix cells: LiveMath `hard`, SimpleQA common-Qwen regrade
  `new_hard`, and SQuAD/Hotpot exact match reproduce every cell within 0.05 points.
- Amazon SOP does not: the raw per-record `hard`/`soft` of the three API models are 0 where the matrix reports 58.5-100,
  so the matrix used a re-scored source that is not located. Amazon SOP is therefore excluded; the replay covers five
  benchmarks (LiveMath, SimpleQA, SQuAD, Hotpot Context, Hotpot FullWiki).

## Study 2: benchmark-level decision from a small labeled pilot (added before its outcomes were computed)

Explore-then-commit per deployment unit. A unit is one benchmark with everything else fixed.
- Decision A: H1 (default) vs H2, per (model, skill, benchmark): 4 x 4 x 5 = 80 units.
- Decision B: H2 (default) vs H3, per (model, skill, benchmark): 80 units.
- Decision C: Qwen3.5-9B+H2 (default) vs T+H2, per (skill, benchmark, T), T in {Sonnet 4.6, Sonnet 5, GPT-5.6-sol}: 60 units.

Procedure, for each unit and each of 200 random task orders (seed 42): run both arms on the first k tasks (k = 10, 20,
50) and read their labels; switch the whole benchmark to the alternative iff its pilot mean exceeds the default's by at
least delta (delta = 0 or 5 points); every task, pilot included, receives the committed arm's answer. Pilot cost counts
both arms; the rest counts the committed arm only. A task's score and tokens are averaged over its three repeats.

Compared with: always default, always alternative, and the per-unit oracle (the arm with the higher full-benchmark mean,
at that arm's cost). Metrics: equal-weight macro score over the five benchmarks averaged over units of the same
decision, tokens and USD per task, regret vs oracle, and the share of units committed to the wrong arm (arm differs from
the oracle's and the full-benchmark gap is at least 2 points). Same price table and five benchmarks as Study 1.

Success (fixed in advance): the pilot policy is cheaper than always-alternative and within 1 point of it, or it beats
both always-arms on score.

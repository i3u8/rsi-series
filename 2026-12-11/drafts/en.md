---
title: "Do Self-Improving Agents Get Better at Improving? Scores Rise, the Improver Barely Changes"
seoTitle: "How to Measure Recursive Self-Improvement: Editor Advantage in Waiting for Gödel, the Hyperagents Re-check, and a Ten-Seed Seed Agent"
description: "RSI Frontier, issue 4. arXiv:2612.06167 splits a self-improving agent into an editor and a target and compares old and new editors on the same targets: across 5 models and 3 benchmarks task scores rise, but evolved editors do not reliably make better edits, they mainly use fewer tokens per edit. Hyperagents' self-improvement advantage narrows sharply once the fixed editor's prompt says where the evaluation logs are. arXiv:2612.12330's seed agent runs preregistered ablations on 10 sealed seeds and withdraws the claim that its acceptance test drives growth; 12 of its 13 adopted changes to its own improver altered no outcome. We reran the seed agent's public code locally."
pubDate: 2026-12-11T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "agent-harness"]
lang: "en"
translatedFrom: "self-improving-agents-improve-at-improving"
series: rsi
---

**Short answer:** what matters in recursive self-improvement (RSI) is the "recursive" part: after improving, does a system get better at the next improvement? Two papers this week measured that, and both say "not yet, mostly." In *Waiting for Gödel*, from Inherent Laboratories and EPFL, agents edit their own harness. Task scores rose for all 5 models on all 3 benchmarks. But with evolved and initial editors on the same targets, the post-edit difference stays under 0.06 in all 15 configurations, positive and negative; evolved editors mostly gained fewer tokens per edit.[1] It also re-checks Hyperagents: tell the fixed editor where earlier generations' evaluation results are, and most of the self-improving version's advantage disappears. The other is a seed agent with no language model. Preregistered ablations on 10 sealed seeds forced its author to withdraw the claim that the acceptance test drives growth, and 12 of the agent's 13 adopted changes to its own procedure altered no test outcome.[2] That code is public and runs on a CPU, and the local rerun is below.

| | What is being improved | Who accepts it | Is the progress real? |
| --- | --- | --- | --- |
| Waiting for Gödel (arXiv:2612.06167, Dec 3) | Weights fixed; the agent edits its own harness, including the "meta agent" that does the editing | Validation reward; editors compared by post-edit reward on the same target, budget and logs | The task gains are real; "better at improving" does not show up reliably; the token savings are real |
| Seed agent (arXiv:2612.12330, Dec 8) | The agent's state (experience, guidance model, primitive library) plus 6 settings of its own improver | Paired bootstrap intervals on held-out worlds; frozen protocol, 10 sealed seeds | State growth is real; the acceptance test bought fewer harmful changes, not more growth; procedure self-improvement is narrow |

If you build self-modifying agents, four things from this week are usable:

1. Before claiming the improver got better, fix the target. Give old and new editors the same start, budget and history, and compare post-edit scores, not how fast each lineage climbed.
2. When you ablate self-improvement, first give the fixed editor the information already in the environment: where the logs are, what the goal is. Otherwise you may just measure whether it thinks to look.
3. Put the acceptance test on the books. Would its budget buy more growth if spent on experience? It may really buy fewer bad changes.
4. Do not compare only the first and last generation; check whether gains accumulate, since intermediate generations often fall back.

This site's [self-evolving agents survey](/blog/self-evolving-agents-survey-2026/) and [recursive self-improvement survey](/blog/rsi-recursive-self-improvement-survey-2026/) both treat "can the ability to improve be improved" as the line between RSI and ordinary self-optimization. The first three issues covered trusting acceptance ([issue 1](/blog/agent-evolution-resolution-hypothesis-elite/), [issue 2](/blog/self-evolving-skills-stall-sealed-judge/)) and whether search is worth its tokens ([issue 3](/blog/evolution-vs-refinement-token-budget/)); this issue is the first time someone measured that line head-on.

## Why a rising score curve cannot prove recursion

The idea goes back to I. J. Good's 1965 "intelligence explosion"; Schmidhuber's Gödel machine made it concrete, a program that may rewrite any part of itself, including the part that searches for rewrites, once it proves the rewrite raises expected utility. The intuitive test is whether capability keeps accelerating.

Waiting for Gödel argues first that acceleration is neither necessary nor sufficient for RSI.[1] Picture a lineage where A0 edits itself into A1, A1 into A2, each step gaining g. Each step changes both the editor and the target, and near the ceiling there is less room, so g can shrink even if every editor beats the last; if later targets offer easy fixes, a growing g says nothing about the editor. A ranking-preserving concave transformation of the axis turns acceleration into deceleration. Composite scores such as Epoch's Capabilities Index share it: models can race ahead at coding while stuck at choosing research directions, and the index rises anyway.

<figure class="not-prose my-6">%%SVG_SWAP%%</figure>

*Figure: the usual reading on the left, the paper's measurement on the right.*

## Fix the target, swap the editor

The paper splits a self-improving agent into editor and target. An agent is model weights plus a code repository holding two roles: a task agent that solves tasks and a meta agent that edits a repository. Weights stay fixed; only the harness changes.

Editor advantage: two editors each edit the same target B with the same code, budget and history, and the difference in validation reward afterwards is the advantage.

Agents are generated by Hyperagents' archive search, with parents sampled toward high editor advantage, high task reward and few children. A parent edits itself into a child, the child edits a fresh copy of the parent, and the difference from the parent's self-edit is the child's editor advantage, so the search rewards being a better editor.

Afterwards, the evolved editor is picked among agents with the highest mean descendant reward, three targets come from the archive at evenly spaced reward levels, and both editors edit each target three times. Kimi K3, Kimi K3.1 Pro and GLM 5.3 Flash play both roles; Sonnet 5.5 and Opus 5.5 act only as meta agent over a GLM 5.3 Flash task agent. Polyglot, Terminal-Bench 2.0 and the ARC-AGI-3 community corpus are each split into train and validation; editors see full training trajectories but only mean validation reward per generation.

## Results: better agents, not better improvers

Every model produced agents with higher validation reward, and stronger models start and end higher. With GLM 5.3 Flash as task agent, Opus 5.5 as editor scored highest, then Sonnet 5.5, then GLM itself.

The editor side is flat.

[![Figure 4 of the paper: multi-target editor swap for 5 models × 3 benchmarks. Left, post-edit rewards of the initial editor A0 (blue) and the evolved editor Ak (purple) on three targets; right, the purple bar is the mean editor advantage, with 15 values between −0.047 and +0.057](/assets/self-improving-agents-improve-at-improving/wfg-fig4-editor-advantage.webp)](https://arxiv.org/abs/2612.06167)

*Figure: Figure 4 of the paper. The purple bar at the right of each panel is the evolved editor's mean advantage; error bars are ±1 standard error.*

Of 15 mean editor advantages, 12 are positive and 3 negative, from +0.057 (GLM 5.3 Flash on Terminal-Bench) to −0.047 (Kimi K3, same benchmark), averaging about +0.007.[^1] The authors call them "positive in most configurations, but vary across models and benchmarks and are not uniformly distinguishable from zero." Both kinds of editor tend to improve weak targets and can degrade strong ones.

Evolved editors did learn things: log-analysis tools, editing guidelines, lineage reconstruction, patch validation, a reviewer agent, context management. They bought efficiency: in 13 of 15 configurations the evolved editor generated fewer tokens per edit, the exceptions both where GLM 5.3 Flash edits itself.[^2]

In the authors' reading, stronger base models change which edit is chosen; evolved harnesses change how it is carried out. A capable initial editor already analyzes logs and runs checks; evolution writes those routines down, and cheaper edits still mean more attempts per budget.

## The Hyperagents gap, mostly closed by one sentence

This runs into Hyperagents, Meta's system built on the Darwin Gödel Machine (DGM), which evolves task-solving and self-modification code together. It reports the full method clearly beating an ablation with the editor fixed, and reads the gap as improved self-improvement.

Waiting for Gödel reran it with the public repository and same base models, on paper review and robotics reward design, changing only the fixed editor's starting prompt. The original prompt is a single sentence:

[![Terminal output: facebookresearch/HyperAgents at 59a68f6. The forward function in meta_agent.py takes an eval_path argument, documented as the path to previously generated agents and their evaluation results, but the instruction sent to the model is only Modify any part of the codebase at {repo_path}; eval_path does not appear in it](/assets/self-improving-agents-improve-at-improving/hyperagents-meta-agent-prompt.webp)](https://github.com/facebookresearch/HyperAgents/blob/main/meta_agent.py)

*Figure: the Hyperagents meta agent receives the evaluation-results path but never tells the model.*

The function receives `eval_path`, documented as the path to earlier agents and their results, yet the model is told only "Modify any part of the codebase at `{repo_path}`." With the original prompt the paper reproduces a large gap. Add one sentence naming `{eval_path}` as that path, and the gap narrows substantially; stating the objective and asking for unattended, exhaustive work brings the medians close. Each setting ran five times.

[![Post 8 of Anja Šurina's thread on X: in Hyperagents a self-modified editor convincingly beats a fixed editor; the gap reproduces with the original prompts and narrows substantially once one sentence says where the eval logs are. Three panels: original, eval path, explicit objective, with best joint score by generation for full Hyperagents and the fixed editor](/assets/self-improving-agents-improve-at-improving/x-anjasurina-hyperagents.webp)](https://x.com/AnjaSurina/status/2128872552130871388)

*Figure: post 8 of the author's thread on X, showing the paper's Figure 6.*

On the chart, the original prompt leaves full Hyperagents near 0.7 median and the fixed editor just above 0.1; with the extra sentence the fixed editor passes 0.6; under the third prompt the curves nearly coincide.[^2] Much of what Hyperagents credits to editor evolution looks like learning to read the logs, which one sentence teaches. Hyperagents is not useless; its baseline was weak. When a self-improving editor beats a fixed one, ask whether the fixed editor knew where the logs were.

## A seed agent with no language model, and a withdrawn claim

The second paper, by Maureese Williams, is smaller and carefully designed. Its seed agent has no language model. It searches a catalog of candidate rules for synthetic rule-inference tasks under a scan budget, and fails for two reasons: the right candidate lies outside the budget, or its primitives cannot express it. Learned search guidance handles the first, a world-and-self model fitted by EM that records which primitives co-occur and how readily the agent finds each. Inventing primitives handles the second: an ordinal grammar yields 3,456 depth-one candidates, proposed only if they fit at least two uncovered tasks, at most 40 per life.

A change is kept only if its paired 95% bootstrap interval on fresh held-out worlds is above zero, and library changes must leave earlier areas within 2%. Protocol v11.1 was hash-frozen, its four gates and a forecast committed in advance, and run on 10 sealed seeds over 7 areas.

First, the state grows: on a held-out draw never used for acceptance, every area and pool rose on every seed, area medians +32% to +431%, and 9 of 10 seeds passed all four gates.

Second layer: which part does the work, judged by rules for seven arms committed before any ran.

<figure class="not-prose my-6">%%SVG_ARMS%%</figure>

*Figure: mean log growth of each arm over ten seeds.*

Without learned guidance the agent reached 2% of full growth; without invention, 64%. The surprise, for the author too, is the acceptance test. "Accept-all", which keeps every proposal, ties the full agent. "Matched", which keeps every proposal and spends the test's scans on more experience, leads by 0.111 on the 7 new seeds, interval [0.042, 0.190]; the arm given the same wall-clock time leads by 0.072 over all 10 seeds. Under preregistered rule 2 the author withdraws the claim that the acceptance test drives growth, and says so in the abstract.

[![Table 10 of the paper: preregistered arms over ten seeds. Full G 0.721; accept-all 0.737 (tie, 58 of 210 harmful); point 0.768 (tie, 42 of 194); matched 0.827 (ahead, +0.111 [+0.042, +0.190]); no-guidance 0.016, frequency 0.533 and no-invention 0.459 (all behind); time-matched 0.793 (ahead)](/assets/self-improving-agents-improve-at-improving/seed-table10-arms.webp)](https://arxiv.org/abs/2612.12330)

*Figure: Table 10 of the paper. The Harmful column counts kept changes that made their own area worse.*

The test bought something else: fewer bad changes kept. Of the full agent's 117 kept changes, 10 made their own area worse, against 58 of 210 and 42 of 194 under the two cheaper rules; the author calls this "suggestive only" because the label is noisy. Testing cost about 2.5 times living, and accept-all matched the full agent's growth with 29% of its scans.

The third layer bears on RSI. Version 11 gives the agent six settings for its own procedure, such as rejections before a kind of change is retired, the extension cap, and recurrences an invented primitive needs. Every second life the ledger votes on a setting, and old-setting and new-setting branches are compared on 48 dedicated worlds. Nine of ten seeds adopted at least one change, 13 in all, seven of them raising the extension cap to 80.

Of 46 such tests, 36 had both branches score identically on every world, and all 12 "cheaper" adoptions came from those 36; the tenth saved held only over the test's one or two lives. Only one adoption came from a better result, plausibly chance among the ten tests where branches differed, so it needs replication. The paper concludes this holds only narrowly: the agent picks among options someone else wrote.

## Local reproduction

The seed agent's repository offers three levels of reproduction, all run here on an 8-core Linux machine with Python 3.12.9 and the pinned requirements, at commit `5b34300`.

First, `reproduce_tables.sh` checks the frozen files' hashes, all passing, then regenerates every analysis file and paper table from the committed runs in 16 seconds. Its final `git diff` reports differences on Linux because the repository stores Windows line endings byte for byte. Ignoring line endings, all 7 LaTeX tables match the committed ones, and 11 floats in two JSON files differ in their last one or two digits, such as `0.23195853610305392` versus `...395`.[^3]

Second, `platform_check.py` checks whether this machine draws the same worlds as the reference platform. Five of seven areas match; the two metric areas differ, as the README says, because they depend on the last bits of `numpy.fft.rfft` and on how `argsort` orders ties.

Third, a sealed seed rerun from scratch. %%RERUN%%

[![Terminal output: local from-scratch rerun of seed 919127 (r24), held-out results and audit, followed by a per-area comparison with the committed c24; drawn13 went from 328 to 377 locally and from 328 to 343 in the committed run](/assets/self-improving-agents-improve-at-improving/seed-rerun-terminal.webp)](https://github.com/MMWilliams/rsi)

*Figure: local rerun of seed 919127. Above, the rerun's held-out results and audit output; below, the rerun (r24) compared with the committed run (c24) by area.*

Waiting for Gödel has not released code, and its experiments call five commercial or open-weight models, so it was not rerun. The Hyperagents ablation also needs model APIs, so only the repository's prompt text was checked.

## The same week

- **Improving the Improver** (arXiv:2612.14010, Dec 8, CMU). The same question for web search agents: a creator edits the executor's harness and itself, and every creator generation edits the same reference executor under identical conditions. Over three benchmarks, three models and eight generations, evolved creators can beat the initial one, but gains do not accumulate. On BrowseComp-Plus generation 1 already matches generation 8; on the DeepSearchQA test split no later creator beats generation 0's F1 capability; on WideSearch generation 8 beats generation 0, so first-versus-last would suggest recursive improvement worked. Co-evolution does sharpen evidence retrieval, lifting BrowseComp-Plus recall from 82.3% to over 92%.[3]
- **A meta-analysis of self-training loops** (arXiv:2612.14864, Dec 9). A review of weight-updating loops (sample, filter, retrain) on verifiable math and code: 720 outcome series from 55 studies. Multi-round loops raise the log odds of a correct answer by 0.35 (95% CI 0.24 to 0.45), single rounds by 0.18, online reinforcement learning by 0.63, and every prediction interval includes losses. Increments shrink round by round with no acceleration, and few studies report compute-matched controls.[4]

<figure class="not-prose my-6">%%SVG_ROUNDS%%</figure>

*Figure: the mean change by round for self-training loops, against a "every round adds as much" reference line.*

- **Verification Plateau and RVD** (arXiv:2612.12902, Dec 8). As the solver evolves, more candidate pools contain a correct trajectory, but realized accuracy lags; on AppWorld the gap grows from 8.7 to 23.8 points over ten rounds. A lightweight verifier trained on post-commit execution and tests beats a prompted selector by 4.7 points (AppWorld) and 4.1 (LiveCodeBench). The loop stalls at selecting, not generating.[5]
- **HER-Bench** (arXiv:2612.09903, Dec 6). An agent writes another research agent's harness from a specification, iterates and picks its best version. Across 164 tasks from 37 ICLR 2025 papers, all seven builders' picks beat their initial harness, 0.54 to 2.08 out of 4 on average. Code is public.[6]
- **RSI Bench** (Scale Labs, Dec 2). 45 AI R&D tasks scored by how much of the gap from baseline to theoretical best a submission closes on a hidden test. The best of 13 frontier models, GPT-6.2 Astra, closes 29.7% on average; none tops 6.2% on pre-training tasks. It measures improving AI R&D systems, not whether improving makes better improvers.[7]
- **An Anthropic working paper** (Dec 10). Economists use an economic model of RSI to read the recent acceleration in Anthropic's Epoch Capabilities Index (AECI): about 186 today, above 300 by the end of 2028 in 69% of examined cases. It infers feedback from the trajectory, the route Waiting for Gödel calls insufficient.[8]

## Open threads from last time

SealedLoop is still at `ce76572`, training scripts "coming soon"; Which Failure is still at `7088cf4`; Resolution Hypothesis and ELITE still have no code; the FlashEvolve repository still does not resolve; BranchCert is still at `2638146`, and neither GEPA (v0.1.4) nor OpenEvolve (v0.4.1) has a comparable acceptance gate on main. OpenEvolve did add an ALE-Bench harness to its examples on December 10. SkillOpt-Lite is still at `4cb4eee`.

## My take

This week's papers say one thing: in today's self-improvement loops the "self" part works and the "recursive" part has not shown up. Harness-editing agents raise task scores, the seed agent grows its state, self-training loops gain every round. Isolate "did the improver get better," and the signal turns weak or shrinks before one prompt sentence or one control arm.

Waiting for Gödel's most useful contribution is the ruler, not the negative result. "Fix the target, swap the editor" works beyond harnesses, for weights, training recipes, even hardware. The authors note fixed-weight harness editing is only a first test, proving neither that broader self-improvement is safe nor that it is impossible. An editor that picks better edits probably needs to change its own weights, or at least find bottlenecks and design experiments itself. When that arrives, this ruler is ready.

The seed agent shows how to report a self-improving system honestly. Preregistered rules forced the author to withdraw the claim he most wanted, and the paper ends with a table of supported, withdrawn and unshown claims plus an audit of its own repository. Where earlier issues found gamed acceptance, it fixes the decision rules first.

Last, the Hyperagents sentence: if an ablation baseline lacks information already in the environment, the measured "self-improvement gain" may just be "does it think to look." Anyone running such experiments should check their control arms for it.

Next week: whether Waiting for Gödel releases code and anyone applies editor advantage to weight-updating loops; whether the seed agent's one "better" adoption replicates; the Improving the Improver and HER-Bench repositories; and the open threads above.

[^1]: The 15 values as labeled at the right of the paper's Figure 4: Polyglot +0.008, +0.022, −0.036, +0.040, +0.018; Terminal-Bench 2.0 +0.012, −0.047, +0.057, +0.010, +0.012; ARC-AGI-3 +0.012, +0.003, −0.023, +0.009, +0.012 (columns in the order Kimi K3.1 Pro, Kimi K3, GLM 5.3 Flash, Sonnet 5.5, Opus 5.5). The average is computed from these 15 numbers; the paper does not report it.

[^2]: The token count by configuration is judged from bar heights in the paper's Figure 5; the Hyperagents scores under the three prompts are approximate readings of the median curves in Figure 6, since the text gives no exact numbers.

[^3]: The repository's `.gitattributes` says `* -text`, so checkouts equal the committed bytes on every system and the frozen-file hashes hold on Windows too; the cost is different line endings for files regenerated on Linux. The floating-point differences are in `analysis/review002-arms.json` and `analysis/review002-second-draw.json`.

## Sources

1. Surina, Foster, Kirsch, Hughes, *Waiting for Gödel: Do Self-Improving Agents Improve at Improving?*, arXiv:2612.06167, 2026-12-03: <https://arxiv.org/abs/2612.06167>; blog: <https://inherentlabs.ai/research/waiting-for-godel>; author thread: <https://x.com/AnjaSurina/status/2128872532161814638>
2. Williams, *A Seed Agent That Improves Its Own State: Guidance and Invention Across Seven Areas, with a Ten-Seed Replication and Preregistered Ablations*, arXiv:2612.12330, 2026-12-08: <https://arxiv.org/abs/2612.12330>; code: <https://github.com/MMWilliams/rsi> (commit `5b34300`)
3. Lu, Yang, Ao, *Improving the Improver: Does Recursive Harness Improvement Emerge in Web Search Agents?*, arXiv:2612.14010, 2026-12-08: <https://arxiv.org/abs/2612.14010>
4. Garrido-Merchán, *Recursive Self-Improvement of Large Language Models: A Meta-Analysis*, arXiv:2612.14864, 2026-12-09: <https://arxiv.org/abs/2612.14864>
5. Zhang et al., *When Solver Progress Outruns Selection in Self-Evolving Agents*, arXiv:2612.12902, 2026-12-08: <https://arxiv.org/abs/2612.12902>
6. *HER-Bench: Can Agents Build and Evolve a Research Agent Harness?*, arXiv:2612.09903, 2026-12-06: <https://arxiv.org/abs/2612.09903>; code: <https://github.com/kekekawaii2839/her-bench>
7. Yi, Gosai, *Introducing RSI Bench: Measuring Whether AI Agents Can Improve Themselves*, Scale Labs, 2026-12-02: <https://labs.scale.com/blog/rsi-bench>
8. Jones et al., *Recursive self-improvement and the pace of AI progress*, Anthropic working paper, 2026-12-10: <https://www.anthropic.com/research/working-papers/2026-04>
9. Hyperagents public repository: <https://github.com/facebookresearch/HyperAgents> (commit `59a68f6`), `meta_agent.py`
10. On this site: [survey of self-evolving agents](/blog/self-evolving-agents-survey-2026/), [survey of recursive self-improvement](/blog/rsi-recursive-self-improvement-survey-2026/), [issue 1: self-evolving agents are stuck at acceptance](/blog/agent-evolution-resolution-hypothesis-elite/), [issue 2: where self-evolving skills stall](/blog/self-evolving-skills-stall-sealed-judge/), [issue 3: is evolution worth its tokens](/blog/evolution-vs-refinement-token-budget/)

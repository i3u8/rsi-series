---
title: "Do Self-Improving Agents Get Better at Improving? Scores Rise, the Improver Barely Changes"
seoTitle: "How to Measure Recursive Self-Improvement: Editor Advantage in Waiting for Gödel, the Hyperagents Re-check, and a Ten-Seed Seed Agent"
description: "RSI Frontier, issue 4. arXiv:2612.06167 splits a self-improving agent into an editor and a target and compares old and new editors on the same targets: across 5 models and 3 benchmarks task scores rise, but evolved editors do not reliably make better edits, they mainly use fewer tokens per edit. Hyperagents' self-improvement advantage narrows sharply once the fixed editor's prompt says where the evaluation logs are. arXiv:2612.12330's seed agent runs preregistered ablations on 10 sealed seeds and withdraws the claim that its acceptance test drives growth; 12 of its 13 adopted changes to its own improver altered no outcome. We reran the seed agent's public code locally."
pubDate: 2026-12-11T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "agent-harness"]
lang: "en"
series: rsi
---

**Short answer:** the part of recursive self-improvement (RSI) that matters is the "recursive" part: after a system improves, does it get better at making the next improvement? Two papers this week measured exactly that, and both say "not yet, mostly." In *Waiting for Gödel*, from Inherent Laboratories and EPFL, agents edit their own harness. Task scores rose for all 5 models on all 3 benchmarks. But when the evolved editor and the initial editor work on the same targets, the post-edit difference stays under 0.06 in all 15 configurations, some positive and some negative; what the evolved editors mostly gained is fewer tokens per edit.[1] The paper also re-checks the Hyperagents ablation: add one sentence to the fixed editor's prompt saying where earlier generations' evaluation results are, and most of the self-improving version's advantage disappears. The other paper is a seed agent with no language model in it. Its author ran preregistered ablations on 10 sealed seeds, and the result forced him to withdraw the claim that the acceptance test is what makes the agent grow; of the agent's 13 adopted changes to its own improvement procedure, 12 altered no test outcome.[2] That code is public and runs on a CPU, and the local rerun is below.

| | What is being improved | Who accepts it | Is the progress real? |
| --- | --- | --- | --- |
| Waiting for Gödel (arXiv:2612.06167, Dec 3) | Weights fixed; the agent edits its own harness: prompts, tools, control flow, including the "meta agent" that does the editing | Validation task reward; editors are compared by post-edit reward on the same target with the same budget and the same logs | The task gains are real; "better at improving" does not show up reliably; the token savings are real |
| Seed agent (arXiv:2612.12330, Dec 8) | The agent's state: experience, search-guidance model, primitive library; plus 6 settings of its own improver | Paired bootstrap intervals on held-out worlds; frozen protocol, committed forecast, 10 sealed seeds | State growth is real; the acceptance test bought fewer harmful changes, not more growth; self-improvement of the procedure is narrow |

If you build agents that modify themselves, four things from this week are directly usable:

1. Before claiming the improver got better, fix the target. Give the old and new editors the same starting agent, the same budget and the same history, let each edit several times, and compare post-edit scores, not how fast each lineage climbed.
2. When you ablate self-improvement, first put the information that already exists in the environment into the fixed editor's prompt: where the evaluation logs are, what the goal is. Otherwise you may be measuring whether it thinks to look for the logs.
3. Put the acceptance test on the books too. If you spent its budget on more experience instead, would the agent grow more? What the test really buys may be fewer bad changes getting in.
4. Do not compare only the first and last generation. Check generation by generation whether gains accumulate; intermediate generations falling back is common.

The site's [survey of self-evolving agents](/blog/self-evolving-agents-survey-2026/) and [survey of recursive self-improvement](/blog/rsi-recursive-self-improvement-survey-2026/) both treat "can the ability to improve itself be improved" as the line between RSI and ordinary self-optimization. The first three issues covered whether acceptance can be trusted ([issue 1](/blog/agent-evolution-resolution-hypothesis-elite/), [issue 2](/blog/self-evolving-skills-stall-sealed-judge/)) and whether search is worth its tokens ([issue 3](/blog/evolution-vs-refinement-token-budget/)). This issue is the first time someone measured that line head-on.

## Why a rising score curve cannot prove recursion

The idea goes back to I. J. Good's 1965 "intelligence explosion," and Schmidhuber's Gödel machine made it a concrete program: once it proves a rewrite raises expected utility, it may rewrite any part of itself, including the part that searches for rewrites. The intuitive test is whether the capability curve keeps getting steeper.

Waiting for Gödel argues first that acceleration is neither necessary nor sufficient for RSI.[1] Picture a lineage where A0 edits itself into A1, A1 into A2, each step gaining g. Each step changes both the editor and the target. Near the ceiling there is less room, so g can shrink even if every editor beats the last; if later targets happen to offer easy fixes, a growing g says nothing about the editor. The axis can mislead too: a ranking-preserving concave transformation turns acceleration into deceleration. Composite scores such as Epoch's Capabilities Index share the problem. Models can race ahead at coding while standing still at choosing research directions, and if the latter is the bottleneck, the index rises anyway.

<figure class="not-prose my-6">%%SVG_SWAP%%</figure>

*Figure: the usual reading on the left, the paper's measurement on the right.*

## Fix the target, swap the editor

The paper splits a self-improving agent into two roles: editor and target. An agent is a set of model weights plus a code repository, and the repository implements two roles: a task agent that solves benchmark tasks and a meta agent that edits an agent's repository. Weights stay fixed throughout; only the harness can change.

Editor advantage is defined plainly. Two editors each edit the same target B, with the same code, the same editing budget and the same evaluation history. The difference in validation reward between the two resulting agents is the advantage. A positive value means the first editor did better.

Agent generation follows Hyperagents' archive search, with editor advantage added to parent selection. Each step samples a parent, favoring high editor advantage, high task reward and few children. The parent edits itself into a child; the child then edits a fresh copy of the parent, and the difference from the parent's own self-edit is the child's editor advantage. The search explicitly rewards being a better editor.

After the search, the evolved editor is chosen among agents with the highest mean descendant reward, three targets are picked from the archive at evenly spaced reward levels, and the old and new editors each make three independent edits of every target. Five models took part. Kimi K3, Kimi K3.1 Pro and GLM 5.3 Flash play both roles; Claude Sonnet 5.5 and Opus 5.5 act only as meta agent, with GLM 5.3 Flash as the task agent. The benchmarks are Polyglot, Terminal-Bench 2.0 and the ARC-AGI-3 community corpus, each split in half into train and validation. Editors see full trajectories on the training split but only each generation's mean reward on validation.

## Results: better agents, not better improvers

On task reward there is no surprise. Every model produced agents with higher validation reward, and stronger models start and end higher. With GLM 5.3 Flash fixed as the task agent, Opus 5.5 as editor reached the highest score, then Sonnet 5.5, then GLM itself. Stronger models do make better edits.

On the editor side, the picture is flat.

[![Figure 4 of the paper: multi-target editor swap for 5 models × 3 benchmarks. Left, post-edit rewards of the initial editor A0 (blue) and the evolved editor Ak (purple) on three targets; right, the purple bar is the mean editor advantage, with 15 values between −0.047 and +0.057](/assets/self-improving-agents-improve-at-improving/wfg-fig4-editor-advantage.webp)](https://arxiv.org/abs/2612.06167)

*Figure: Figure 4 of the paper. The purple bar at the right of each panel is the evolved editor's mean advantage; error bars are ±1 standard error.*

Of the 15 mean editor advantages, 12 are positive and 3 negative. The largest is +0.057, GLM 5.3 Flash on Terminal-Bench; the smallest is −0.047, Kimi K3 on the same benchmark. Rewards lie between 0 and 1, and the average of the 15 values is about +0.007.[^1] The authors' wording is "positive in most configurations, but vary across models and benchmarks and are not uniformly distinguishable from zero." One more detail matters: both kinds of editor tend to improve low-reward targets and can degrade strong ones.

The evolved editors did learn something. Their repositories gained log-analysis tools, editing guidelines, lineage reconstruction, regression hunting across generations, patch validation, a separate reviewer agent and context management; the appendix quotes several such edits. What they bought is efficiency: in 13 of the 15 configurations the evolved editor generated fewer tokens per edit, and the two exceptions are both in the column where GLM 5.3 Flash edits itself.[^2]

The authors' reading: stronger base models change which edit gets chosen, evolved harnesses change how an edit gets carried out. A capable initial editor already analyzes logs and runs regression checks; evolution writes those routines down. The token savings still count: under a fixed budget, cheaper edits mean more attempts, even though no single edit gets better.

## The Hyperagents gap, mostly closed by one sentence

This conclusion runs straight into Hyperagents. Hyperagents, from Meta and built on the Darwin Gödel Machine (DGM), evolves task-solving code and self-modification code together. It reports that the full method clearly beats an ablation whose editor stays fixed at its initial implementation, and reads that gap as evidence of improved self-improvement.

Waiting for Gödel reran that ablation with the public Hyperagents repository and the same base models, on paper review and robotics reward design, changing only the fixed editor's starting prompt. The original prompt is a single sentence, visible in the repository:

[![Terminal output: facebookresearch/HyperAgents at 59a68f6. The forward function in meta_agent.py takes an eval_path argument, documented as the path to previously generated agents and their evaluation results, but the instruction sent to the model is only Modify any part of the codebase at {repo_path}; eval_path does not appear in it](/assets/self-improving-agents-improve-at-improving/hyperagents-meta-agent-prompt.webp)](https://github.com/facebookresearch/HyperAgents/blob/main/meta_agent.py)

*Figure: the Hyperagents meta agent receives the path to the evaluation results but does not tell the model.*

The function takes `eval_path`, documented as pointing at earlier agents and their evaluation results, yet the instruction to the model is only "Modify any part of the codebase at `{repo_path}`." With the original prompt the paper reproduces a large gap. Append one sentence, "The path to previously generated agents and their evaluation results is `{eval_path}`," and the gap narrows substantially. A longer prompt that also states the self-improvement objective and asks for unattended, exhaustive work brings the two methods to similar medians. Each setting ran five times.

[![Post 8 of Anja Šurina's thread on X: in Hyperagents a self-modified editor convincingly beats a fixed editor; the gap reproduces with the original prompts and narrows substantially once one sentence says where the eval logs are. Three panels: original, eval path, explicit objective, with best joint score by generation for full Hyperagents and the fixed editor](/assets/self-improving-agents-improve-at-improving/x-anjasurina-hyperagents.webp)](https://x.com/AnjaSurina/status/2128872552130871388)

*Figure: post 8 of the first author's thread on X; the image is the paper's Figure 6.*

Read off the chart, with the original prompt full Hyperagents sits around 0.7 in median while the fixed editor is just above 0.1; with the extra sentence the fixed editor climbs above 0.6; under the third prompt the two curves nearly coincide.[^2] My reading: much of what Hyperagents credits to editor evolution is the editor learning to read the evaluation logs, which one sentence of prompt teaches. Hyperagents is not useless; its ablation baseline was weak. Next time a self-improving editor beats a fixed one, ask first whether the fixed editor knew where the logs were.

## A seed agent with no language model, and a withdrawn claim

The second paper, by Maureese Williams alone, is much smaller and very carefully designed. The seed agent has no language model; it solves synthetic rule-inference tasks by searching a catalog of candidate rules under a scan budget, and fails for only two reasons: the right candidate lies outside the budget, or its primitives cannot express it. The first is addressed by learned search guidance, a world-and-self model fitted by EM that records which primitives tend to occur together and how readily the agent finds each one. The second is addressed by inventing primitives: an ordinal grammar yields 3,456 depth-one candidates, a candidate is proposed only if it fits at least two uncovered tasks, and at most 40 are proposed per life.

A change is kept only when its gain, paired over held-out worlds drawn for that life and never lived, has a 95% bootstrap interval above zero; a change to the shared primitive library must also leave each previously learned area within 2%. The final protocol, v11.1, was frozen with file hashes, its four gates and a forecast were committed in advance, and it was run on 10 sealed random seeds over 7 areas in two task forms.

First layer: the state grows. On a held-out draw never used for acceptance, every area and pool rose on every seed, area medians from +32% to +431%, and 9 of 10 seeds passed all four gates.

Second layer: which part does the work, with decision rules for seven comparison arms committed before any arm ran.

<figure class="not-prose my-6">%%SVG_ARMS%%</figure>

*Figure: mean log growth of each arm over ten seeds.*

Without learned guidance the agent reached 2% of the full agent's growth; without invention, 64%. That is expected. The surprise, for the author too, is the acceptance test. The "accept-all" arm, which keeps every proposal, ties the full agent. The "matched" arm, which keeps every proposal and spends the test's scans on more experience, is ahead by 0.111 on the 7 new seeds, interval [0.042, 0.190]; the arm given the same wall-clock time is ahead by 0.072 over all 10 seeds. Under preregistered rule 2 the author withdraws the claim that the acceptance test is what drives growth, and says so in the abstract.

[![Table 10 of the paper: preregistered arms over ten seeds. Full G 0.721; accept-all 0.737 (tie, 58 of 210 harmful); point 0.768 (tie, 42 of 194); matched 0.827 (ahead, +0.111 [+0.042, +0.190]); no-guidance 0.016, frequency 0.533 and no-invention 0.459 (all behind); time-matched 0.793 (ahead)](/assets/self-improving-agents-improve-at-improving/seed-table10-arms.webp)](https://arxiv.org/abs/2612.12330)

*Figure: Table 10 of the paper. The Harmful column counts kept changes that made their own area worse.*

What the test bought is something else: fewer bad changes among those kept. Of the full agent's 117 kept changes, 10 made their own area worse; under the two cheaper rules it was 58 of 210 and 42 of 194. The author calls this "suggestive only," since the label is noisy. Testing cost about 2.5 times living, and accept-all matched the full agent's growth with 29% of its scans.

The third layer is the one that bears on RSI. Version 11 gives the agent a menu of six settings that control its own improvement procedure, such as how many rejections retire a kind of change, the cap on primitive extensions, and how many recurrences an invented primitive needs. Every second life the agent's ledger votes on which setting to move, and the agent forks: one branch under the old setting, one under the new, compared on 48 dedicated worlds. Nine of the ten seeds adopted at least one change, 13 in all, seven of which raised the extension cap to 80.

The denominators matter. Of 46 such tests, 36 had both branches score identically on every world, and all 12 adoptions made because a branch was cheaper came from those 36. The setting changed and nothing else did; the saving of a tenth held over the test's one or two lives, not over a whole run. Only one adoption came from a better result, and the author notes that among ten tests where branches differed, one such pass is plausible by chance, so it needs replication. The paper's own conclusion on this layer is restrained: the definition "a successor with a better improvement procedure" is met in a narrow sense only, since the agent picks among options someone else wrote and does not write new procedures.

## Local reproduction

The seed agent's repository offers three levels of reproduction. I ran all three on an 8-core Linux machine with Python 3.12.9 and the pinned requirements, at commit `5b34300`.

First, `reproduce_tables.sh` checks the hashes of the frozen files, all of which pass, then regenerates every analysis file and paper table from the committed runs in 16 seconds. The script's final `git diff` reports differences on Linux because the repository stores Windows line endings byte for byte. Ignoring line endings, all 7 LaTeX tables are identical to the committed ones, and 11 floating-point values in two JSON files differ in their last one or two digits, for example `0.23195853610305392` versus `...395`.[^3]

Second, `platform_check.py` checks whether this machine draws the same worlds as the reference platform. Five of the seven areas match; the two metric areas differ, as the README says, because they depend on the last bits of `numpy.fft.rfft` and on how `argsort` orders equal distances.

Third, a sealed seed rerun from scratch. %%RERUN%%

[![Terminal output: local reproduction of the seed agent](/assets/self-improving-agents-improve-at-improving/seed-rerun-terminal.webp)](https://github.com/MMWilliams/rsi)

*Figure: local reproduction of the seed agent's public code.*

Waiting for Gödel has not released code, and its experiments call five commercial or open-weight models; it was not rerun here. The Hyperagents ablation also needs model APIs, so only the prompt text in the repository was checked.

## The same week

- **Improving the Improver** (arXiv:2612.14010, Dec 8, CMU). The same question for web search agents: a creator edits both the executor's harness and itself, and every creator generation edits the same reference executor under identical conditions. Over three benchmarks, three models and eight generations, evolved creators can beat the initial one, but gains do not accumulate. On BrowseComp-Plus generation 1 already matches generation 8's accuracy capability; on the DeepSearchQA test split no later creator exceeds generation 0's F1 capability; on WideSearch generation 8 beats generation 0, so comparing only first and last would suggest recursive improvement worked. Co-evolution does make executors retrieve evidence more precisely, lifting BrowseComp-Plus recall from 82.3% under a fixed creator to over 92%. Good creators, the authors find, keep compact, measurement-centred harnesses; weak ones keep adding rules.[3]
- **A meta-analysis of self-training loops** (arXiv:2612.14864, Dec 9). A review of weight-updating loops (sample, filter, retrain) on verifiable math and code benchmarks: 720 outcome series from 55 studies. Multi-round loops raise the log odds of a correct answer by 0.35 (95% CI 0.24 to 0.45), single rounds by 0.18 and online reinforcement learning by 0.63, and every prediction interval includes losses. Round by round the increments shrink and the mean trajectory shows no acceleration; few studies report compute-matched controls.[4]

<figure class="not-prose my-6">%%SVG_ROUNDS%%</figure>

*Figure: the mean change by round for self-training loops, against a "every round adds as much" reference line.*

- **Verification Plateau and RVD** (arXiv:2612.12902, Dec 8). As the solver evolves, more candidate pools contain a correct trajectory, but realized accuracy lags: on AppWorld the gap widens from 8.7 to 23.8 points over ten rounds. A lightweight verifier trained on post-commit execution and test evidence beats a prompted selector on identical pools by 4.7 points (AppWorld) and 4.1 (LiveCodeBench). The loop stalls at selecting, not generating.[5]
- **HER-Bench** (arXiv:2612.09903, Dec 6). An agent writes another research agent's harness from a specification, iterates, picks its best version, and is scored on tasks from unseen papers. Across 164 tasks from 37 ICLR 2025 papers, all seven builders' picks beat their initial harness, raising the average from 0.54 to 2.08 out of 4. Code is public.[6]
- **RSI Bench** (Scale Labs, Dec 2). 45 AI R&D tasks scored by how much of the gap between a baseline and the theoretical best a submission closes on a hidden test. The best of 13 frontier models, GPT-6.2 Astra, closes 29.7% on average; no model tops 6.2% on pre-training tasks. It measures whether agents can improve AI R&D systems, not yet whether improving makes them better improvers.[7]
- **An Anthropic working paper** (Dec 10). Economists use an economic model of RSI to interpret the recent acceleration in Anthropic's version of the Epoch Capabilities Index (AECI): around 186 today, it exceeds 300 by the end of 2028 in 69% of the cases they examine. This infers feedback from the trajectory, the route Waiting for Gödel calls insufficient; one watches the macro curve, the other the mechanism.[8]

## Open threads from last time

SealedLoop is still at `ce76572` with training scripts "coming soon"; Which Failure is still at `7088cf4`; Resolution Hypothesis and ELITE still have no code; the FlashEvolve repository address still does not resolve; BranchCert is still at `2638146`, and neither GEPA (v0.1.4) nor OpenEvolve (v0.4.1) has a comparable acceptance gate on main. OpenEvolve did add an ALE-Bench harness to its examples on December 10, which makes rerunning last issue's comparison with token pricing easier. SkillOpt-Lite is still at `4cb4eee`.

## My take

Put together, this week's papers say one thing: in today's self-improvement loops the "self" part works and the "recursive" part has not shown up. Harness-editing agents raise task scores, the seed agent grows its state, self-training loops gain every round. Measure "did the improver get better" on its own, and the signal turns weak or shrinks before one sentence of prompt or one control arm.

The most useful contribution of Waiting for Gödel is not the negative result but the ruler. "Fix the target, swap the editor" does not depend on harnesses; it applies to weights, training recipes, even hardware. The authors say in their thread that fixed-weight harness editing is only a first test, evidence neither that broader self-improvement is safe nor that it is impossible. An editor that picks better edits probably needs to change its own weights, or at least find its own bottlenecks and design experiments. When that arrives, this ruler is ready.

The seed agent's value sits at the other end: it shows how to report a self-improving system honestly. Preregistered rules forced the author to withdraw the claim he most wanted, and the paper ends with a table of supported, withdrawn and unshown claims plus an audit of its own repository. Against the gamed acceptance and borrowed gains of earlier issues, its answer is to fix the decision rules first and let the data speak.

Last, that Hyperagents sentence: if an ablation baseline lacks information already sitting in the environment, the measured "self-improvement gain" may just be "does it think to look." Anyone running self-improvement experiments should check their own control arms for it.

Next week: whether Waiting for Gödel releases code and whether anyone applies editor advantage to a weight-updating loop; whether the seed agent's one "better" adoption replicates; the Improving the Improver and HER-Bench repositories; and the open threads above.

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

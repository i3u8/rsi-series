---
title: "Is evolution worth its tokens? On the same budget, refining one program beat archive-based evolution"
seoTitle: "Is AlphaEvolve-style evolutionary search worth it? FlashEvolve's token-fair study, coding agents editing solvers, and BranchCert acceptance"
description: "RSI Frontier, issue 3. arXiv:2611.40326 puts LLM program search on one token ledger: across 40 ALE-Bench problems, repeatedly refining one program beats ShinkaEvolve-style archive evolution by 140 points and OpenEvolve by about 200. arXiv:2611.36339 lets coding agents edit mature solvers, and on TSP the best agent edit is matched by changing the population from 300 to 100. arXiv:2611.41181 (BranchCert) decides acceptance after reading about a fifth of the score table, while a GEPA-style three-task minibatch gate accepts a non-qualifying candidate in 57.8% of replayed runs. This post reruns the public code and data of all three."
pubDate: 2026-12-04T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "algorithm-discovery"]
lang: "en"
translatedFrom: "evolution-vs-refinement-token-budget"
series: rsi
---

**The short answer:** the three most useful papers this week all do the accounting of a self-improvement loop. A token-fair study from Rutgers and collaborators puts every model call on one ledger and finds that, on 40 ALE-Bench problems at 600k tokens each, search that keeps refining one program beats ShinkaEvolve-style archive evolution by 140 points and OpenEvolve by about 200. The archive makes every tested program more expensive, and each program buys less improvement. [1] A SUSTech study hands mature human-written solvers to coding agents such as Codex and Kimi-code. On PFSP they invent real new search mechanisms; on TSP, the best edit is exactly as good as changing the population from 300 to 100. [2] BranchCert, from HKUST and collaborators, prices the acceptance step: it reaches a verdict after reading 19.4% of the score table with no wrong verdict, while a three-task minibatch gate on the same records accepts a non-qualifying candidate 57.8% of the time. [3] All three ship something runnable, and I reran what could be run locally.

| | What is being improved | Who accepts it | Is the progress real |
| --- | --- | --- | --- |
| Is Evolution Worth Its Tokens? (arXiv:2611.40326, Nov 30) | Not the model, but how one token budget is spent: fresh programs, archive evolution or repeated refinement | Hidden test cases under each benchmark's official scoring; predictions filed before each batch | The refinement lead holds on ALE-Bench; against best-of-N it does not separate on CO-Bench or new contests |
| How Good Are Coding Agents at AAD? (arXiv:2611.36339, Nov 26) | A coding agent picks where to edit a whole solver | Frozen programs rerun on unseen larger instances | Real mechanism changes on PFSP; on TSP the big gain is mostly a parameter |
| BranchCert (arXiv:2611.41181, Nov 30) | Not the search, but how a round decides to keep a candidate | Anytime-valid confidence sequences, judged against the complete score table | The savings are real; it only answers "better on these tasks?", not whether the tasks have shortcuts |

If you run program search in the AlphaEvolve or OpenEvolve style, four things from this week are usable right away:

1. Count the budget in tokens, including calls that do not write a program. Look at how many tokens each tested program costs, then at how much score each program buys.
2. Run a cheap control first: refinement that starts from the problem statement and carries only the best program and the latest failed attempt. If it does not lose, the archive has not paid for itself.
3. Before reporting a gain on a mature solver, tune its key parameters as a control, and read what the code actually changed.
4. Do not decide keep-or-discard on a three-task minibatch. Use a test that shares the parent's row, reads tasks in a random order and can stop at any time.

The [self-evolving agents survey](/blog/self-evolving-agents-survey-2026/) on this site has a section on why archives plus search beat hill climbing, based on DGM and AlphaEvolve results on executable benchmarks. This week's evidence adds a condition to that claim: the comparison has to be priced in tokens. The previous two issues were about unreliable acceptance ([issue 1](/blog/agent-evolution-resolution-hypothesis-elite/), [issue 2](/blog/self-evolving-skills-stall-sealed-judge/)). This one is about what search itself is worth, and how much acceptance can save.

## One token budget, three ways to spend it

Everyone knows the program search loop. A model writes a program, runs it on public cases, gets a score and error messages, and edits. FunSearch, AlphaEvolve, OpenEvolve and ShinkaEvolve wrap that loop in a program archive: whenever the model is asked for an edit, the prompt carries the parent program plus a few "inspiration" programs from the archive.

The trouble is that these systems report budgets in different units: generations, hours, dollars. None of the systems the authors compare reports tokens. [1] So the paper keeps a ledger, one per problem, that records the input, output and reasoning tokens of every call, including calls that never produce a program, such as writing notes or checking novelty. Each program is stamped with the tokens spent when it returned. One run can then be read at any smaller budget, and one key quantity falls out: the token price of a tested program, the budget divided by the number of programs tested within it.

[![Figure 1 of the paper: (a) two ways to spend one token budget; best-of-N tests many programs but never edits one, while archive evolution makes every program wide through large prompts and auxiliary calls; (b) FlashEvolve uses short restartable refinement, reuses the best program, stops when stuck and switches strategy on failure](/assets/evolution-vs-refinement-token-budget/flashevolve-fig1-two-ways.webp)](https://arxiv.org/abs/2611.40326)

*Figure 1 of the paper. Each cell is a tested program; its width is the tokens spent writing it.*

The figure makes the difference obvious. Best-of-N writes a fresh program on every call and tests 96 of them in 600k tokens, none of them ever edited. Archive evolution sends the parent and the inspiration programs with every prompt; in the authors' port of ShinkaEvolve under its default configuration, inspiration programs fill almost half of each prompt, and 600k tokens test only 27 programs. [1] The paper's own probe is called FlashEvolve. Each prompt carries at most two programs, the current best and the latest failed attempt, plus per-case status and errors on the public cases. There is no archive. Later attempts start from the best program and stop after two rounds without progress; if an attempt from the best program fails to set a new high, the next one restarts and is asked for a different algorithm. These rules read only public results and need no extra model calls.

To get a feel for how expensive an archive is, look at OpenEvolve's own prompt. I installed OpenEvolve v0.4.1 and used its default configuration and `PromptSampler` to assemble one prompt, with the archive filled by the seven real PFSP solvers published with Agentic-AAD. No model was called. The default configuration includes 3 top programs, 2 diverse programs and inspiration programs; in the prompt it assembled, all 7 code bodies, the parent included, appear in full.

[![Terminal output: OpenEvolve v0.4.1 defaults num_top_programs 3 and num_diverse_programs 2; the parent is 5,957 tokens; the default prompt is 17,278 tokens versus 6,377 without archive programs, so the archive takes 63.1% of the prompt; all 7 program bodies appear verbatim](/assets/evolution-vs-refinement-token-budget/openevolve-prompt-price.webp)](https://github.com/algorithmicsuperintelligence/openevolve/tree/v0.4.1)

*One prompt assembled with OpenEvolve v0.4.1 defaults; tokens estimated with tiktoken o200k.*

One prompt is 17,278 tokens, 63.1% of it archive. [4] The share depends on program length and configuration; the paper measured "almost half" on its ShinkaEvolve port. Whatever the exact figure, every program in the archive is paid for again on every call.

## Results: more editing won, more sampling did not

The preregistered fourth batch uses Claude Sonnet 4.6, 600k tokens per problem, ALE-Bench's 5 official public cases and its official scoring, with 3 runs per search method. FlashEvolve beats the ShinkaEvolve port by 140 points (27 wins of 40, Holm-corrected p = 0.002) and best-of-N by 116 (29 wins, p = 0.014). Independent refinement, where each attempt starts from the problem statement alone, does even better: 158 and 133 points above the two. The fifth batch adds a port of OpenEvolve v0.4.1, which tests 26 programs per problem and lands about 200 points below the two refinement searches, losing on 35 to 36 of the 40 problems. [1]

[![Table 1 of the paper: in the preregistered fourth batch, best-of-N 1426, the ShinkaEvolve port 1402, sequential refinement 1458, AIDE 1429, independent refinement 1560 and FlashEvolve 1542; in the fifth batch the OpenEvolve port scores 1411 against FlashEvolve's 1605 (author scoring)](/assets/evolution-vs-refinement-token-budget/flashevolve-table1.webp)](https://arxiv.org/abs/2611.40326)

*Table 1 of the paper. The Prog. column is the number of programs tested per problem.*

<figure class="not-prose my-6">@@SVG_BUDGET_EN@@</figure>

*Programs tested and score from the fourth batch of Table 1, plotted together.*

Put program count and score on one chart and the pattern is plain. Best-of-N, which tests the most, is not at the top. The archive port, which tests the fewest, is not at the top either. The top cluster is all refinement. The paper's explanation comes in two halves. One is price: in the third batch the port spent 480k tokens to test its first 20 programs, FlashEvolve 298k. The other is yield: given double the budget, 1.2M tokens, the port tested 47 programs, more than the 39 FlashEvolve tested within 600k, and still finished 108 points lower. [1] The archive does not only make programs expensive. Each program also brings less progress.

The ablations are more interesting. None of the rules FlashEvolve adds on top of independent refinement separates on its own. Starting from the best program leads by only 41 points, inside what five runs can resolve. Patience and restart rules are the same. Notes are adopted by the next attempt 39% to 54% of the time, and removing them does not lower the score. What matters is refinement itself. The wording of feedback does matter: when the prompt carries only the count of valid cases and the total score, without per-case status and errors, the rate at which a partially failing program is repaired to all-valid in one round drops from 52% to 36%, although final scores at 600k do not separate. [1]

The authors are blunt about limitations. The three that matter most:

- The lead over best-of-N is significant only on ALE-Bench. On 36 CO-Bench problems it is 4.6 points, on 10 contests held after the model's knowledge cutoff 2.3 points, and neither separates; with GPT-5.2 or Gemini 3 Flash it does not separate on any single model. It becomes significant only when the 84 problems of all three suites are pooled, at 0.65 within-problem standard deviations.
- Under official rules with 5 cases, the lead comes mostly from the 10 problems used during development: 260 points there, 67 on the other 30 (p = 0.17).
- Archive evolution is the authors' own port. ShinkaEvolve is v0.0.7 at its default configuration, and doubling the budget still adds 54 points. ShinkaEvolve shipped v0.0.8 on November 13. The repository named in the paper, `WujiangXu/flashevolve`, cannot be opened right now, so I could not run FlashEvolve itself.

So the accurate claim is this: when tokens are priced and search starts cold from the problem statement, archive evolution has not shown it is worth the price, and repeated refinement does at least as well. That does not refute AlphaEvolve's matrix multiplication results, which used far larger budgets and different starting points.

## Switching to coding agents that choose where to edit

The second paper asks a different question. It gives the agent no fixed evolutionary procedure and does not say which function to edit. It hands a solver codebase that people refined for years to a general coding agent and asks what it can do. The SUSTech team picked five combinatorial optimization problems: permutation flow shop scheduling (PFSP), the traveling salesman problem (TSP) on 20,000 to 47,000 cities, and three ROADEF/EURO industrial challenges from 2018, 2020 and 2022. The agents are Codex (GPT-6-Astra), Kimi-code (KIMI-K3), Zcode (GLM-5.3) and DeepSeek Harness (DeepSeek-V4-Flash). The controls are the fixed-procedure ReEvo and OpenEvolve, plus the human-written reference solvers. [2]

[![Figure 1 of the paper: a unified framework in which agents develop in an isolated workspace with only training instances and a checker, and frozen programs are tested independently on held-out larger instances; improving an existing algorithm and developing from scratch differ only in whether initial code is provided](/assets/evolution-vs-refinement-token-budget/aad-fig1-framework.webp)](https://arxiv.org/abs/2611.36339)

*Figure 1 of the paper. Development and testing are fully separated; agents never see held-out instances.*

Acceptance here is clean. The agent gets the statement, training instances and a checker. Once its program is frozen, it is rerun on larger held-out instances under a fixed time budget. PFSP has 180 instances with 300 to 800 jobs, each run 10 times; TSP has 21 instances above 20,000 cities, each run 10 times for an hour. [2]

On PFSP, the four agents bring the human-written iterated greedy (IG) solver from a mean gap of 2.05% down to between 0.45% and 1.08%. With the same DeepSeek model, OpenEvolve reaches 0.91%, better than DeepSeek Harness at 1.08%. The three solvers written from scratch go further, with held-out mean gaps from −0.46% to −0.22%, better than the benchmark's upper bounds. The paper reads the code: GPT added adaptive destruction with late acceptance, and GLM changed neighborhood evaluation, intensification, perturbation and the acceptance criterion together. These are real mechanism changes. [2]

TSP is another story. The human-written GA-EAX uses a default population of 300 and has a held-out mean gap of 2.24%. All four agents bring it down to 0.014% to 0.073%, which looks like two orders of magnitude. But the authors added a control: change only the population from 300 to 100 and touch no code. The gap is 0.014315%, slightly lower than the best agent, Kimi-code, at 0.014367%. [2]

[![Table 6 of the paper: on 21 held-out TSP instances, EAX with population 300 has a mean gap of 2.240530% and with population 100 0.014315%; OpenEvolve 0.041151%; Kimi-code 0.014367%, DeepSeek Harness 0.020342%, Zcode 0.051087%, Codex 0.073410%](/assets/evolution-vs-refinement-token-budget/aad-table6-eax-population.webp)](https://arxiv.org/abs/2611.36339)

*Table 6 of the paper. The second row is the human control that changes only the population.*

Why the control ties becomes clear in the code. The repository's runner, `problems/tsp/runtime/run_eax.py`, sets the population for each agent's program. Kimi starts at 100 above 14,000 cities and raises it after each restart according to the remaining time, up to 300. DeepSeek and GPT use 100. Only GLM keeps 300, but it stops initialization once a tenth of the budget is gone and shrinks the population to the number already built (at least 40). Ignoring whitespace, the four agents add only 20 to 202 lines to the EAX source, concentrated in the entropy exponent of crossover scoring, stage switching and restart limits. All four keep the core EAX crossover mechanism. [2][5]

@@TSP_PARAGRAPH@@

I also reran a scaled-down version of the held-out PFSP experiment locally: the 10 held-out instances with 300 jobs and 20 machines, the first seed in the manifest for each, and the paper's 0.06·n·m seconds, which is 360 seconds per run, with 7 programs in parallel.

@@PFSP_PARAGRAPH@@

## Acceptance has a bill too: BranchCert

The first two papers price the search. The loop has another bill: every round, candidate programs and the current program (the parent) have to be scored on a batch of tasks before deciding what to keep. Full evaluation is the safest and the most expensive. Minibatch evaluation is cheap and easily wrong. GEPA's default compares parent and candidate on a minibatch of 3 tasks and accepts a candidate only if it is strictly better.

BranchCert reads only part of the score table, but makes the verdict valid whenever it stops. It does three things. First, all candidates and the parent read tasks in one shared random order, so the parent's row is paid for once and the tasks read form a uniform random sample. Second, it puts confidence sequences for sampling without replacement on each candidate's paired difference with the parent, and stops as soon as an interval can decide. There are only three verdicts: accept a candidate, none better, or budget exhausted undecided. Third, the stronger variant Σ+H uses scores already paid for in earlier rounds to predict, before the round starts, each candidate's difference on each task, and bets only on the residual. The prediction is fixed in advance, so the guarantee holds however good it is; a good prediction just means fewer reads. [3]

On 6 chains in which Qwen3.5-9B rewrites its own system prompt, Σ+H decides every round after reading 19.4% of the score table on average, with no wrong verdict. The exact certificate, which bounds unread scores only by their extremes, reads 39.9%. The authors replay GEPA's rule with an added control minibatch: the three-task minibatch gate wrongly accepts in 57.8% of 384 runs, and growing the minibatch to 10 or 30 tasks raises wrong accepts to 78.6% and 77.1%. GEPA's full pipeline never wrongly accepts, but in 40 of the 56 runs that should have accepted it says "none better", because the qualifying candidate was already filtered out by a minibatch. [3]

<figure class="not-prose my-6">@@SVG_GATES_EN@@</figure>

*On the same records, how much each acceptance gate read and how often it was wrong.*

In loops that actually run, the difference compounds. At the same budget of 108,000 score cells, the Σ+H loop reaches 92.4% on the MATH test set. The full-evaluation loop can only afford 4 rounds and reaches 86.5%. The three-task minibatch loop accepts 22 candidates, 18 of them non-qualifying, and ends below its initial prompt. Arranged by date into a "loop", 135 SWE-bench Verified submissions show the minibatch gate accepting a non-qualifying agent 26.4% of the time, while the certificates never return a wrong verdict in 8,704 runs. [3]

The code and records are public and run on a CPU. I reran the reproduction scripts locally: all 18 groups of paper numbers match, and the physical re-execution records of both complete score tables match too. Replaying GEPA's rules reproduces all 1,920 recorded runs, in under a second. [3]

[![Terminal output: in BranchCert's quickstart all three certificates accept candidate b, with Σ reading 1172 of 4000 cells, Σ+H 984 and the exact certificate 2502; the reproduction script matches all 18 groups and both physical re-executions; in the minibatch gate replay Σ+H reads 19.4% and is 100% correct, the three-task gate reads 0.24% and wrongly accepts 57.8%, the GEPA pipeline reads 18.0% and wrongly says none better 10.4%; all 1920 recorded runs match](/assets/evolution-vs-refinement-token-budget/branchcert-replay.webp)](https://github.com/ZenAlexa/pay-once-certify-every-round)

*BranchCert's public code, reproduced and replayed locally.*

Its limits need stating too. The certificate answers only whether a candidate beats the parent by the required margin on this pool of tasks. Last issue we put SealedLoop's gate on the skill ledger, and it still waved through the LiveMath shortcut. BranchCert is no different: if the task pool has a shortcut, it will certify the shortcut very efficiently.

## Other evidence from the same week

Dozens of papers this week put "recursive self-improvement" or "self-evolving" in the title or abstract, many of them robotics, video or 3D work applying the same loop. The ones below bear directly on this issue's two bills.

- **RSI-Atlas** (arXiv:2611.38294, Nov 27). From 7,317 papers it extracts 1,236 citation chains in which a later paper cites an earlier one and names its limitation, turns a link of the chain into a task, and keeps the later paper as the hidden reference. In a 20-task pilot, Codex with GPT-6-Astra beat the starting point on 12 tasks and Claude Code with Opus 5 on 10. On cost-reduction tasks, 16 of 18 submissions succeeded; on tasks asking for better results, only 8 of 18 comparable submissions did. When the reference was more than 10% better than the start, 7 of 8 succeeded; when the later paper was less than 4% better, none of 6 did. On the two chains where agents ran their own ablations, 3 of 12 improvements came with an ablation that contradicted the proposed mechanism. [6] It is the same lesson as the TSP table: the metric rose, and the explanation may still be wrong.
- **TAME** (arXiv:2611.40416, Nov 30, Tulane). It unifies the acceptance rules of self-improvement loops into four parts: per-category tolerance, a reference anchor, a mean-score margin and the evaluation data. The common "compare against the current version" anchor lets small losses accumulate. In a prompt-editing loop on Reasoning Gym without an anchor, 13 of 30 runs let one category fall outside tolerance at some deployed version while the mean kept rising, invisible if you only check the final version. With the starting point or the best-so-far as anchor, none of 30 did. [7]
- **Why self-evolving memory stops improving** (arXiv:2611.39847, Nov 29, CASIA). Item-level checks on three conversational memory benchmarks show that re-evaluating the same unchanged system changes the set of failed items, and at least half of accepted single-step gains fall inside that noise. Edits fix the target items and break others, and after a few rounds the number of fixes falls to the level of answer flips without any edit. With verified feedback, repair rounds and paired acceptance, held-out accuracy rises 3 to 5 points with much less run-to-run variance. [8]
- **Self-Regression-Test** (arXiv:2611.36802, Nov 27). Each skill gets a versioned regression suite whose outcome, trajectory and counterexample predicates are synthesized from past trajectories. A skill edit must pass the suite first, or it is repaired or rolled back. Across four evolution operators and three benchmarks, retention accuracy is 8.3 to 11.4 points higher, adaptation costs 0.8 to 1.5 points, and the overhead is about 14%. [9]
- **FantasticML** (arXiv:2612.03329, Dec 2). 48 frontier ML tasks vetted with domain experts, each with competing methods first reproduced to the current best. Frontier models beat the best human method on almost every task, but expert reviewers judged most methods broad rather than deep: they combine existing tricks without diagnosing why current methods fail. [10]

## Open questions from last issue

The SealedLoop repository is still at `ce76572`, with training scripts still "coming soon". The Which Failure repository added a citation file on November 30 and translated its Chinese comments into English (HEAD `7088cf4`), and arXiv posted v2 on December 2; I saw no new method using its ledger as a baseline this week. The Resolution Hypothesis project page still has no code, and ELITE is still v1. TransHarness posted v2 on November 28, mostly citation formatting. The repeat count we asked about last time was already in the v1 appendix: three independent runs on DeepSWE v1.1, gains from 0.0 to 6.2 percentage points, with a 95% interval on the gain of [−2.4, 8.8], which crosses zero. [11] SkillOpt-Lite's main branch is still `4cb4eee`. OpenEvolve's latest release is still v0.4.1, and GEPA's is still v0.1.4.

## My take

The survey on this site says archives plus search beat hill climbing. I would now add a qualifier: when tokens are priced, search starts cold, and the budget is in the hundreds of thousands of tokens, there is no evidence the archive is worth its price. The archive's benefit is diversity; its cost is that every prompt gets more expensive. When the model is already good at reading an error and fixing one spot, the price eats what diversity buys. AlphaEvolve's setting of weeks, thousands of generations and strong starting programs is another regime, and this week's evidence does not reach it.

The second paper is a reminder of something else: break the source of a gain apart. On TSP, two orders of magnitude of progress turned out to be one parameter. That is not the evaluation shortcut of the previous two issues. The evaluation was not gamed, and the gain holds on held-out instances. It just was not a mechanism the agent designed. RSI-Atlas's 3 of 12 says the same thing. From now on, when I read that "AI improved some solver", I will look for three things first: a tuned human control, which lines the code changed, and whether ablations support the stated explanation.

BranchCert is the most directly usable of the three. If your loop uses a GEPA-style minibatch gate, you can swap in a certificate that shares the parent row and reads in random order. On the authors' six chains, it reached the same verdicts as full evaluation from about a fifth of the score table. It does not fix the evaluation itself, but it turns "wrong verdicts" from a large, ignored error into an upper bound you can write down.

Next week I will keep tracking: whether FlashEvolve's code appears; whether anyone reruns AlphaEvolve-style long-budget search under token pricing; whether BranchCert lands in open-source GEPA or OpenEvolve; the SealedLoop training scripts; and code for the Resolution Hypothesis and ELITE.

@@FOOTNOTES@@

## Sources

1. Xu et al., *Is Evolution Worth Its Tokens? A Token-Fair Study of LLM Program Search*, arXiv:2611.40326, 2026-11-30: <https://arxiv.org/abs/2611.40326>; code address given in the paper: <https://github.com/WujiangXu/flashevolve> (not reachable as of 2026-12-04)
2. Lv, Zhang, Liu, Tang, *How Good Are Coding Agents at Automatic Algorithm Design?*, arXiv:2611.36339, 2026-11-26 (UTC): <https://arxiv.org/abs/2611.36339>; code and frozen solvers: <https://github.com/Antoniano1963/Agentic-AAD> (commit `3174b58`); data: <https://huggingface.co/datasets/Antoniano1963G/AAD-Finaltest>
3. Wang et al., *Pay Once, Certify Every Round: Anytime-Valid Verdicts for Self-Improving Programs* (BranchCert), arXiv:2611.41181, 2026-11-30: <https://arxiv.org/abs/2611.41181>; code and records: <https://github.com/ZenAlexa/pay-once-certify-every-round> (commit `2638146`)
4. OpenEvolve v0.4.1: <https://github.com/algorithmicsuperintelligence/openevolve/tree/v0.4.1>; default configuration `configs/default_config.yaml`
5. Agentic-AAD repository, `problems/tsp/runtime/run_eax.py` and `solvers/tsp/improve/*/source/`: <https://github.com/Antoniano1963/Agentic-AAD>
6. Xiao et al., *RSI-Atlas: From Paper Chains to Verified Research Steps*, arXiv:2611.38294, 2026-11-27: <https://arxiv.org/abs/2611.38294>
7. Hamm, Zhang, *TAME: A Unified Acceptance Model for Self-Improvement Loops with Statistical Guarantees*, arXiv:2611.40416, 2026-11-30: <https://arxiv.org/abs/2611.40416>
8. Fang et al., *Where Self-Evolving Memory Systems Lose Their Gains: Failure Modes of the Evolution Loop*, arXiv:2611.39847, 2026-11-29: <https://arxiv.org/abs/2611.39847>
9. Yi et al., *Self-Regression-Test: Persistent Behavioral Contracts for Skill-Evolving Agents*, arXiv:2611.36802, 2026-11-27: <https://arxiv.org/abs/2611.36802>
10. Lyu et al., *Fantastic ML Discoveries and Where to Find Them: Expert-Verified Evaluation of Agents at the Frontier of ML Research*, arXiv:2612.03329, 2026-12-02: <https://arxiv.org/abs/2612.03329>
11. Xia et al., *TransHarness: From Benchmark Overfitting to Transferable Harness Evolution*, arXiv:2611.33757v2, 2026-11-28: <https://arxiv.org/abs/2611.33757>
12. On this site: [Self-evolving agents survey](/blog/self-evolving-agents-survey-2026/), [Recursive self-improvement survey](/blog/rsi-recursive-self-improvement-survey-2026/), [Issue 2: where self-evolving skills stall](/blog/self-evolving-skills-stall-sealed-judge/), [SAGE statistical acceptance gate](/blog/sage-statistical-acceptance-gate-self-evolving-skills/)

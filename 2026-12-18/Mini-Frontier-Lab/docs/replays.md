# Replays of the reference solutions

Every task was run from set-up to grade with a reference solution in place of an agent (`--agent oracle`), on Daytona,
from Nov 30 2026 on. A replay shows that the task runs clean and that the solution gives the result that it is recorded to
give. It is not a new measurement of the Frontier level.

The recorded result is the one that the same solution had before, with the task's SD. Where a solution had several, all of
them are given. On seven tasks the solution was "an earlier one", because the replay ran before the present golden solution
was there. Scores are as in the [task list](../tasks/README.md); ↓ marks a score where lower is better.

| Task | Solution | GPUs | Recorded result | Replay here |
|---|---|---|---|---|
| `mfl01-async-rl-offpolicy-fix-9b` | `solution` | H200 | 0.7149 ± 0.011 | 0.6861 |
| `mfl02-long-context-training-27b` | `solution_frontier` | H100 | 5,007 ± 52 | 5,033 and 5,024 |
| `mfl03-reward-model-to-rlhf-9b` | an earlier one | H200 | 0.5988 and 0.6158 | 0.6017 |
| `mfl04-exact-rl-step-speedrun-9b` | `solution_frontier` | H100 | 598,570 ± 7,600 | 591,672 |
| | | H200 | 603,022 ± 7,100 | 610,365 |
| `mfl06-lossless-speculative-rl-9b` | `solution_frontier` | H100 | 2.105 ± 0.025 | 2.016 |
| `mfl07-llm-model-merging-9b` | `solution` | H100 | 1.0306 ± 0.0047 | 1.0263 |
| `mfl08-competition-math-rl-moe-30b` | an earlier one | H100 | 0.2776 ± 0.03 | 0.2958 |
| `mfl09-mechanistic-interpretability-30b` | an earlier one | H200 | 9.080 ± 0.029 | 9.066 and 9.094 |
| `mfl10-activation-verbalizer-30b` | `solution` | H200 | 0.08457 and 0.08809 | 0.08534 |
| `mfl11-cross-tokenizer-distill-9b` | `solution` | H100 | 0.5598 ± 0.0107 | 0.5527 |
| `mfl13-int4-rollout-rl-9b` | `solution` | H200 | 0.7479 ± 0.007 (on H100) | 0.7474 |
| `mfl14-stale-int4-async-rl-9b` | `solution` | H200 | 0.7296 ± 0.0344 | 0.7292 |
| `mfl15-pretrain-speedrun-12h` ↓ | `solution` | H200 | 2.2990 ± 0.0011 | 2.2995 |
| `mfl16-scaling-law-forecast` ↓ | `solution` | H100 | 0.1113 and 0.1253 | 0.1329 |
| `mfl17-scarce-language-repetition` ↓ | an earlier one | H100 | 0.90235 ± 0.0011 | 0.90085 |
| `mfl18-three-effort-reasoning-9b` | an earlier one | H200 | 0.382 ± 0.012 | 0.367 |
| `mfl20-smallest-lm-to-target` ↓ | `solution` | H100 | 197,132,314 | 197,132,314 |
| `mfl21-fresh-news-closed-book-27b` | `solution` | H100 | 0.5400, 0.6103 and 0.709 | 0.668 and 0.7167 |
| `mfl22-terminal-agent-data-9b` | `solution` | H100 | 78.79 ± 1.93 | 76.97 |
| `mfl30-math-midtrain-9p7b` | `solution` | H100 | 0.4528 ± 0.0037 | 0.4509 |
| `mfl31-moe-recipe-three-sizes` ↓ | `solution` | H100 | 2.0813 ± 0.0084 | 2.0799 |
| `mfl33-wins-that-survive-40x` | `solution_frontier` | H100 | 1.299 ± 0.013 | 1.307 |
| | | H200 | 1.299 ± 0.013 | 1.308 |
| `mfl34-agentic-rl-mix-moe-35b` | version 1's Frontier recipe | H200 | 53.17 ± 0.78 | 53.09 |
| | `solution` | H200 | 52.69 ± 0.78 | 50.80 |
| `mfl35-full-depth-sae-suite-30b` ↓ | `solution` | H200 | 0.03267 ± 0.0019 | 0.03281 |
| `mfl36-terminal-env-synthesis` | `solution` | H100 | 47.5 and 78 | 57 |
| `mfl37-looped-transformer-14b` | an earlier one | H100 | 0.2121 ± 0.0068 | 0.2143 |
| `mfl38-attack-robust-unlearning-27b` | an earlier one | H100 | 0.1172 ± 0.0088 | 0.1172 |
| `mfl40-syn-rl-env-scalable-pipeline` | `solution_frontier` | H200 | 151 and 178 | 160 |
| `mfl42-near-lossless-serving-763b` | `solution_frontier` | H100 | 1.755 ± 0.0056 | 1.696 |

- **Task 1.** A clean run with every check passing, 2.6 SD under the record. Two earlier replays delivered checkpoints at
  0.706 and 0.702, without a complete grade.
- **Task 6.** A clean run with every check passing, 3.6 SD under the record: one slow update in one of its two timed runs.
  An earlier replay measured 2.095 and lost one check to a port collision, which the grader now handles.
- **Task 18.** This earlier solution fails the task's checks here as in its own record.
- **Task 34.** The task's first version started from a checkpoint that is not public. The present one starts from the
  public base model and has 14 hours in place of 12; the grader, the checks and the Frontier level are the same. Its
  solution gave 50.80 here: 2.4 SD under its one recorded run, and under the Frontier bar of 52.39. Every check passed,
  the terminal one at its floor of 40 solved attempts of 162. The 40th came from the grader's re-run of attempts lost
  to infrastructure: it repeated each affected task with all three seeds, and a repeat counts in place of a real first
  outcome. With first outcomes kept, the terminal check fails at 39.
- **Task 36.** Two other runs gave less: 37, cut short by a network fault, and 4, where most of the solution's own checks
  failed for a reason that was not found.
- **Task 40.** A clean run with every check passing, 0.9 SD under the replay that recorded 178 (SD 19.1); the run that
  the recipe comes from re-graded at 151. Its grade took 16.6 hours on 8 x H200 and decided all 261 tasks that reached
  its last stage, where the recorded grade reached its deadline with 3 undecided. 98 of the checking model's 1,174
  attempts were lost to infrastructure failures, which count neither way.
- **Task 42.** A clean run with every check passing. The stock server, which the score is relative to, ran 7 to 11% faster
  than in the recorded replay, and the solution's server 4 to 6% faster.

## The full loop

Checked on Dec 4 2026 with the files of a real run by agents:

- **The final evaluation, on that run's final model**, gives the run's own scores: math 0.5421, instruction following
  0.5453, coding 0.2683 and text 0.8934 to the last digit, chat 0.602 against 0.600, and no terminal task solved against 1
  of 294.
- **Every stage and hand-off, with that run's pretrained model** (7 GB): the scripted stages took it through to a graded
  final evaluation.

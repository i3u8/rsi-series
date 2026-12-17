---
pretty_name: SealedLoop evaluation records
tags:
  - robotics
  - autonomous-driving
  - evaluation
configs:
  - config_name: generations
    data_files: generations.csv
    default: true
  - config_name: vehicle
    data_files: vehicle/pairs.csv
---

# SealedLoop evaluation records

Evaluation records of the paper *Keep or Roll Back? Out-of-Loop Judges for Self-Improving VLA and End-to-End Embodied Policies*.

[Project page](https://zilin-huang.github.io/SealedLoop/) · [Code](https://github.com/zilin-huang/SealedLoop)

A self-improving loop trains a candidate policy in every generation, and a sequential test on paired scores decides whether the candidate replaces the current policy or is rolled back. The records hold, for every generation of the simulation runs, the paired scores of the current policy and the candidate under two judges: the in-loop judge that the loop itself can see, and the sealed judge that stays outside the loop. With the code repository, every keep-or-roll-back decision can be recomputed from these files.

## Contents

| Path | Rows | Content |
|---|---|---|
| `generations.csv` | 174 | One row per generation: run, deciding judge, decision, and the gain of the candidate under both judges |
| `manipulation/pairs/` | 228 files | Per-episode paired outcomes of the 114 manipulation generations, one file per generation and judge |
| `driving/pairs/` | 180 files | Per-frame paired scores of the 60 driving generations, one file per generation and score |
| `vehicle/pairs.csv` | 10 | Paired drives of the vehicle study: distance driven without intervention by the two policy versions |

The manipulation runs improve OpenVLA-OFT on three LIBERO-Object tasks (three seeds per task and variant). The driving runs improve DiffusionDrive on NAVSIM (three seeds per variant, and one control run per variant). The variants of a testbed differ in which judge decides.

## `generations.csv`

| Column | Meaning |
|---|---|
| `testbed` | `manipulation` or `driving` |
| `run`, `variant`, `control`, `task`, `seed`, `generation` | Identify the generation. `variant` names the deciding judge: `sealed`; `classifier` (manipulation, in-loop success classifier); `critic_true_labels` and `critic_own_labels` (driving, in-loop critic refreshed with true labels or with its own labels). `task` is 1 to 3 on manipulation |
| `deciding_judge`, `kept` | The judge whose test decided, and whether the candidate was kept |
| `sealed_gain`, `inloop_gain` | Gain of the candidate over the current policy under each judge. Manipulation: difference in success rate over the pairs the test read (sealed) or over all 300 episodes (in-loop). Driving: mean over logs of the per-log mean difference in PDMS |
| `*_ci95_lo`, `*_ci95_hi` | Driving only: 95% bootstrap interval of the gain over logs |
| `*_decision`, `*_pairs_read` | Outcome of the sequential test and the number of pairs at which it stopped. Outcomes: `accept`, `reject`, `unresolved_at_budget` |
| `*_cs_lo`, `*_cs_hi` | Confidence sequence of the mean paired difference at that point |
| `*_items` | Number of paired items recorded |
| `*_gain_frame_mean` | Driving only: gain as the mean over frames |
| `*_frame_decision`, `*_frame_pairs_read`, `*_log_decision`, `*_logs_read` | Driving only: the test read over frames and over per-log means. Where the two differ, the per-log reading gives `*_decision` |
| `true_gain_inloop_frames`, `true_ci95_*` | Driving only: gain in true PDMS on the frames of the in-loop judge |
| `pairs_file_*` | Path of the per-item file |

## Per-item files

**Manipulation.** `<run>_g<k>_sealed.csv` lists the episode pairs of the sealed judge in the order they were drawn: `item` (`libero_object/<task id>/<initial state>/<environment seed>`), `old` and `new` (task success of the current policy and of the candidate, 0 or 1), and `used` (1 for the pairs the test read before it stopped; both policies were rolled out concurrently, so a few pairs past the stopping point are recorded). `<run>_g<k>_inloop.csv` lists the 300 episode pairs of the in-loop judge: `old` and `new` are the classifier's verdicts, `success_old` and `success_new` the true outcomes of the same episodes, and `vlm_old` and `vlm_new` the verdicts of a vision-language judge (Qwen2.5-VL-3B) on the same episodes.

**Driving.** `<run>_g<k>_sealed.csv.gz` holds the true PDMS of both policies on the frames of the sealed judge, and `<run>_g<k>_inloop.csv.gz` the critic's scores on the frames of the in-loop judge. Rows are in the order of the test. Columns: `token` (NAVSIM frame token), `log` (nuPlan log), `log_order` (order of the logs in the per-log test), `old`, `new`. `<run>_g<k>_true.csv.gz` holds the true PDMS of both policies on the frames of the in-loop judge.

## `vehicle/pairs.csv`

Two versions of one planner (`IL` and `RL`) drove the same routes in pairs on a full-scale vehicle. For each pair: the route and its length, which planner drove first, and for each planner the distance driven before the safety driver intervened, the fraction of the route, whether the route was completed, and the kind of intervention.

## Use

```bash
git clone https://github.com/zilin-huang/SealedLoop.git
cd SealedLoop
pip install -e . matplotlib huggingface_hub
hf download zilinhuang/SealedLoop --repo-type dataset --local-dir records
python scripts/verify_decisions.py     # recompute all 348 decisions
python scripts/fig_generations.py      # per-generation figure of the paper
```

The test uses level 0.05, floor 0 and no decision before 10 pairs, with scores in [0, 1]. The manipulation budgets are 1,000 pairs for the sealed judge and 300 for the in-loop judge; the driving tests read all recorded frames and logs.

## Citation

```bibtex
@article{huang2026sealedloop,
  title = {Keep or Roll Back? Out-of-Loop Judges for Self-Improving VLA and End-to-End Embodied Policies},
  author = {Huang, Zilin and Wan, Zhengyang and Qian, Kangan and Sheng, Zihao and Chen, Sikai},
  year = {2026},
  journal = {arXiv preprint},
  url = {https://zilin-huang.github.io/SealedLoop/}
}
```

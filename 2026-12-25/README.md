# rsi-winners-curse-repro

Independent CPU reproduction for RSI Frontier issue 6 (2026-12-25) on redreamality.com:
"When RSI moves from benchmarks to internal agent fleets".

Paper under test: Erfan Darzi and Buse Demir, *The Winner's Curse in Recursive Self-Improvement*,
arXiv:2612.35155 (2026-12-21). The paper released no official code, and the METR / Anthropic
internal agent trajectories discussed in the same issue are not public. This repository is an
independent re-implementation written from the paper's definitions. It does not reproduce the
paper's HumanEval+ / Polyglot runs with Claude Sonnet 4 or GPT-4o, which would need API calls.

RSI-Kernel (arXiv:2612.33075) also released no code and needs a dedicated AI accelerator, so its
kernel experiments are not rerun here.

## What the script checks

`verify_winners_curse.py` implements four acceptance rules exactly as defined in Section 3 of the paper:

| Rule | Selection | Confirmation statistic | Commit condition (margin tau) |
| --- | --- | --- | --- |
| Pooled Greedy | winner on the pooled batch | pooled gain of the winner | S >= tau |
| Single-Split Holdout | winner on half A | that winner's gain on half B | S >= tau |
| Double-CF Argmax | winner on each half, scored on the opposite half | average of the two swapped scores | average >= tau and both scores >= 0; commit the half-winner with the higher score |
| Double-CF Consensus | same | same | both halves pick the same candidate and average >= tau |

Three experiments, all with seed 20261225:

1. **Independent Gaussian score model** (paper Assumption 2, m = 64, sigma = 1).
   - Global null: compares the Monte Carlo confirmation bias of Pooled Greedy with the exact value
     sigma * c_K / sqrt(m), where c_K = E[max of K standard normals] is computed by numerical integration.
     Split and both Double-CF variants should be unbiased.
   - Mixed pool: true gains drawn from N(0, 0.03^2), tau = 1/m. Reports confirmation bias, confirmation MSE,
     MSE relative to Single-Split, keep-precision and commit rate.
2. **15-step self-evolution with binary pass/fail outcomes.** Each step draws K candidates: 25% genuine
   improvements N(+0.02, 0.01), 75% neutral or harmful N(-0.03, 0.015). Parent and candidate outcomes are
   independent Bernoulli draws on m = 64 validation tasks, tau = 1/m. Each rule steers its own trajectory.
   Reports held-out true solve-rate gain, harmful commit rate (share of commits whose true gain is negative),
   commits per run, abstention rate and pre-gate confirmation bias.
3. **Shared shortcut sensitivity.** 25% of candidates exploit an evaluation shortcut that raises their
   validation pass probability by 0.15 on both halves, while their true held-out gain is negative.
   This mirrors the evaluation shortcuts discussed in earlier issues of the series.

## Run

```bash
python3 -m pip install numpy
python3 verify_winners_curse.py | tee run_output.txt
```

Runtime is about 10-15 seconds on a laptop CPU. `results.json` holds the same numbers in machine-readable form.
`render_terminal.py` turns `run_output.txt` into the terminal images used in the article (needs Pillow).

## Files

- `verify_winners_curse.py`: experiment code
- `run_output.txt`: full output of the run reported in the article
- `results.json`: same results as JSON
- `render_terminal.py`: terminal screenshot renderer

## Reading the results

- Under the Gaussian null, Pooled Greedy's bias matches sigma * c_K / sqrt(m) to within Monte Carlo error,
  and grows with K. Split and Double-CF stay at zero.
- Double-CF has lower confirmation MSE than Single-Split for every K (ratio about 0.61 to 0.68), close to the
  paper's reported mean empirical ratio of 0.62.
- In the 15-step simulation the held-out ranking depends on K and on how rare genuine improvements are.
  Cross-fitting removes the bias of the confirmation score, but it does not guarantee the best held-out gain
  in every regime: at K = 16 Pooled Greedy ends slightly ahead on held-out gain in this toy setup.
- A shortcut shared by both validation halves fools every rule. Cross-fitting cancels random sampling noise,
  not a systematic bias that both halves see. Consensus loses less only because it abstains more often;
  among the edits it does commit, shortcuts still dominate.

## License

MIT

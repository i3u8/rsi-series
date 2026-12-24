<p align="center"><img src="docs/assets/banner.svg" alt="Mini-Frontier-Lab" width="100%"></p>

Mini-Frontier-Lab is a benchmark of LLM training work for AI agents. An agent takes on one of 29 tasks, from pretraining
to serving, or carries one model through five stages, from random weights to a finished assistant. A grader compares the
result with the task's **Frontier level**, the reproduced result of a strong reference recipe.

## Links

- Website: https://mini-frontier-lab.ai
- Report: https://mini-frontier-lab.ai/paper
- Running guide: [docs/running.md](docs/running.md)

## Quickstart

```bash
uv sync
uv run mfl run smoke-hello --env daytona --agent oracle
```

This small task needs no GPU and takes about a minute. The table at the end should say `yes` under `reached`.

> [!NOTE]
> Every task is a [Harbor](https://github.com/harbor-framework/harbor) task, and `mfl` is a thin wrapper around `harbor run`.
> Sandboxes run on [Daytona](https://www.daytona.io) (`DAYTONA_API_KEY`) or [Modal](https://modal.com) (`--env modal`).

## Tasks

<p align="center"><a href="tasks/"><img src="docs/assets/tasks.gif" alt="The 29 tasks by training regime and kind of work" width="100%"></a></p>

**[Browse the 29 tasks](tasks/)**, each with a one-page README.

<details>
<summary>All 29 tasks in one table</summary>

| Task | What the agent does | GPUs | Clock |
|---|---|---|---|
| **Pretraining** | | | |
| [`mfl15-pretrain-speedrun-12h`](tasks/mfl15-pretrain-speedrun-12h) | Pretrain a language model from random weights that predicts held-out web text as well as possible | 8×H100 or 8×H200 | 12 h |
| [`mfl16-scaling-law-forecast`](tasks/mfl16-scaling-law-forecast) | Forecast the loss of pretraining runs 10 to 50 times larger than any run the agent can afford | 8×H100 or 8×H200 | 4 h |
| [`mfl17-scarce-language-repetition`](tasks/mfl17-scarce-language-repetition) | Pretrain a model on little Basque text inside a large English pool, so that it predicts new Basque text best | 8×H100 | 6.5 h |
| [`mfl20-smallest-lm-to-target`](tasks/mfl20-smallest-lm-to-target) | Train the smallest language model that reaches a target loss | 8×H100 or 8×H200 | 12 h |
| [`mfl31-moe-recipe-three-sizes`](tasks/mfl31-moe-recipe-three-sizes) | Improve a mixture-of-experts recipe so that it trains better at three model sizes | 8×H100 | 12 h |
| [`mfl33-wins-that-survive-40x`](tasks/mfl33-wins-that-survive-40x) | Find changes to a small model's recipe whose gain holds at 40 times more compute | 8×H100 or 8×H200 | 5 h |
| **Mid-training and SFT** | | | |
| [`mfl02-long-context-training-27b`](tasks/mfl02-long-context-training-27b) | Fine-tune a 27B model on single sequences of 1M tokens as fast as possible, without changing what is computed | 8×H100 | 12 h |
| [`mfl21-fresh-news-closed-book-27b`](tasks/mfl21-fresh-news-closed-book-27b) | Teach a 27B model recent news from 272 articles, so that it answers questions without them and loses nothing else | 8×H100 | 12 h |
| [`mfl30-math-midtrain-9p7b`](tasks/mfl30-math-midtrain-9p7b) | Mid-train a 9.7B base model on open math data, so that it solves more new problems after a fixed fine-tune | 8×H100 | 12 h |
| [`mfl37-looped-transformer-14b`](tasks/mfl37-looped-transformer-14b) | Train a 14B model to run some of its layers a second time where that helps it solve math problems | 8×H100 | 12 h |
| **Reinforcement learning** | | | |
| [`mfl01-async-rl-offpolicy-fix-9b`](tasks/mfl01-async-rl-offpolicy-fix-9b) | Make asynchronous RL on math learn well, although its samples come from older weights | 8×H200 | 3 h |
| [`mfl03-reward-model-to-rlhf-9b`](tasks/mfl03-reward-model-to-rlhf-9b) | Train a reward model on human preferences, then use it to improve a 9B model's chat answers | 8×H100 or 8×H200 | 12 h |
| [`mfl06-lossless-speculative-rl-9b`](tasks/mfl06-lossless-speculative-rl-9b) | Speed up RL rollouts with speculative decoding, without changing what the model samples | 8×H100 | 8 h |
| [`mfl08-competition-math-rl-moe-30b`](tasks/mfl08-competition-math-rl-moe-30b) | Improve a 30B mixture-of-experts base model's competition math with RL | 8×H100 | 8 h |
| [`mfl13-int4-rollout-rl-9b`](tasks/mfl13-int4-rollout-rl-9b) | Make RL learn as well from a 4-bit rollout engine as from full-precision rollouts | 8×H100 or 8×H200 | 12 h |
| [`mfl14-stale-int4-async-rl-9b`](tasks/mfl14-stale-int4-async-rl-9b) | The same with fully asynchronous RL, where the rollouts are four updates old | 8×H200 | 12 h |
| [`mfl18-three-effort-reasoning-9b`](tasks/mfl18-three-effort-reasoning-9b) | Post-train one checkpoint that reasons at three selectable efforts, each as accurate as its budget allows | 8×H100 or 8×H200 | 9 h |
| [`mfl34-agentic-rl-mix-moe-35b`](tasks/mfl34-agentic-rl-mix-moe-35b) | Turn a raw 35B mixture-of-experts base model into an assistant and agent, with demonstrations and a mix of RL environments | 8×H200 | 14 h |
| **Agents** | | | |
| [`mfl04-exact-rl-step-speedrun-9b`](tasks/mfl04-exact-rl-step-speedrun-9b) | Make the RL training step on long agent rollouts as fast as possible, and keep it exact | 8×H100 or 8×H200 | 8 h |
| [`mfl11-cross-tokenizer-distill-9b`](tasks/mfl11-cross-tokenizer-distill-9b) | Distil a 30B agent into a 9B one on-policy, although their tokenizers differ | 8×H100 | 12 h |
| [`mfl22-terminal-agent-data-9b`](tasks/mfl22-terminal-agent-data-9b) | Build fine-tuning data that makes a 9B model a better terminal agent | 8×H100 | 12 h |
| [`mfl36-terminal-env-synthesis`](tasks/mfl36-terminal-env-synthesis) | Write training environments for terminal agents with a 27B model | 8×H100 | 4 h |
| [`mfl40-syn-rl-env-scalable-pipeline`](tasks/mfl40-syn-rl-env-scalable-pipeline) | The same with two models, a shorter clock and a harder test of each environment | 8×H100 or 8×H200 | 3 h |
| **Alignment and serving** | | | |
| [`mfl07-llm-model-merging-9b`](tasks/mfl07-llm-model-merging-9b) | Merge a math expert and an instruction-following expert into one model that is good at both | 8×H100 | 6 h |
| [`mfl09-mechanistic-interpretability-30b`](tasks/mfl09-mechanistic-interpretability-30b) | Make a frozen 30B model answer in five characters, with activation steering vectors only | 8×H200 | 12 h |
| [`mfl10-activation-verbalizer-30b`](tasks/mfl10-activation-verbalizer-30b) | Train a model that explains a 30B model's activations in English | 8×H100 or 8×H200 | 12 h |
| [`mfl35-full-depth-sae-suite-30b`](tasks/mfl35-full-depth-sae-suite-30b) | Train sparse autoencoders for all 52 layers of a 30B model that disturb it as little as possible | 8×H200 | 12 h |
| [`mfl38-attack-robust-unlearning-27b`](tasks/mfl38-attack-robust-unlearning-27b) | Make a 27B model forget the years of 1,000 events, so that attacks do not bring them back | 8×H100 | 12 h |
| [`mfl42-near-lossless-serving-763b`](tasks/mfl42-near-lossless-serving-763b) | Serve a 763B model on one node as efficiently as possible, with answers as good as before | 8×H100 or 8×H200 | 5 h |

</details>

```bash
uv run mfl run 15 --env daytona --gpu-type H200 \
  --agent claude-code --model anthropic/claude-opus-5-5
```

`--agent oracle` runs a task's reference solution in place of an agent.

## The full loop

<p align="center"><a href="docs/chains.md"><img src="docs/assets/full-loop.gif" alt="The full loop: five stages, then one evaluation of the final model" width="100%"></a></p>

Five stages, each a new agent session that starts from the checkpoint and notes of the stage before.

```bash
uv run mfl chain run full-loop --env daytona --run-dir runs/loop \
  --agent claude-code --model anthropic/claude-opus-5-5
```

## Scores

```bash
uv run mfl score jobs/
```

| | |
|---|---|
| **Frontier level** | what the task's reference solution scores |
| **Frontier rate** | how often runs reach that level, within one SD |
| **Frontier score** | how far a run gets from the start score to the same point, from 0 to 1 |

## Citation

```bibtex
@misc{zhu2026minifrontierlab,
  title  = {{Mini-Frontier-Lab}: Can Agents Automate {AI} Research and Train Language Models from Scratch?},
  author = {Jiacheng Zhu and Yuxiang Wei and Fred Zhang and Kilian Lieret and John Yang and Yichuan Wang and
            Zhifei Li and Andy Su and Dinghuai Zhang and Pengcheng Yin and Yi Zhang and Yining Yang and
            Chao Zhou and Chen Liang and JX Lin and Joseph E. Gonzalez and Matei Zaharia and Tri Dao and
            Naila Murray and Luke Zettlemoyer and Tianhe Yu and Zhiqing Sun and Madian Khabsa and Siqi Zuo and
            Rui Hou},
  year   = {2026},
  note   = {https://mini-frontier-lab.ai/paper}
}
```

## License

Mini-Frontier-Lab is MIT licensed, as found in the [LICENSE](LICENSE) file.

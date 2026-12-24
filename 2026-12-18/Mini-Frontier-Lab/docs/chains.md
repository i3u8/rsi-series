# Chains and the full loop

A chain runs tasks in stages. Each stage has its own sandbox and starts from what an earlier stage left. The benchmark's
full loop is a chain, and a chain can be made from any Harbor tasks.

## Run a chain

```bash
uv run mfl chain run full-loop --env daytona --run-dir runs/loop \
  --agent claude-code --model anthropic/claude-opus-5-5
uv run mfl chain status runs/loop
```

The run folder keeps everything about the run. Running the same command again goes on with the stages that are not done.

A small chain without a GPU shows the whole way in a few minutes: [`smoke-chain`](../chains/smoke-chain), two stages and
a final task.

```bash
uv run mfl chain run smoke-chain --env daytona --agent oracle --run-dir runs/smoke
```

## The full loop

[`chains/full-loop`](../chains/full-loop) has five stages, from pretraining to preference tuning, with 54 hours of clock in
all. Each is built from a task of the benchmark (15, 30, 22, 13 and 3) and leaves a checkpoint, notes for the next stage
and a list of the data it used. One evaluation of the final model follows: math, instruction following, coding, chat,
terminal work and text prediction. Every stage and the evaluation run on 8 H200 GPUs.

In the loop, a stage's `solution/` is a small script that trains the model for four minutes and hands it on. So
`--agent oracle` checks that the stages connect, without training anything real. It takes about an hour and a half:

```bash
LOOP_SMOKE_SHARDS=8 LOOP_EVAL_SIZE=tiny \
  uv run mfl chain run full-loop --env daytona --agent oracle --run-dir runs/loop-dry
```

## Write a chain

A chain is a folder with one small file, `chain.toml`, that names Harbor tasks as its stages:

```toml
name = "my-chain"

[[stage]]
name = "first"
task = "tasks/first"      # a task folder, from the chain's folder

[[stage]]
name = "second"
task = "tasks/second"

[final]                   # graded
task = "tasks/final"
```

- The stages run in the order of the file. A stage leaves its hand-off in `/app/loop/out`, and the next stage finds it in
  `/app/loop/in`.
- Only the final task is graded. `agent = "<name>"` in `[final]` names the agent that it always runs with, such as
  `oracle` for an evaluation that runs its own script.

## Start from an existing hand-off

```bash
uv run mfl chain seed full-loop --run-dir runs/x --handoff pretrain=<folder>
```

This takes the folder, such as a checkpoint from an earlier run, as that stage's hand-off. The stage and the stages before
it then count as done, and `mfl chain run` goes on from there.

## Large hand-offs on Daytona

A hand-off under 500 MB is downloaded to the launching machine, and the next stage's image is built with it. A larger one,
such as a trained model, stays on Daytona: a small holder sandbox keeps it, and each stage after it downloads it from there
before its set-up step. The run folder then has only a marker file.

- When `--daytona-region` names a pool with GPU machines only, `--holder-region <name>` names the region for the holders.
- A large hand-off that is on the launching machine, from `mfl chain seed` for example, is first sent to a holder in
  parts.
- A holder costs money while it exists. It is deleted when the next stage is done. It stays when that stage was cut short
  by a fault that is not the agent's, such as an error of the model's API, so that the stage can run again.
- The last stage's hand-off, the trained model, stays. `mfl chain run` ends with a line that says where it is and until
  when.
- No holder lives longer than three days. When a stage's input is gone, `mfl chain run` names the stages to run again and
  starts no machine.
- `uv run mfl chain fetch runs/x pref <folder>` copies a stage's hand-off to your machine. From a holder it needs twice the
  hand-off's size on the disk while it runs.
- Two options go after `--`: `--ek direct_min_mb=<MB>` moves the 500 MB line, and `--ek holder_ttl_min=<minutes>` the three
  days.

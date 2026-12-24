# Running tasks

[The README](../README.md) has the first steps. This page is about long runs: what `mfl run` adds to `harbor run`, what is
special on each provider, and how to grade a delivery a second time.

## The command

```bash
uv run mfl run 35 --env daytona \
  --agent claude-code --model anthropic/claude-opus-5-5 --effort max
```

- `--env` is `daytona` or `modal`; `docker` works for tasks that your own machine can hold.
- `--gpu-type H100` or `H200` is needed for a task that runs on either, because some Frontier levels differ by GPU type.
- `--jobs-dir` is where Harbor writes the results (`jobs/` by default).
- `--dry-run` prints the Harbor command and starts nothing.
- Everything after `--` is passed to `harbor run`.

One run has five steps:

1. Harbor builds the task's image and starts the agent's machine.
2. The set-up step downloads the task's models and data, before the clock starts.
3. The agent works until its clock ends. It has no internet access, except in tasks 11 and 22.
4. Harbor collects the files that the task asks for and removes the machine.
5. A separate grader machine gets only those files, measures them, and writes the score and the reward.

Results are in `jobs/<job>/<trial>/`: the agent's log in `agent/`, and the grader's report in `verifier/`.

The plain Harbor command for a task is `uv run harbor run --path tasks/<task> --env daytona --agent <agent> --model <model>`.
`mfl run` does the same and adds what a long run on a provider needs. `mfl run` never changes a task folder. Where a provider needs something else, it runs a copy of the task, which it keeps
under the jobs folder.

## Reference solutions

`--agent oracle` runs the task's `solution/` in place of an agent. Its score should be close to the Frontier level or
better. It can still end a little under the line for the Frontier, because that line is one SD below one measured result.

`solution/` is the golden solution, the best recipe known. On most tasks it is also the Frontier recipe, the one that set
the Frontier level. Seven tasks (2, 4, 6, 33, 38, 40 and 42) have the two apart: there `--solution solution_frontier` runs
the Frontier recipe.

## Downloads

A task's set-up step downloads its models and data from public addresses before the clock starts. It needs no key and no
address from you. Three tasks take a large input of the benchmark's own from Hugging Face:

| Task | Input | Address | Variables that replace it |
|---|---|---|---|
| `mfl07-llm-model-merging-9b` | two expert checkpoints | `Mini-Frontier-Lab/mfl-in-07` | `RSI_TEACHER_URL`, `RSI_IF_EXPERT_URL` |
| `mfl17-scarce-language-repetition` | the training pools | `Mini-Frontier-Lab/mfl-in-17` | `RSI_POOLS_URL` |
| `mfl31-moe-recipe-three-sizes` | the training stream | `Mini-Frontier-Lab/mfl-in-31` | `RSI_STREAM_URL` |

To use a copy of your own, set the variable on the launching machine. It is then part of the sandbox's environment, so the
agent can see it. On Daytona, `--init-env NAME` gives a variable to the set-up step only.

## Modal

Modal serves H200 GPUs for a plain H100 request, so `mfl run` asks for the exact type. It also asks for at most 64 CPUs,
the most that a Modal sandbox can have.

## Daytona

**Pools of GPU machines.** `--daytona-region <name>` sends a GPU task's sandboxes to a region, such as a dedicated pool.
When that pool has GPU machines only, name a second region for the sandboxes without a GPU with `--holder-region <name>`.

**Large deliveries.** A delivered file or folder of 500 MB or more does not pass through the launching machine. A small
holder sandbox fetches it from the agent's sandbox, and the grader's sandbox fetches it from the holder. `mfl run` deletes
the holder once the delivery is graded. It leaves it when the grading broke, and Daytona removes it after 24 hours.
[`daytona_handoff.py`](../src/minifrontierlab/daytona_handoff.py) describes how this works.

**Lost connections.** When the launching machine loses the network, the run goes on in its sandbox. The launcher asks
again for as long as Daytona keeps a sandbox without contact, which is 15 minutes by default. For a long run, allow more:

```bash
uv run mfl run 35 --env daytona --agent oracle -- --ek auto_stop_interval_mins=180
```

**Failed starts.** When Daytona fails to make a sandbox by a fault of its own, such as a server error or an image build
that none of its machines took, the sandbox is asked for again every two minutes, for three hours. Harbor alone stops
after a few seconds, which would lose a finished solution when it is the grader's sandbox.

**Several launching machines on one account.** Every sandbox has the label `project=mfl`. With `MFL_WORKER=<name>` set on
the launching machine it also has `worker=<name>`, and `uv run python scripts/list_sandboxes.py <name>` lists those only.

## Scores

`uv run mfl score jobs/` prints each trial's score beside the task's Frontier level and SD, and two numbers per agent.

- A trial **reaches the Frontier** when it passes all the grader's checks and its score is at or beyond the Frontier level
  minus one SD (plus one SD where a lower score is better). Its reward is then 1, and 0 otherwise.
- **Frontier rate**: the share of trials that reached the Frontier, averaged over the tasks.
- **Frontier score**: how far a trial moved from the start score toward that line, between 0 and 1, averaged over the
  tasks. A trial that failed a check has 0.
- The numbers are in each task's `research/bars.toml`, per GPU type. `golden_level` there is the result of the golden
  solution, the best recipe known, for reference only.

## Grading a delivery again

```bash
uv run mfl regrade jobs/<job> --env daytona --gpu-type H200
```

`mfl regrade` runs only the task's grader, on a fresh machine, on what a finished trial delivered. Use it when the grader's
machine could not be made or the grading broke, or to grade a delivery on another GPU type that the task allows for its
grader. It takes a job folder or one trial's folder, and writes a new job folder beside the first one.

- The score is still compared with the Frontier level of the GPU type that the agent had. `mfl score` finds that type
  through the first job folder, so keep it.
- Tasks 4 and 42 measure speed: grade them on the GPU type that the agent had.
- A large delivery on Daytona is in its holder, not in the job folder. To grade it again after a good grading, start the
  first run with `-- --ek keep_holder=true`. `mfl regrade` always leaves the holder; `-- --ek keep_holder=false` deletes
  it after the last grading.

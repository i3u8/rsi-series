# RSI Series — 递归自我改进（RSI）前沿系列实验

本仓库公开 redreamality.com 上「RSI 前沿」系列五期文章的实验工作区：复现脚本、运行输出、调研资料、截图、SVG 配图和文章草稿（中 / 英 / 日）。读者可以据此复现文章里的数字和图表。

| 期数 | 目录 | 文章 |
|---|---|---|
| 第一期 | [2026-11-20](2026-11-20/) | [自进化 agent 卡在验收：一篇说挑选约等于抛硬币，一篇干脆不评测](https://redreamality.com/cn/blog/agent-evolution-resolution-hypothesis-elite/) |
| 第二期 | [2026-11-27](2026-11-27/) | [自进化 skill 卡在哪：72 万条执行记录的对照账本，和一个改进者看不见的裁判](https://redreamality.com/cn/blog/self-evolving-skills-stall-sealed-judge/) |
| 第三期 | [2026-12-04](2026-12-04/) | [进化搜索值不值它的 token：同一笔预算下，反复改一个程序赢了带档案的进化](https://redreamality.com/cn/blog/evolution-vs-refinement-token-budget/) |
| 第四期 | [2026-12-11](2026-12-11/) | [自我改进的 agent 更会改进了吗：分数在涨，改进者本身没怎么变](https://redreamality.com/cn/blog/self-improving-agents-improve-at-improving/) |
| 第五期 | [2026-12-18](2026-12-18/) | AI 研究 agent、鲁莽的自我改进与验证门（`ai-research-agents-reckless-rsi-verification-gate`，见 redreamality.com 三语版） |

## 目录结构

每一期目录大致包含：

| 子目录 / 文件 | 内容 |
|---|---|
| `drafts/` | 文章草稿（`cn.md` / `en.md` / `ja.md`） |
| `final/` | 定稿（第三、四期），含拼装脚本 `assemble.py` |
| `research/` 或 `raw/` | 调研资料：arXiv 摘要页、论文 HTML / PDF / 文本、检索结果 |
| `run/` | 实验脚本（`.py` / `.sh`）、运行输出（`.out` / `.log`）、克隆的上游代码与数据 |
| `shots/` | 论文图表截图、终端输出截图 |
| `svg/`、`webp/` | 文章配图（SVG 及导出的位图） |
| `build.log`、`wt-*.log` | 博客站点构建日志 |

`run/` 下的上游仓库以当时使用的提交快照保存（已去掉它们各自的 `.git`），来源和提交号见 [UPSTREAM.md](UPSTREAM.md)。

## 大文件：Release 附件

三个体积较大的上游快照没有放进 git 仓库，而是作为 [Release v1.0.0](../../releases/tag/v1.0.0) 的附件 `rsi-series-large-runs.tar.gz` 发布：

- `2026-12-04/run/Agentic-AAD/`（编码 agent 改求解器，含 ROADEF / TSP / PFSP 题目数据）
- `2026-12-04/run/branchcert/`（BranchCert 代码与 HELM-lite 分数表）
- `2026-12-11/run/seed-rsi/`（种子 agent 公开代码、封存种子运行记录和本地重跑结果）

### 第五期（2026-12-18）目录

| 子目录 / 文件 | 内容 |
|---|---|
| `README.md` | 本期本地 CPU 复现说明、命令与核心发现 |
| `repro_sensitivity.py` | Reckless Self-Improvement 的独立敏感性复算脚本 |
| `logs/` | 本轮本地执行的原始输出（`reckless_*.txt`、`onus_*.txt`） |
| `reckless-self-improvement/`、`Onus/` | 上游仓库快照（已去掉 `.git`） |
| `Mini-Frontier-Lab/` | 上游仓库快照中的源码、文档、脚本与测试（已去掉 `.git`、`tasks/`、`chains/`，见下文） |

`Mini-Frontier-Lab/` 的 `tasks/`（6.3 GB）和 `chains/`（266 MB）是上游自带的基准任务数据与资源（多为已压缩的分片文件），压缩打包后仍约 5.7 GB，超过单个 Release 附件 2 GiB 的上限，且可从上游按提交号重新下载，因此没有上传。需要时按下面的方式取回（浅克隆上游指定提交即可）：

```bash
cd 2026-12-18
git clone https://github.com/facebookresearch/Mini-Frontier-Lab.git mfl-full
cd mfl-full && git checkout 25de3af9be9063bb77c331ea509b99431908ed85
cp -a tasks chains ../Mini-Frontier-Lab/ && cd .. && rm -rf mfl-full
```

注意：本地快照里 `tasks/mfl34-agentic-rl-mix-moe-35b/environment/build/` 整个目录（22 个文件）在实验时已不存在，从上游取回后会多出这个目录。

## 准备

```bash
git clone https://github.com/redreamality/rsi-series.git
cd rsi-series

# 下载并还原大文件（解压后会把三个目录放回原来的位置）
gh release download v1.0.0 -R redreamality/rsi-series -p 'rsi-series-large-runs.tar.gz' -p 'SHA256SUMS.txt'
# 或者直接用浏览器从 Release 页面下载
sha256sum -c SHA256SUMS.txt
tar -xzf rsi-series-large-runs.tar.gz

# Python 依赖（按需安装；各上游仓库另有自己的 requirements / pyproject）
python3 -m venv .venv && . .venv/bin/activate
pip install numpy pandas pyarrow openpyxl tiktoken matplotlib playwright
```

说明：

- 部分脚本里写的是原始路径 `/workspace/rsi-series/...`（例如 `2026-12-04/run/pfsp_batch.sh`、`tsp_batch.sh`）。在别处运行时，请先把这些路径改成你本地的仓库路径。
- 截图脚本 `figshot.py`、`termshot.py`、`xshot.py` 用 Playwright 调用 `/usr/bin/google-chrome`，需要安装 Chrome 或 Chromium，并按需修改浏览器路径。
- 文章里的实验都在本地 CPU 上完成，没有调用付费模型 API；上游仓库里的 `.env.example` 只是模板，不含密钥。

## 各期复现步骤

### 第一期（2026-11-20）：Resolution Hypothesis 与 ELITE

```bash
cd 2026-11-20/run
python3 resolution_sim.py          # 噪声下贪心挑选的玩具模拟，对照 resolution_sim.out
python3 ssb_grader_demo.py         # SkillOpt-Lite 的 SpreadsheetBench 评分器对公式答案的判定，对照 ssb_grader_demo.out
cd SkillOpt-Lite && python3 ../livemath_shortcut.py   # LiveMath 中 "stronger result" 选项的捷径统计，对照 ../livemath_shortcut.out
```

`livemath_shortcut.py` 读取 `SkillOpt-Lite/data/ablation_splits/`。SVG 配图由 `2026-11-20/svg/gen.py` 生成。

### 第二期（2026-11-27）：Which Failure 与 SealedLoop

```bash
cd 2026-11-27/run
python3 analysis/ledger_audit.py          # 在 71.8 万条执行记录账本上重算关键数字，对照 analysis/ledger_audit.out
python3 analysis/sealed_gate_on_ledger.py # 把 SealedLoop 的序贯检验门装到 skill 账本上，对照 analysis/sealed_gate_on_ledger.out
python3 analysis/sealed_test.py           # 对照 analysis/sealed_test.out
cd sealedloop && python3 -m pytest -q     # SealedLoop 自带测试，原始结果：7 passed
```

`hf/` 是 Which Failure 论文发布的 Hugging Face 执行账本与根因标注（CC BY 4.0）。

### 第三期（2026-12-04）：token 对等、编码 agent 改求解器与 BranchCert

先按上文还原 Release 附件，得到 `run/Agentic-AAD/` 和 `run/branchcert/`。

```bash
cd 2026-12-04/run
# BranchCert：按其 README / Makefile 运行复现；原始输出见 bc_reproduce.out、bc_quickstart.out、bc_minibatch.out，结果在 bc_reproduced/
# 编码 agent 改求解器：PFSP 与 TSP 批量实验
bash pfsp_batch.sh      # 留出集 PFSP VFR300_20，10 个实例，结果写入 pfsp_runs/
bash tsp_batch.sh       # 等 PFSP 结束后跑 irx28268（28,268 城市）TSP，结果写入 tsp_runs/
python3 pfsp_table.py   # 汇总 PFSP 结果
# OpenEvolve 默认提示里档案内容的占比（需要安装 openevolve==0.4.1 与 tiktoken）
python3 prompt_price.py # 对照 prompt_price.out
```

PFSP / TSP 批量实验按论文预算运行（TSP 单次 3,600 秒），耗时较长。`oe/` 是 OpenEvolve v0.4.1，`shinka7/` 是 ShinkaEvolve v0.0.7。

### 第四期（2026-12-11）：Waiting for Gödel、Hyperagents 与种子 agent

先还原 Release 附件，得到 `run/seed-rsi/`。

```bash
cd 2026-12-11/run
# 种子 agent：在 seed-rsi/ 里按 confirm_local.sh 的流程重跑封存种子
cd seed-rsi && sh ../confirm_local.sh r24 <seed>    # 原始日志：confirm_r24.log
cd .. && python3 compare_r24.py                    # 比较本地重跑 r24 与提交记录 c24，对照 compare_r24.out
```

`reproduce_tables.diff` 记录了重算论文表格后与提交版本的差异；`platform_check.out` 记录了不同平台上各区域结果哈希是否一致。`hyperagents/` 是 HyperAgents 的代码快照。

文章定稿由 `2026-12-11/assemble.py` 把草稿中的 SVG 占位符替换为 `svg/` 里的图生成。

### 第五期（2026-12-18）：Reckless Self-Improvement、Onus 与 Mini-Frontier-Lab

```bash
cd 2026-12-18

# Reckless Self-Improvement：测试与三条官方离线复现命令（零 API 调用）
cd reckless-self-improvement
python3 -m venv .venv && .venv/bin/pip install -e ".[dev]"
.venv/bin/pytest -v                                   # 原始结果见 ../logs/reckless_pytest.txt（51 passed）
.venv/bin/python -m ai_race.analyze_race --reproduce-paper            # ../logs/reckless_ai_race.txt
.venv/bin/python -m organizational_risk.analyze_org --reproduce-paper # ../logs/reckless_org_risk.txt
.venv/bin/python -m successor_design.analyze_successor --reproduce-paper # ../logs/reckless_successor.txt
cd .. && reckless-self-improvement/.venv/bin/python repro_sensitivity.py  # ../logs/reckless_sensitivity.txt

# Onus（PD-RL）：离线复现入口与测试
cd Onus
python3 -m venv .venv && .venv/bin/pip install -e . pytest ruff
PDRL_PY="$PWD/.venv/bin/python" bash scripts/reproduce.sh check   # ../logs/onus_reproduce_check.txt
.venv/bin/python -m pdrl_loop selftest                            # ../logs/onus_selftest.txt
.venv/bin/pytest -q                                               # ../logs/onus_pytest.txt
```

Mini-Frontier-Lab 本期只做源码与评测器配置核查（单任务需 8×H100/H200 跑 3–14 小时，本地 CPU 无法重跑完整训练）。更多说明见 [2026-12-18/README.md](2026-12-18/README.md)。

## 未包含的内容

- 各上游仓库的 `.git` 历史（来源与提交号见 [UPSTREAM.md](UPSTREAM.md)）
- Python 虚拟环境 `2026-12-11/run/.venv-tools/`（Playwright 等工具，可重新安装）
- 博客站点的 git worktree `2026-12-04/wt/`、`2026-12-11/wt/`、`2026-12-11/wt-final/`（redreamality.com 站点源码的工作副本，可由站点仓库重建；其中本期文章已保存在各期的 `drafts/` 与 `final/`）
- `__pycache__` 等缓存
- 第五期三个上游仓库各自的 `.git` 目录，以及 `2026-12-18/Mini-Frontier-Lab/tasks/`、`2026-12-18/Mini-Frontier-Lab/chains/`（可从上游重新下载，见上文第五期目录说明）

## 许可

本仓库中由本系列作者编写的脚本、笔记和配图按原样提供，用于复现文章实验。`run/` 下克隆的上游代码和数据沿用各自原仓库的许可证（见各目录内的 LICENSE 文件及 [UPSTREAM.md](UPSTREAM.md)）。

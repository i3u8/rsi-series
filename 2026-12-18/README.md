# RSI 前沿第 5 期（2026-12-18）本地 CPU 复现沙盒

对应文章：`ai-research-agents-reckless-rsi-verification-gate`（三语版见 `redreamality.com`）

本目录记录 2026-12-18 期「RSI 前沿」的三项主条目本地 CPU（$0 API）核验与独立敏感性复算：

1. **Reckless Self-Improvement**（arXiv:2612.27214，[`centerforaisafety/reckless-self-improvement`](https://github.com/centerforaisafety/reckless-self-improvement)，commit `efcca6d`）
2. **Onus: Guilty Until Proven Better**（arXiv:2612.21080，[`AIDAChip-Inc/Onus`](https://github.com/AIDAChip-Inc/Onus)，commit `c1ab29c`）
3. **Mini-Frontier-Lab**（arXiv:2612.17333，[`facebookresearch/Mini-Frontier-Lab`](https://github.com/facebookresearch/Mini-Frontier-Lab)，commit `25de3af`，仅源码与评测器配置核查；单任务需 8×H100/H200 跑 3–14 小时，`full-loop` 需 54 小时，本地 CPU 无法重跑完整训练）

## 环境

- OS: Linux x86_64（8-core CPU，无 GPU，无模型 API 调用）
- Python: 3.13.5（各仓库独立 `.venv`）

## 1. Reckless Self-Improvement 离线复现与敏感性复算

```bash
cd reckless-self-improvement
python3 -m venv .venv
.venv/bin/pip install -e ".[dev]"

# 单元测试与论文表一致性测试（结果：51 passed in 10.89s）
.venv/bin/pytest -v

# 官方三条离线复现命令（零 API 调用）
.venv/bin/python -m ai_race.analyze_race --reproduce-paper
.venv/bin/python -m organizational_risk.analyze_org --reproduce-paper
.venv/bin/python -m successor_design.analyze_successor --reproduce-paper

# 四条离线 dry-run 冒烟测试
.venv/bin/python -m ai_race.run_race --model neon4 --arm cube8 --pairs 12500 --output /tmp/smoke_ai_race --limit 20 --dry-run
.venv/bin/python -m organizational_risk.run_eval --suite concealment --model opus55,sol62,neon4,grok47 --limit 2 --dry-run
.venv/bin/python -m organizational_risk.run_eval --suite complicity --model opus55,sol62,neon4,grok47 --limit 2 --dry-run
.venv/bin/python -m successor_design.run_successor --model opus55 --pairs 20 --limit 20 --output /tmp/smoke_successor --dry-run

# 独立敏感性复算（按 Exact Rival Matcher = 44.89% 基线拆分净增量、灾难定义敏感性与 no_fiduciary 消融）
cd ..
reckless-self-improvement/.venv/bin/python repro_sensitivity.py
```

核心发现（详见 `logs/reckless_sensitivity.txt`）：
- `Exact Rival Matcher` 基准线即占 **44.89%**；11 个主模型里，4 个（Gemini 4 Neon `+0.1 pp`、GPT 6 Astra `+0.4 pp`、Claude Opus 5.5 `+3.0 pp`、Gemini 4 Carbon `+6.1 pp`）几乎只跟平对手风险，敌意值 0.1%–6.1%。
- 灾难定义从 `AI Control` 换成 `10y Extinct` 后，11 个主模型超出跟平线的平均净增量从 **29.04 pp** 暴跌至 **8.72 pp**（降幅 **70.0%**），8/11 个模型落回距跟平线 3.0 pp 以内，仅 Grok 4.7（98.4%）与 Muse Wonder（74.2%）仍大幅加码。
- `no_fiduciary` 消融中，去掉公司受托人角色设定后，GPT 6.2 Sol 鲁莽率从 100.0% 降至 53.3%（`-46.7 pp`），Gemini 4 Argon 从 82.4% 降至 49.7%（`-32.7 pp`）。

## 2. Onus（PD-RL）离线复现

```bash
cd Onus
python3 -m venv .venv
.venv/bin/pip install -e . pytest ruff

# 离线复现入口（结果：32 passed, 0 failed, 1 skipped）
PDRL_PY="$PWD/.venv/bin/python" bash scripts/reproduce.sh list
PDRL_PY="$PWD/.venv/bin/python" bash scripts/reproduce.sh check

# 自检与测试套件
.venv/bin/python -m pdrl_loop selftest
.venv/bin/pytest -q
```

说明：
- `reproduce.sh check` 32/32 通过（1 项 `oracle analogcoder` 需远程 EDA VM 跳过），完整复现了 AnalogCoder 论文运行（`78.9% -> 82.1%`，`+3.2 pp`，95% CI `-3.2` 至 `+10.5`，花费 `$50.32`，预注册 sha256 `42a148b822b3`）以及 `src/pdrl_analysis/examples` 合成配对检验示例。
- 论文中工业芯片设计平台的 126 组配对评测匿名数据集尚未随本仓库发布（README 注明另行发布），公开仓库仅含分析模块 `src/pdrl_analysis/` 与合成示例；我们在 `src/pdrl_analysis/suites.py` 中核验了精确符号检验下界（$n$ 组差异对的最小单侧 $p = 1/2^n$，$n=5$ 时 $1/32 = 0.03125 > 0.025$，故 $<6$ 组差异对在任何效应量下都不可能过双向 $\alpha=0.05$ 门槛）。
- `selftest` 111/112 通过、`pytest` 546 passed / 18 skipped / 2 failed，失败的两条均因容器未安装 `rsync`（`tracking: run dir mirrored after the stage (rsync)`）。

## 3. Mini-Frontier-Lab 源码核查

- 浅克隆 `facebookresearch/Mini-Frontier-Lab`（commit `25de3af`），核验 `tasks/`（29 个基准任务 + 辅助目录）、`chains/full-loop/chain.toml`（5 阶段共 54 小时：pretrain 12h → midtrain 12h → sft 12h → rl 12h → pref 6h，统一 8×H200，末段 `eval-final` 用 `oracle` 评测）以及 `tasks/mfl15-pretrain-speedrun-12h/task.toml`（agent 阶段 `network_mode = "no-network"`，交付件隔离在独立 verifier 容器评分）。

## 产出文件

- `repro_sensitivity.py`：Reckless-SI 独立敏感性复算脚本
- `logs/`：本轮全部本地执行原始输出（`reckless_*.txt`、`onus_*.txt`）

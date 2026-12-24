# 上游代码与数据来源

`run/` 下的第三方仓库按实验时使用的提交保存为快照，已移除各自的 `.git` 目录。

| 路径 | 上游 | 提交 | 位置 |
|---|---|---|---|
| `2026-11-20/run/SkillOpt-Lite/` | https://github.com/EvolvingLMMs-Lab/SkillOpt-Lite | `4cb4eee` | git 仓库 |
| `2026-11-27/run/repo/` | https://github.com/Zihan-Zoe/same-skill-different-harness | `183fa2a` | git 仓库 |
| `2026-11-27/run/sealedloop/` | https://github.com/zilin-huang/SealedLoop | `ce76572` | git 仓库 |
| `2026-11-27/run/hf/` | Which Failure 论文发布的 Hugging Face 执行账本（CC BY 4.0） | — | git 仓库 |
| `2026-12-04/run/LAIF/` | https://github.com/ssenge/LAIF | `4de67c7` | git 仓库 |
| `2026-12-04/run/atpo-aad/` | https://github.com/RayZhhh/atpo-aad | `7d0ee9a` | git 仓库 |
| `2026-12-04/run/oe/` | https://github.com/algorithmicsuperintelligence/openevolve （v0.4.1） | `73448d7` | git 仓库 |
| `2026-12-04/run/shinka7/` | https://github.com/SakanaAI/ShinkaEvolve （v0.0.7） | `c4568ad` | git 仓库 |
| `2026-12-11/run/hyperagents/` | https://github.com/facebookresearch/HyperAgents | `59a68f6` | git 仓库 |
| `2026-12-04/run/Agentic-AAD/` | https://github.com/Antoniano1963/Agentic-AAD | `3174b58` | Release v1.0.0 |
| `2026-12-04/run/branchcert/` | https://github.com/ZenAlexa/pay-once-certify-every-round | `2638146` | Release v1.0.0 |
| `2026-12-11/run/seed-rsi/` | https://github.com/MMWilliams/rsi | `5b34300` | Release v1.0.0 |
| `2026-12-11/run/seed-rsi/vendor/trapdoor-loom/` | https://github.com/izzortsi/trapdoor-loom | `dd78141` | Release v1.0.0 |
| `2026-12-18/reckless-self-improvement/` | https://github.com/centerforaisafety/reckless-self-improvement | `efcca6d` | git 仓库 |
| `2026-12-18/Onus/` | https://github.com/AIDAChip-Inc/Onus | `c1ab29c` | git 仓库 |
| `2026-12-18/Mini-Frontier-Lab/` | https://github.com/facebookresearch/Mini-Frontier-Lab | `25de3af` | git 仓库（不含 `tasks/`、`chains/`，可从上游该提交取回） |

部分快照包含实验期间的本地改动或新增文件，例如 `seed-rsi/` 中重算后的 `analysis/review002-*.json`、`paper/table-*.tex` 和本地重跑的 `seeds/r24/`。

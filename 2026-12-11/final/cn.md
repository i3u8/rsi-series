---
title: "自我改进的 agent 更会改进了吗：分数在涨，改进者本身没怎么变"
seoTitle: "递归自我改进怎么测：Waiting for Gödel 的编辑者优势、Hyperagents 复核与种子 agent 十种子复现"
description: "RSI 前沿第四期。arXiv:2612.06167 把自改进 agent 拆成编辑者和靶子，在同一个靶子上比较新旧编辑者：5 个模型、3 个基准上任务分都涨了，进化后的编辑者却没有稳定地改得更好，只是每次改动用的 token 更少；Hyperagents 的自改进优势，在固定编辑者的提示里补一句评测日志的位置后大幅收窄。arXiv:2612.12330 的种子 agent 在 10 颗封存种子上预注册消融，撤回了「验收检验驱动增长」的主张，13 次改进者设置的采纳里 12 次没有改变任何结果。本文在本地重跑了种子 agent 的公开代码。"
pubDate: 2026-12-11T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "agent-harness"]
lang: "zh"
series: rsi
---

**结论先说：** 递归自我改进（RSI）里真正要紧的是那个「递归」：改进之后，系统是不是更会做下一次改进。这一周有两项工作直接测了这件事，答案都是「目前基本没有」。Inherent Laboratories 和 EPFL 的 Waiting for Gödel 让 agent 改自己的 harness，5 个模型、3 个基准上任务分全都涨了；可把进化后的编辑者和初始编辑者放到同一批靶子上比，15 组里改完后的分差最大不到 0.06，有正有负，进化后的编辑者主要是每次改动花的 token 更少。[1] 它还复核了 Hyperagents 的消融：固定编辑者的提示里补一句「之前各代的评测结果在哪」，自改进版的大部分优势就没了。另一篇是一个不含语言模型的种子 agent，作者在 10 颗封存种子上做了预注册消融，结果迫使他撤回了「验收检验是增长的来源」这条主张；agent 对自己改进流程的 13 次调整里，12 次没有改变任何测试结果。[2] 这份代码公开，CPU 能跑，下文有本地重跑的结果。

| | 改的是什么 | 谁来验收 | 进步是不是真的 |
| --- | --- | --- | --- |
| Waiting for Gödel（arXiv:2612.06167，12 月 3 日） | 模型权重不动，agent 改自己的 harness：提示、工具、控制流，包括负责改代码的那个「元 agent」 | 验证集任务分；编辑者好坏用「同一个靶子、同预算、同日志」下改完后的分差来判 | 任务分的涨幅是真的；「更会改进」没有稳定出现，省 token 是真的 |
| 种子 agent（arXiv:2612.12330，12 月 8 日） | 改 agent 的状态：经验、搜索引导模型、原语库；另有 6 个改进流程设置可调 | 留出世界上的配对 bootstrap 区间；协议冻结、预测先提交、10 颗种子封存 | 状态的增长是真的；验收检验没换来增长，只换来更少的坏改动；改进流程的「自我改进」很窄 |

如果你在做会改自己的 agent，这周能直接用上的有四条：

1. 要说「改进者变强了」，先固定靶子。新旧两个编辑者拿同一个起点、同样的预算和同样的历史日志各改几次，比改完后的分，而不是比谁的谱系涨得快。
2. 做「去掉自改进」的消融时，先把环境里本来就有的信息写进固定编辑者的提示：评测日志在哪、目标是什么。不然量到的可能只是「会不会去找日志」。
3. 验收检验也要算账。把它花掉的预算拿去多积累经验，增长会不会更多？它真正买到的，可能是少放进来几个坏改动。
4. 别只比首代和末代。逐代看收益是否累积，中间掉回去很常见。

站内的[自进化 agent 综述](/cn/blog/self-evolving-agents-survey-2026/)和[递归自我改进综述](/cn/blog/rsi-recursive-self-improvement-survey-2026/)都把「改进的能力本身能不能被改进」列为 RSI 和普通自优化的分界线。前三期讲的是验收靠不靠得住（[第一期](/cn/blog/agent-evolution-resolution-hypothesis-elite/)、[第二期](/cn/blog/self-evolving-skills-stall-sealed-judge/)）和搜索值不值它的 token（[第三期](/cn/blog/evolution-vs-refinement-token-budget/)），这一期第一次有人正面去量那条分界线。

## 涨分曲线为什么证明不了递归

RSI 的说法可以追到 I. J. Good 1965 年的「智能爆炸」，Schmidhuber 的哥德尔机把它写成了具体的程序：证明某次重写能提高期望效用之后，它可以重写自己的任何部分，包括寻找重写方案的那一段。直观的检测办法是看能力曲线是不是涨得越来越快。

Waiting for Gödel 的第一个论点是，加速既不是 RSI 的必要条件，也不是充分条件。[1] 设想一条谱系，A0 改出 A1，A1 改出 A2，每一步的涨分记作 g。每一步换掉的不只是编辑者，还有被改的靶子。分数越接近满分，能涨的空间越小，所以就算每一代编辑者都比上一代强，g 也可能越来越小。反过来，如果后面的靶子恰好有很多容易摘的果子，g 变大也不说明编辑者变强了。保持排序的凹变换能把加速变成减速。Epoch 能力指数这类综合分同样如此：模型可以在写代码上进步飞快，在挑研究方向上原地踏步，如果后者才是瓶颈，指数照样会涨。

<figure class="not-prose my-6"><svg viewBox="0 0 720 390" role="img" aria-label="涨分曲线混了两件事，固定靶子才能拆开" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:720px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah1" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">涨分曲线混了两件事，固定靶子才能拆开</text><text x="20" y="56" font-size="12.5" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="0.95">左：沿谱系看涨分</text><text x="380" y="56" font-size="12.5" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="0.95">右：同一个靶子，换编辑者</text><rect x="38" y="90" width="52" height="34" rx="6" fill="#3b82f6" fill-opacity="0.18" stroke="#3b82f6" stroke-opacity="0.85" stroke-width="1.3"/><text x="64" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A0</text><rect x="133" y="90" width="52" height="34" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="159" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A1</text><rect x="228" y="90" width="52" height="34" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="254" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A2</text><rect x="323" y="90" width="52" height="34" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="349" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A3</text><line x1="92" y1="107" x2="131" y2="107" stroke="currentColor" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="111.5" y="84" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">g0</text><line x1="187" y1="107" x2="226" y2="107" stroke="currentColor" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="206.5" y="84" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">g1</text><line x1="282" y1="107" x2="321" y2="107" stroke="currentColor" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="301.5" y="84" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">g2</text><text x="20" y="152" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.85">每一步换了编辑者，也换了被改的靶子</text><text x="20" y="172" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.85">g 变小可能是靶子没空间了；变大可能只是靶子好改</text><rect x="50" y="259.5" width="30" height="60.50000000000001" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><rect x="145" y="243.0" width="30" height="77.0" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><rect x="240" y="234.2" width="30" height="85.8" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><rect x="335" y="229.8" width="30" height="90.19999999999999" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><line x1="30" y1="210" x2="380" y2="210" stroke="currentColor" stroke-opacity="0.35" stroke-width="1" stroke-dasharray="4 3"/><text x="32" y="204" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">100%</text><line x1="30" y1="320" x2="370" y2="320" stroke="currentColor" stroke-opacity="0.4" stroke-width="1"/><text x="30" y="340" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">示意：分数越接近 100%，能涨的空间越小</text><line x1="365" y1="50" x2="365" y2="340" stroke="currentColor" stroke-opacity="0.2" stroke-width="1"/><rect x="395" y="92" width="120" height="36" rx="6" fill="#3b82f6" fill-opacity="0.18" stroke="#3b82f6" stroke-opacity="0.85" stroke-width="1.3"/><text x="455" y="115" font-size="12.5" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">初始 A0</text><rect x="395" y="232" width="120" height="36" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="455" y="255" font-size="12.5" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">进化后 Ak</text><rect x="560" y="160" width="140" height="36" rx="6" fill="#f59e0b" fill-opacity="0.18" stroke="#f59e0b" stroke-opacity="0.85" stroke-width="1.3"/><text x="630" y="183" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">B</text><text x="716" y="150" font-size="10.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.8">同一个靶子 B（同预算、同日志）</text><line x1="515" y1="115" x2="565" y2="165" stroke="#3b82f6" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><line x1="515" y1="250" x2="565" y2="195" stroke="#8b5cf6" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="400" y="80" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">编辑者</text><text x="565" y="214" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">靶子</text><rect x="385" y="292" width="325" height="34" rx="6" fill="#10b981" fill-opacity="0.12" stroke="#10b981" stroke-opacity="0.85" stroke-width="1.3"/><text x="547" y="314" font-size="11.5" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">编辑者优势 = r(B 被 Ak 改) − r(B 被 A0 改)</text><text x="10" y="370" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">依据 arXiv:2612.06167 第 2–3 节的定义绘制。论文在 3 个靶子上各改 3 次取平均。</text></svg></figure>

*图：左边是常见的看法，右边是论文的测法。*

## 固定靶子，换编辑者

论文的办法是把一个自改进 agent 拆成两个角色：编辑者和靶子。一个 agent 就是模型权重加一个代码仓库，仓库里有负责解题的任务 agent 和负责改仓库的元 agent。整个实验里权重不动，能改的只有 harness。

编辑者优势的定义很简单：两个编辑者分别改同一个靶子 B，拿到同样的代码、同样的编辑预算、同样的历史评测日志，改完后两个新 agent 的验证分之差就是优势。正值说明前一个编辑者改得更好。

生成 agent 照搬 Hyperagents 的档案式搜索，只在选父代时加入编辑者优势。每一步从档案里抽一个父代，偏向编辑者优势高、任务分高、子代少的；父代改自己得到子代；然后让子代去改一份父代的拷贝，看它是不是比父代改自己改得更好，这个差值就是子代的编辑者优势。也就是说，搜索是明着奖励「更会改」的。

搜索跑完以后，在后代平均分最高的 agent 里挑一个当「进化后的编辑者」，从档案里按分数均匀挑 3 个靶子，新旧编辑者各在每个靶子上独立改 3 次。共 5 个模型：Kimi K3、Kimi K3.1 Pro、GLM 5.3 Flash 两个角色都自己当；Claude Sonnet 5.5 和 Opus 5.5 只当元 agent，任务 agent 统一用 GLM 5.3 Flash。基准是 Polyglot、Terminal-Bench 2.0 和 ARC-AGI-3 社区题库，各自对半分成训练和验证。编辑者能看到训练集的完整轨迹，验证集只看得到每一代的平均分。

## 结果：更好的 agent，不是更好的改进者

任务分这一侧没有悬念：每个模型都改出了验证分更高的 agent，更强的模型起点和终点都更高。任务 agent 固定为 GLM 5.3 Flash 时，Opus 5.5 当编辑者改出的分数最高，Sonnet 5.5 次之，GLM 自己最低。换句话说，更强的模型确实改得更好。

编辑者这一侧就平淡了。

[![论文 Figure 4：5 个模型 × 3 个基准的多靶子编辑者对调。左侧每组三个靶子上初始编辑者 A0（蓝）与进化后编辑者 Ak（紫）改完后的分数，右侧紫色柱是平均编辑者优势，15 个值在 −0.047 到 +0.057 之间](/assets/self-improving-agents-improve-at-improving/wfg-fig4-editor-advantage.webp)](https://arxiv.org/abs/2612.06167)

*图：论文 Figure 4。每组右边那根紫柱是进化后编辑者的平均优势，误差线为 ±1 标准误。*

15 个平均编辑者优势里 12 个是正的，3 个是负的，最大的是 GLM 5.3 Flash 在 Terminal-Bench 上的 +0.057，最小的是 Kimi K3 在同一个基准上的 −0.047。分数都在 0 到 1 之间，把 15 个数平均一下大约是 +0.007。[^1] 作者的措辞是「多数为正，但随模型和基准变化，不能一概和零区分开」。还有一个细节值得注意：两种编辑者都容易把低分靶子改好，碰到已经很强的靶子却可能改坏。

进化后的编辑者也不是什么都没学到。它们的仓库里多了分析评测日志的工具、编辑准则、谱系重建、补丁验证、审稿 agent 和上下文管理。这些换来的是效率：15 组里有 13 组进化后的编辑者每次改动生成的 token 更少，两个例外都在 GLM 5.3 Flash 自己改自己的那一列。[^2]

作者的解读是：更强的基础模型改变的是「挑哪个改动」，进化出来的 harness 改变的是「改动怎么执行」。有能力的初始编辑者本来就会分析日志、跑回归检查，进化只是把这些例行功夫写成了固定流程。省 token 也不是没用，预算固定时每次改动更便宜，就能多试几次，只是单次改动的质量没变。

## Hyperagents 的差距，一句提示就收窄了一大半

这个结论和 Hyperagents 的说法正面冲突。Hyperagents 是 Meta 在达尔文哥德尔机（DGM）基础上做的，让任务求解代码和自我修改代码一起进化，报告说完整方法明显赢过「编辑者固定在初始实现」的消融，并把这个差距解读为自我改进能力的提升。

Waiting for Gödel 用 Hyperagents 的公开仓库、同样的基础模型，在论文评审和机器人奖励设计两个任务上重跑了这个消融，只改固定编辑者的起始提示。原始提示只有一句话，打开仓库就能看到：

[![终端输出：facebookresearch/HyperAgents 仓库 59a68f6，meta_agent.py 的 forward 函数接收 eval_path 参数，文档注明它是之前各代 agent 及其评测结果的路径，但发给模型的指令只有 Modify any part of the codebase at {repo_path}，eval_path 没有出现在指令里](/assets/self-improving-agents-improve-at-improving/hyperagents-meta-agent-prompt.webp)](https://github.com/facebookresearch/HyperAgents/blob/main/meta_agent.py)

*图：Hyperagents 的元 agent 拿到了评测结果的路径，但没告诉模型。*

函数参数里有 `eval_path`，文档写明它指向之前各代 agent 和它们的评测结果，可发给模型的指令里只有「修改 `{repo_path}` 下代码库的任何部分」。用原始提示，论文复现出了很大的差距。在提示后面加一句「之前生成的 agent 及其评测结果的路径是 `{eval_path}`」，差距大幅收窄；再写明自我改进的目标、要求无人值守地做完所有想法，两种方法的中位数就差不多了。每种设定跑 5 次。

[![Anja Šurina 在 X 上的帖子第 8 条：Hyperagents 中自改进的编辑者明显赢过固定编辑者，用原提示复现了这个差距；在提示里加一句评测日志在哪之后差距大幅收窄。配图三栏：原提示、加评测路径、明确目标，完整 Hyperagents 与固定编辑者的最佳联合分随代数变化](/assets/self-improving-agents-improve-at-improving/x-anjasurina-hyperagents.webp)](https://x.com/AnjaSurina/status/2128872552130871388)

*图：第一作者在 X 上的串帖第 8 条，配图即论文 Figure 6。*

从图上读，原提示下完整 Hyperagents 的中位数在 0.7 左右，固定编辑者只有 0.1 出头；加了那一句之后，固定编辑者升到 0.6 以上；第三种提示下两条线基本重合。[^2] 我的理解是，Hyperagents 里「编辑者进化」带来的好处，相当一部分是进化出了「去看评测日志」这个习惯，而这件事一句提示就能教会。这不说明 Hyperagents 的系统没用，说明它的消融对照太弱了。往后谁再报「自改进的编辑者赢了固定编辑者」，读者第一个该问的就是：固定编辑者知不知道日志在哪？

## 没有语言模型的种子 agent：作者撤回了自己的主张

第二篇来自乔治华盛顿大学的 Maureese Williams，规模小得多，设计却很严。种子 agent 里没有语言模型。它在合成的规则推断任务上工作：从一个候选目录里搜索能解释观察的规则，扫描次数有上限。它失败只有两种原因，要么正确的候选排在预算之外，要么现有的原语根本表达不出来。前者靠学到的搜索引导解决，一个用 EM 拟合的世界与自我模型，记录哪些原语常一起出现、agent 自己多容易发现它们；后者靠发明新原语，从一个序数语法里枚举 3,456 个深度为一的表达式，至少能解释两个没覆盖的任务才提议，每一轮最多提 40 个。

改动要留下，得在这一轮新抽、从没用过的留出世界上，配对 95% bootstrap 区间高于零；动到共享原语库的改动，还得保证其他已经学过的领域掉分不超过 2%。最终协议 v11.1 用文件哈希冻结，四个通过门槛和一份预测都先写好提交，然后在 10 颗封存的随机种子上跑 7 个领域、两种任务形式。

结果分两层。第一层是状态在长：在一份从没用于验收的留出集上，每颗种子的每个领域、每个子池都涨了，各领域中位数涨幅从 +32% 到 +431%，10 颗种子里 9 颗过了全部四个门槛。

第二层是拆开看谁在出力，七个对照组的判定规则在任何一组开跑前就提交了。

<figure class="not-prose my-6"><svg viewBox="0 0 720 410" role="img" aria-label="去掉验收检验长得一样多；去掉学到的引导就几乎不长" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:720px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah2" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">去掉验收检验长得一样多；去掉学到的引导就几乎不长</text><text x="10" y="46" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">平均对数增长 G（7 个领域，10 颗种子，留出集），括号里是「保留后反而让本领域变差」的改动数</text><line x1="300.0" y1="68" x2="300.0" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="300.0" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.0</text><line x1="375.55555555555554" y1="68" x2="375.55555555555554" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="375.55555555555554" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.2</text><line x1="451.1111111111111" y1="68" x2="451.1111111111111" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="451.1111111111111" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.4</text><line x1="526.6666666666666" y1="68" x2="526.6666666666666" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="526.6666666666666" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.6</text><line x1="602.2222222222222" y1="68" x2="602.2222222222222" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="602.2222222222222" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.8</text><text x="290" y="91" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">全部接受 + 把检验的扫描花在经验上</text><rect x="300" y="74" width="312.4222222222222" height="26" rx="3" fill="#10b981" fill-opacity="0.3" stroke="#10b981" stroke-opacity="0.85" stroke-width="1.3"/><text x="618.4222222222222" y="91" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.827</text><text x="290" y="127" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">全部接受 + 同样的墙钟时间</text><rect x="300" y="110" width="299.5777777777778" height="26" rx="3" fill="#10b981" fill-opacity="0.3" stroke="#10b981" stroke-opacity="0.85" stroke-width="1.3"/><text x="605.5777777777778" y="127" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.793</text><text x="290" y="163" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">半集点估计</text><rect x="300" y="146" width="290.1333333333333" height="26" rx="3" fill="#64748b" fill-opacity="0.3" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><text x="596.1333333333333" y="163" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.768  (变差 42/194)</text><text x="290" y="199" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">全部接受</text><rect x="300" y="182" width="278.4222222222222" height="26" rx="3" fill="#64748b" fill-opacity="0.3" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><text x="584.4222222222222" y="199" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.737  (变差 58/210)</text><text x="290" y="235" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">完整 agent</text><rect x="300" y="218" width="272.37777777777774" height="26" rx="3" fill="#3b82f6" fill-opacity="0.45" stroke="#3b82f6" stroke-opacity="0.85" stroke-width="1.3"/><text x="578.3777777777777" y="235" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.721  (变差 10/117)</text><text x="290" y="271" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">频率先验代替模型</text><rect x="300" y="254" width="201.35555555555555" height="26" rx="3" fill="#ef4444" fill-opacity="0.3" stroke="#ef4444" stroke-opacity="0.85" stroke-width="1.3"/><text x="507.35555555555555" y="271" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.533</text><text x="290" y="307" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">不发明新原语</text><rect x="300" y="290" width="173.39999999999998" height="26" rx="3" fill="#ef4444" fill-opacity="0.3" stroke="#ef4444" stroke-opacity="0.85" stroke-width="1.3"/><text x="479.4" y="307" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.459</text><text x="290" y="343" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">不学搜索引导</text><rect x="300" y="326" width="6.044444444444423" height="26" rx="3" fill="#ef4444" fill-opacity="0.3" stroke="#ef4444" stroke-opacity="0.85" stroke-width="1.3"/><text x="312.0444444444444" y="343" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.016</text><text x="10" y="400" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">数据：arXiv:2612.12330 表 10（元层关闭）。区间不跨零时判领先或落后：matched、time-matched 领先，后三者落后。</text></svg></figure>

*图：十颗种子上各对照组的平均对数增长。*

去掉学到的搜索引导，agent 只有完整版 2% 的增长；不发明新原语，是 64%，两个区间都在零以下。这部分符合预期。出乎作者自己预料的是验收检验。把每个提议都收下的「全部接受」组和完整版打平；把检验花掉的扫描拿去多积累经验的「matched」组，在 7 颗新种子上领先 0.111，区间 [0.042, 0.190]；给同样墙钟时间的组在 10 颗种子上也领先 0.072。按预注册的规则 2，作者撤回了「验收检验是增长的来源」这条主张，在摘要里直说了。

[![论文 Table 10：十颗种子上的预注册对照，full 的 G 为 0.721，accept-all 0.737（平局，坏改动 58/210），point 0.768（平局，42/194），matched 0.827（领先，+0.111 [+0.042, +0.190]），no-guidance 0.016、frequency 0.533、no-invention 0.459（均落后），time-matched 0.793（领先）](/assets/self-improving-agents-improve-at-improving/seed-table10-arms.webp)](https://arxiv.org/abs/2612.12330)

*图：论文 Table 10。Harmful 一列是「留下后反而让本领域变差」的改动数。*

检验买到的是另一样东西：留下的改动里坏的少。完整版留下的 117 个改动里有 10 个让本领域变差，两种便宜规则下分别是 210 个里 58 个、194 个里 42 个。作者把这一条标为「仅有提示性」，因为标签本身有噪声。三颗种子的细账里，检验的成本大约是正常运行的 2.5 倍，全部接受组只用了 29% 的扫描就长得一样多。

真正和 RSI 相关的是第三层。v11 给了 agent 一个菜单，6 个控制自身改进流程的设置，比如几次失败后停用某类改动、扩展原语的上限、发明一个原语需要多少次复现。每隔一轮，agent 根据自己的账本投票决定动哪个，然后分叉：一支用旧设置，一支用新设置，在 48 个专用世界上比。10 颗种子里 9 颗至少采纳过一次，一共 13 次，其中 7 次是把扩展上限提到 80。

账要连分母一起看。46 次这样的测试里，有 36 次两条分支在每个世界上得分完全一样；12 次「更便宜就采纳」的调整全部来自这 36 次，也就是说设置变了，结果一点没变，省下的一成成本只在测试那一两轮里成立，放到整次运行上并不存在。只有 1 次采纳是因为结果更好，作者提醒这在十次有差异的测试里可能纯属偶然，需要复现。论文对这一层的结论很克制：在「后继者有更好的改进流程」这个定义下，满足的只是窄义版本，agent 是在别人写好的选项里挑，没有写出新流程。

## 本地实测

种子 agent 的仓库给了三层复现，从便宜到贵。我在一台 8 核 Linux 机器上用 Python 3.12.9 和锁定的依赖都跑了，代码是 `seed-growth-arxiv-v2` 之后的 `5b34300`。

第一层，`reproduce_tables.sh` 先核对冻结文件的哈希，全部通过；再用已提交的运行记录重新生成全部分析文件和论文表格，16 秒跑完。脚本最后的 `git diff` 在 Linux 上报了差异，原因是仓库按字节保存 Windows 换行。忽略行尾之后，7 张 LaTeX 表格和提交的完全一致，两个 JSON 文件里有 11 个浮点数在最后一两位不同，比如 `0.23195853610305392` 和 `...395`。[^3]

第二层，`platform_check.py` 检查本机抽到的世界和参考平台是否一致。7 个领域里 5 个一致，两个 metric 领域不同，和 README 写的一样：它们依赖 `numpy.fft.rfft` 的最后几位和 `argsort` 对相等距离的排序。

第三层是从零重跑一颗封存种子。仓库指定的是种子 919127，论文里 10 颗封存种子中唯一没过增长门槛的那颗：drawn13 从 328 到 343，只涨了约 5%，门槛是 15%。按同样日程从头跑，91 分 39 秒跑完，审计重放了留下的 12 个改动，全部对上。

但这次运行和提交的 `c24` 不是逐条相同。账本第 4 条就分叉了，而且是在两边抽到的世界相同的 mech：提交的运行在这里提议模型 g=8，本地提议 g=6。换平台的影响不只在两个 metric 领域；一个可能的原因是模型按留出似然挑分组数，候选接近时浮点小差别就可能换掉选中的那个。

大的结论仍然对得上。两边都留下 12 个改动，7 个领域和每个子池在新留出集上都涨了；drawn13 本地从 328 到 377，涨 14.9%，仍不到 15%，这颗种子照样卡在增长门槛上。本地数字普遍更高，比如 mech 到 2572（提交的运行 2242）。改进流程那一层不一样：提交的运行没采纳任何设置，本地采纳了 1 次，把 patience 从 4 降到 2，理由是更省；两条分支在 48 个世界上得 1569 和 1587，区间 [−2.0, +2.8] 跨过零。这正是论文说的「更便宜就采纳」，设置变了，结果没有可靠地变好。

[![终端输出：种子 919127 本地重跑（r24）的留出集结果与审计，以及和提交的 c24 的逐领域对比](/assets/self-improving-agents-improve-at-improving/seed-rerun-terminal.webp)](https://github.com/MMWilliams/rsi)

*图：种子 919127 的本地重跑结果与审计，以及和提交的运行（c24）的逐领域对比。*

Waiting for Gödel 没有公开代码，它的实验要调用 5 个商用或开源大模型，本文没有重跑。Hyperagents 的消融同样需要模型 API，这里只核对了仓库里的提示原文。

## 同一周的其他证据

- **Improving the Improver**（arXiv:2612.14010，12 月 8 日，CMU）。在网页搜索 agent 上问同一个问题：创建者既改执行者的 harness 也改自己，每一代创建者都在同样条件下去改同一个参考执行者。3 个基准、3 个模型、8 代下来，进化后的创建者能超过初始的，但收益不累积：BrowseComp-Plus 上第 1 代的准确率能力已经追平第 8 代；DeepSearchQA 测试集上没有一代的 F1 能力超过第 0 代；WideSearch 上第 8 代高于第 0 代，只比首末两代会以为递归改进成功了。共进化确实让执行者找证据更准，BrowseComp-Plus 的证据召回从固定创建者时的 82.3% 升到 92% 以上。[3]
- **自训练环的荟萃分析**（arXiv:2612.14864，12 月 9 日）。系统综述了在可验证数学和编程基准上「模型采样、筛选、再训练」的权重更新环，从 55 项研究里提取 720 条结果序列。多轮环把答对的对数几率提高 0.35（95% 区间 0.24 到 0.45），单轮 0.18，在线强化学习 0.63，所有预测区间都包含变差。逐轮看，增量在缩小，平均轨迹没有加速；很少有研究报告算力对等的对照。[4]

<figure class="not-prose my-6"><svg viewBox="0 0 700 396" role="img" aria-label="自训练环多跑几轮：每轮增量在缩，没有加速" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:700px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah3" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">自训练环多跑几轮：每轮增量在缩，没有加速</text><text x="14" y="50" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">相对第 0 轮的对数几率比</text><line x1="80" y1="290.0" x2="640" y2="290.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="294.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.00</text><line x1="80" y1="235.0" x2="640" y2="235.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="239.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.25</text><line x1="80" y1="180.0" x2="640" y2="180.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="184.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.50</text><line x1="80" y1="125.0" x2="640" y2="125.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="129.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.75</text><line x1="80" y1="70.0" x2="640" y2="70.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="74.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1.00</text><text x="80.0" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">0</text><text x="210.2325581395349" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">1</text><text x="340.4651162790698" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">2</text><text x="470.69767441860466" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">3</text><text x="600.9302325581396" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">≥4</text><line x1="80" y1="290" x2="640" y2="290" stroke="currentColor" stroke-opacity="0.5" stroke-width="1"/><text x="360.0" y="326" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">轮次</text><polyline points="80.0,290.0 210.2,239.4 340.5,188.8 470.7,138.2 600.9,87.6" fill="none" stroke="#64748b" stroke-width="1.8" stroke-dasharray="6 4"/><text x="594.9302325581396" y="79.6" font-size="11" text-anchor="end" font-weight="normal" fill="#64748b" fill-opacity="1">0.92</text><polyline points="80.0,290.0 210.2,239.4 340.5,224.0 470.7,217.4 600.9,210.8" fill="none" stroke="#f59e0b" stroke-width="2.6"/><line x1="210.2325581395349" y1="259.2" x2="210.2325581395349" y2="219.6" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="210.2325581395349" cy="239.4" r="5" fill="#f59e0b"/><text x="219.2325581395349" y="255.4" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.23</text><line x1="340.4651162790698" y1="246.0" x2="340.4651162790698" y2="202.0" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="340.4651162790698" cy="224.0" r="5" fill="#f59e0b"/><text x="349.4651162790698" y="240.0" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.30</text><line x1="470.69767441860466" y1="250.4" x2="470.69767441860466" y2="182.2" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="470.69767441860466" cy="217.39999999999998" r="5" fill="#f59e0b"/><text x="479.69767441860466" y="233.39999999999998" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.33</text><line x1="600.9302325581396" y1="250.4" x2="600.9302325581396" y2="173.39999999999998" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="600.9302325581396" cy="210.8" r="5" fill="#f59e0b"/><text x="609.9302325581396" y="226.8" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.36</text><line x1="80" y1="342" x2="106" y2="342" stroke="#f59e0b" stroke-opacity="0.9" stroke-width="2.6"/><text x="114" y="346" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">离散环汇总的平均变化（95% 区间）</text><line x1="410" y1="342" x2="436" y2="342" stroke="#64748b" stroke-width="1.8" stroke-dasharray="6 4"/><text x="444" y="346" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">若每轮增量不变（t × 第 1 轮）</text><text x="10" y="388" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">数据：arXiv:2612.14864 表 4（离散环，至少报告两轮的序列）；虚线是论文图 10 的参照形状。</text></svg></figure>

*图：自训练环逐轮的平均变化，和「每轮都涨得一样多」的参照线。*

- **Verification Plateau 与 RVD**（arXiv:2612.12902，12 月 8 日）。求解器越进化，候选池里有正确轨迹的比例越高，最终选中的准确率却跟不上，AppWorld 上两者差距十轮里从 8.7 拉大到 23.8 个点。作者用提交后的执行和测试证据训练轻量验证器，在同一批候选池上比提示选择器高 4.7（AppWorld）和 4.1 个点（LiveCodeBench）。卡住的又是「选」而不是「生成」。[5]
- **HER-Bench**（arXiv:2612.09903，12 月 6 日）。agent 从规格写出另一个研究 agent 的 harness，迭代后自选最好版本。164 个任务来自 37 篇 ICLR 2025 论文，7 个构建者的自选版本都赢过初始版本，平均分从 0.54 升到 2.08（满分 4），代码公开。[6]
- **RSI Bench**（Scale Labs，12 月 2 日）。45 个 AI 研发任务，按隐藏测试上补上基线到理论最好之间多少差距打分。13 个前沿模型里最好的 GPT-6.2 Astra 平均补上 29.7%，预训练类任务没有模型超过 6.2%。它测的是能不能改进 AI 研发系统，还不是改进之后会不会更会改进。[7]
- **Anthropic 工作论文**（12 月 10 日）。几位经济学家用一个 RSI 经济模型解读 Anthropic 版 Epoch 能力指数（AECI）最近的加速：今天约 186，在他们考察的情形里有 69% 到 2028 年底超过 300。它从能力轨迹反推反馈强度，正是 Waiting for Gödel 认为不够用的测法。[8]

## 上期的悬案

SealedLoop 仍停在 `ce76572`，训练脚本还是「coming soon」；Which Failure 仍是 `7088cf4`；Resolution Hypothesis 和 ELITE 仍没有代码；FlashEvolve 的仓库地址仍然打不开；BranchCert 仍是 `2638146`，GEPA（v0.1.4）和 OpenEvolve（v0.4.1）的主干上都没看到类似的验收门。OpenEvolve 12 月 10 日在示例里加了 ALE-Bench harness，按 token 计价重跑上期那组对比容易了一些。SkillOpt-Lite 仍是 `4cb4eee`。

## 我的判断

这一周的几篇放在一起，说的是同一件事：现在的自改进环，「自我」的部分在工作，「递归」的部分还没出现。agent 改自己的 harness 能把任务分改上去，种子 agent 能把自己的状态越养越好，自训练环每一轮都有收益；但只要把「改进者有没有变强」单独拿出来量，信号就变得很弱，或者在一句提示、一组对照面前缩回去。

我觉得 Waiting for Gödel 最有用的贡献是那把尺子，而不是那个否定的结论。「固定靶子、换编辑者」这个设计不依赖 harness，权重、训练配方、甚至硬件都能套上去。作者也说明，只改 harness 只是第一个测试，结果既不证明更广的自我改进安全，也不证明它不可能。一个更会挑改动的编辑者，大概需要能改自己的权重，或者至少能自己找瓶颈、设计实验。真到那一步，这把尺子正好用得上。

种子 agent 的价值在另一头：它示范了怎么老实地报告一个自改进系统。预注册的规则逼作者撤回了自己最想要的主张，论文最后附了主张表和对自己仓库的审计。前三期反复碰到验收被钻空子，这篇的做法是先把判定规则写死，再让数据说话。

还有 Hyperagents 那一句提示：消融对照若没拿到环境里本就有的信息，量出的「自改进收益」可能只是「会不会去找」。

下周继续跟：Waiting for Gödel 的代码会不会放出；种子 agent 那 1 次「更好」的采纳有没有复现；Improving the Improver 和 HER-Bench 的仓库；以及上面那几桩悬案。

[^1]: 15 个值按论文 Figure 4 右侧标注读出：Polyglot 依次为 +0.008、+0.022、−0.036、+0.040、+0.018；Terminal-Bench 2.0 为 +0.012、−0.047、+0.057、+0.010、+0.012；ARC-AGI-3 为 +0.012、+0.003、−0.023、+0.009、+0.012（列顺序为 Kimi K3.1 Pro、Kimi K3、GLM 5.3 Flash、Sonnet 5.5、Opus 5.5）。平均值是按这 15 个数算的，论文本身没有报这个平均。

[^2]: token 的组数按论文 Figure 5 的柱高判断；Hyperagents 三种提示下的分数是从 Figure 6 的中位数曲线上读的近似值，论文正文没有给出具体数字。

[^3]: 仓库的 `.gitattributes` 写的是 `* -text`，让检出的字节在所有系统上都和提交时一致，这样冻结文件的哈希在 Windows 上也成立；代价是在 Linux 上重新生成的文件换行不同。浮点差异出现在 `analysis/review002-arms.json` 和 `analysis/review002-second-draw.json`。

## 参考来源

1. Surina, Foster, Kirsch, Hughes, *Waiting for Gödel: Do Self-Improving Agents Improve at Improving?*, arXiv:2612.06167，2026-12-03：<https://arxiv.org/abs/2612.06167>；博客：<https://inherentlabs.ai/research/waiting-for-godel>；作者串帖：<https://x.com/AnjaSurina/status/2128872532161814638>
2. Williams, *A Seed Agent That Improves Its Own State: Guidance and Invention Across Seven Areas, with a Ten-Seed Replication and Preregistered Ablations*, arXiv:2612.12330，2026-12-08：<https://arxiv.org/abs/2612.12330>；代码：<https://github.com/MMWilliams/rsi>（commit `5b34300`）
3. Lu, Yang, Ao, *Improving the Improver: Does Recursive Harness Improvement Emerge in Web Search Agents?*, arXiv:2612.14010，2026-12-08：<https://arxiv.org/abs/2612.14010>
4. Garrido-Merchán, *Recursive Self-Improvement of Large Language Models: A Meta-Analysis*, arXiv:2612.14864，2026-12-09：<https://arxiv.org/abs/2612.14864>
5. Zhang et al., *When Solver Progress Outruns Selection in Self-Evolving Agents*, arXiv:2612.12902，2026-12-08：<https://arxiv.org/abs/2612.12902>
6. *HER-Bench: Can Agents Build and Evolve a Research Agent Harness?*, arXiv:2612.09903，2026-12-06：<https://arxiv.org/abs/2612.09903>；代码：<https://github.com/kekekawaii2839/her-bench>
7. Yi, Gosai, *Introducing RSI Bench: Measuring Whether AI Agents Can Improve Themselves*, Scale Labs，2026-12-02：<https://labs.scale.com/blog/rsi-bench>
8. Jones et al., *Recursive self-improvement and the pace of AI progress*, Anthropic 工作论文，2026-12-10：<https://www.anthropic.com/research/working-papers/2026-04>
9. Hyperagents 公开仓库：<https://github.com/facebookresearch/HyperAgents>（commit `59a68f6`），`meta_agent.py`
10. 站内：[自进化 agent 综述](/cn/blog/self-evolving-agents-survey-2026/)、[递归自我改进综述](/cn/blog/rsi-recursive-self-improvement-survey-2026/)、[第一期：自进化 agent 卡在验收](/cn/blog/agent-evolution-resolution-hypothesis-elite/)、[第二期：自进化 skill 卡在哪](/cn/blog/self-evolving-skills-stall-sealed-judge/)、[第三期：进化搜索值不值它的 token](/cn/blog/evolution-vs-refinement-token-budget/)

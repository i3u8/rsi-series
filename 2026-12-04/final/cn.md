---
title: "进化搜索值不值它的 token：同一笔预算下，反复改一个程序赢了带档案的进化"
seoTitle: "AlphaEvolve 式进化搜索值不值：FlashEvolve 的 token 对等实验、编码 agent 改求解器与 BranchCert 验收"
description: "RSI 前沿第三期。arXiv:2611.40326 用同一本 token 账比较程序搜索，在 ALE-Bench 40 题上，反复修改一个程序比 ShinkaEvolve 式的档案进化高 140 分，比 OpenEvolve 高约 200 分。arXiv:2611.36339 让编码 agent 直接改成熟求解器，TSP 上最好的改进和把种群从 300 改成 100 一样好。arXiv:2611.41181 的 BranchCert 只读约五分之一的分数表就做出验收判决，GEPA 式三题小批量门在重放中 57.8% 的时候接受了不合格的候选。本文重跑了后两篇的公开代码和数据，并用 OpenEvolve 默认配置量了档案在提示里的占比。"
pubDate: 2026-12-04T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "algorithm-discovery"]
lang: "zh"
series: rsi
---

**结论先说：** 这一周最值得看的三项工作，都在算自我改进环的账。Rutgers 等机构的 token 对等研究把每一次模型调用都记进同一本账，发现在 ALE-Bench 40 道题、每题 600k token 的预算下，反复修改一个程序的搜索比 ShinkaEvolve 式的档案进化高 140 分，比 OpenEvolve 高约 200 分；档案让每个被测程序更贵，而且每测一个程序涨得更少。[1] 南方科技大学的研究让 Codex、Kimi-code 等编码 agent 直接改人写的成熟求解器，PFSP 上确实改出了新的搜索机制，TSP 上最好的改进却和「把种群从 300 改成 100」一样好。[2] 港科大等机构的 BranchCert 解决的是验收那一步：只读约 19.4% 的分数表就做出判决，没有一次判错，而三题小批量门在同一批记录上 57.8% 的时候留下了不合格的候选。[3] 后两篇公开了代码和数据，下文的重跑结果都来自它们；第一篇的代码地址目前打不开。

| | 改的是什么 | 谁来验收 | 进步是不是真的 |
| --- | --- | --- | --- |
| Is Evolution Worth Its Tokens?（arXiv:2611.40326，11 月 30 日） | 不改模型，比较同一笔 token 怎么花：写新程序、带档案进化、还是反复修改 | 隐藏测试用例，按基准官方规则打分；预测在每批实验前提交 | 修改类的领先在 ALE-Bench 上成立，在 CO-Bench 和新比赛上对 best-of-N 分不开 |
| How Good Are Coding Agents at AAD?（arXiv:2611.36339，11 月 26 日） | 编码 agent 自己挑地方改整套求解器 | 冻结后的程序在没见过的大实例上重跑 | PFSP 上是真的机制改进；TSP 上的大涨分基本是参数 |
| BranchCert（arXiv:2611.41181，11 月 30 日） | 不改搜索，改「这一轮留不留候选」的判决方式 | 任何时刻停下都有效的置信序列，以完整分数表为准 | 省读量是真的；它只回答「在这批题上更好吗」，不管题本身有没有捷径 |

如果你在跑 AlphaEvolve、OpenEvolve 这类程序搜索，这周能直接拿去用的有四条：

1. 预算按 token 记，包括不写程序的调用。看每个被测程序花了多少 token，再看每个程序涨了多少分。
2. 先跑一个便宜的对照：从题面出发、每轮只带最好程序和最近一次失败的反复修改。它赢不了，档案才算值。
3. 给成熟求解器报涨分之前，先把关键参数调一遍当对照，再看代码到底改了什么。
4. 「留不留」不要靠三道题的小批量决定。用共享父程序那一行、按随机顺序读、能随时停的检验。

站内的[自进化 agent 综述](/cn/blog/self-evolving-agents-survey-2026/)用一节讲「归档加搜索为什么比爬山强」，依据是 DGM 和 AlphaEvolve 在可执行评测上的结果。这周的证据给这句话加了一个条件：比较时要按 token 算钱。前两期讲的是验收不可靠（[第一期](/cn/blog/agent-evolution-resolution-hypothesis-elite/)、[第二期](/cn/blog/self-evolving-skills-stall-sealed-judge/)），这一期讲搜索本身值多少，以及验收能省多少。

## 同一笔 token，三种花法

程序搜索的环大家都熟：模型写一个程序，在公开用例上跑，拿到分数和报错，再改。FunSearch、AlphaEvolve、OpenEvolve、ShinkaEvolve 都在这个环外面套了一个程序档案，每次让模型改动时，提示里除了父程序，还要放几份档案里的「灵感程序」。

问题是这些系统报预算的单位不统一，有的报代数，有的报小时，有的报美元，作者对比的系统里没有一个报 token。[1] 于是论文做了一本账：每道题一本，记下每一次调用的输入、输出和推理 token，包括写笔记、查新颖性这类不产出程序的调用；每个程序还盖上「返回时已花多少」的戳。这样跑一次就能读出任意更小预算下的成绩，也能算出一个关键量：每个被测程序的 token 价格，也就是预算除以预算内测过的程序数。

[![论文 Figure 1：(a) 同一笔 token 的两种花法，best-of-N 测很多程序但从不修改，档案进化的每个程序因为大提示和辅助调用而很宽；(b) FlashEvolve 用短的可重启修改，复用最好程序，卡住就停，失败就换策略](/assets/evolution-vs-refinement-token-budget/flashevolve-fig1-two-ways.webp)](https://arxiv.org/abs/2611.40326)

*图：论文 Figure 1。每个格子是一个被测程序，宽度是写它花的 token。*

三种花法的差别在图里一眼就能看出。best-of-N 每次调用写一个新程序，600k token 能测 96 个，但没有一个被改过。档案进化每次提示都带着父程序和灵感程序，作者照默认配置移植的 ShinkaEvolve 里，灵感程序占了提示的将近一半，600k 只测得了 27 个。[1] 论文自己的探针叫 FlashEvolve：每次提示最多带两个程序，当前最好的那个和最近一次没改好的那个，再加上公开用例上的逐例状态和报错；没有档案。后面的尝试从最好程序出发，连续两轮没进步就停，从最好程序出发的尝试没改出新高，下一次就重启，要求换一种算法。这些规则只读公开结果，不需要额外调用模型。

档案有多贵，OpenEvolve 自己的提示就能说明。用 OpenEvolve v0.4.1 的默认配置和 `PromptSampler`，档案里放 Agentic-AAD 公开的七个真实 PFSP 求解器，拼一次提示，不用调模型就能看到：默认配置放进 3 个最好程序、2 个多样程序和灵感程序，连同父程序，7 份代码全文都在提示里。

[![终端输出：OpenEvolve v0.4.1 默认配置 num_top_programs 3、num_diverse_programs 2；父程序 5,957 token；默认提示 17,278 token，不放档案程序时 6,377 token，档案占提示的 63.1%；7 份程序代码全部原样出现在提示里](/assets/evolution-vs-refinement-token-budget/openevolve-prompt-price.webp)](https://github.com/algorithmicsuperintelligence/openevolve/tree/v0.4.1)

*图：用 OpenEvolve v0.4.1 默认配置拼出的一次提示，token 用 tiktoken o200k 估算。*

一次提示 17,278 token，其中 63.1% 是档案。[4] 这个比例随程序长度和配置变化，论文在 ShinkaEvolve 移植版上测到的是「将近一半」。不管具体多少，档案里的每份代码在每次调用里都要重新付一次钱。

## 结果：改得多的赢了，测得多的没赢

预注册的第四批实验用 Claude Sonnet 4.6、每题 600k token、ALE-Bench 官方的 5 个公开用例和官方评分规则，每种搜索跑 3 次。FlashEvolve 比 ShinkaEvolve 移植版高 140 分（40 题里赢 27 题，Holm 校正后 p = 0.002），比 best-of-N 高 116 分（赢 29 题，p = 0.014）。只从题面出发、每次尝试独立的「独立修改」更高：比两者各高 158 和 133 分。第五批加进 OpenEvolve v0.4.1 的移植版，它每题测 26 个程序，按作者的评分比 FlashEvolve 低 194 分、比独立修改低 207 分，40 题里分别输了 35 题和 36 题。[1]

[![论文 Table 1：第四批预注册实验里，best-of-N 1426、ShinkaEvolve 移植版 1402、顺序修改 1458、AIDE 1429、独立修改 1560、FlashEvolve 1542；第五批 OpenEvolve 移植版 1411（作者评分）对 FlashEvolve 1605](/assets/evolution-vs-refinement-token-budget/flashevolve-table1.webp)](https://arxiv.org/abs/2611.40326)

*图：论文 Table 1。Prog. 列是每题测过的程序数。*

<figure class="not-prose my-6"><svg viewBox="0 0 700 390" role="img" aria-label="同样 600k token：测得多不等于分高，改得多才高" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:700px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah1" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">同样 600k token：测得多不等于分高，改得多才高</text><text x="14" y="46" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">AtCoder 表现分（官方规则，5 个公开用例）</text><line x1="80" y1="269.09090909090907" x2="660" y2="269.09090909090907" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="273.09090909090907" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1400</text><line x1="80" y1="216.8181818181818" x2="660" y2="216.8181818181818" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="220.8181818181818" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1450</text><line x1="80" y1="164.54545454545456" x2="660" y2="164.54545454545456" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="168.54545454545456" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1500</text><line x1="80" y1="112.27272727272728" x2="660" y2="112.27272727272728" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="116.27272727272728" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1550</text><line x1="80" y1="60.0" x2="660" y2="60.0" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="64.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1600</text><text x="80.0" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">0</text><text x="185.45454545454544" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">20</text><text x="290.9090909090909" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">40</text><text x="396.3636363636363" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">60</text><text x="501.8181818181818" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">80</text><text x="607.2727272727273" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">100</text><line x1="80" y1="290" x2="660" y2="290" stroke="currentColor" stroke-opacity="0.5" stroke-width="1"/><text x="370.0" y="328" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">每题测试的程序数</text><circle cx="586.1818181818181" cy="241.9090909090909" r="6" fill="#ef4444"/><text x="578.1818181818181" y="231.9090909090909" font-size="11.5" text-anchor="end" font-weight="normal" fill="#ef4444" fill-opacity="1">Best-of-N（只写不改）  1426</text><circle cx="222.36363636363637" cy="267.0" r="6" fill="#ef4444"/><text x="232.36363636363637" y="283.0" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">ShinkaEvolve 移植版（带档案）  1402</text><circle cx="269.8181818181818" cy="208.45454545454544" r="6" fill="#3b82f6"/><text x="279.8181818181818" y="200.45454545454544" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">顺序修改  1458</text><circle cx="327.8181818181818" cy="238.77272727272728" r="6" fill="#3b82f6"/><text x="337.8181818181818" y="254.77272727272728" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">AIDE  1429</text><circle cx="364.72727272727275" cy="101.81818181818181" r="6" fill="#3b82f6"/><text x="374.72727272727275" y="105.81818181818181" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">独立修改  1560</text><circle cx="296.1818181818182" cy="120.63636363636365" r="6" fill="#3b82f6"/><text x="286.1818181818182" y="110.63636363636365" font-size="11.5" text-anchor="end" font-weight="normal" fill="#3b82f6" fill-opacity="1">FlashEvolve  1542</text><circle cx="86" cy="344" r="6" fill="#3b82f6"/><text x="98" y="348" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">修改类</text><circle cx="266" cy="344" r="6" fill="#ef4444"/><text x="278" y="348" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">不修改或带档案</text><text x="10" y="372" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">数据：ALE-Bench 40 题，Claude Sonnet 4.6，预注册第四批，每种搜索 3 次运行的均值（arXiv:2611.40326 表 1）。</text></svg></figure>

*图：把 Table 1 第四批的程序数和得分画在一起。*

把程序数和得分放在一张图上，规律很清楚：测得最多的 best-of-N 不在上面，带档案的移植版测得最少也不在上面，上面那一簇全是修改类。论文的解释分两半。一半是价格：第三批里移植版花 480k token 才测完前 20 个程序，FlashEvolve 只花 298k。另一半是收益：给移植版翻倍到 1.2M token，它测了 47 个程序，比 FlashEvolve 在 600k 内测的 39 个还多，仍然低 108 分。[1] 档案带来的不只是贵，每个程序带来的进步也更少。

更有意思的是消融。FlashEvolve 相对独立修改加的那几条规则，没有一条能单独分出差别：从最好程序出发只领先 41 分，五次运行分辨不出来；耐心和重启规则也一样；笔记被下一次尝试采纳了 39% 到 54%，去掉笔记分数不降。真正起作用的是「修改」这件事本身。反馈的文字倒是有用：只给有效用例数和总分、不给逐例状态和报错时，把部分失败的程序一轮修到全过的比例从 52% 掉到 36%，虽然 600k 时最终分数分不出差别。[1]

局限作者写得很直白，我挑三条最要紧的：

- 对 best-of-N 的领先只在 ALE-Bench 上显著。在 36 道 CO-Bench 题上只高 4.6 分，在模型知识截止之后举办的 10 场新比赛上只高 2.3 分，都分不开；换 GPT-5.2 或 Gemini 3 Flash 时单个模型上也分不开。合并三套基准 84 道题后才显著，0.65 个题内标准差。
- 在官方规则、5 个用例的设定下，领先主要来自开发时用过的 10 道题：那 10 道题上领先 260 分，其余 30 道只领先 67 分（p = 0.17）。
- 档案进化用的是作者自己的移植版，ShinkaEvolve 是 v0.0.7 默认配置，加倍预算还能再涨 54 分。ShinkaEvolve 11 月 13 日已发 v0.0.8。论文给的代码仓库 `WujiangXu/flashevolve` 目前返回 404，FlashEvolve 本身还没法重跑。

所以准确的说法是：在按 token 计价、从题面冷启动的设定下，带档案的进化没有证明自己值这个价，反复修改至少一样好。它没有否定 AlphaEvolve 的那些发现，那些结果用的是大得多的预算和很强的起点程序。

## 换成会自己挑地方改的编码 agent

第二篇换了一个问法：不给 agent 固定的进化流程，也不指定要改哪个函数，直接把一个人写了很多年的求解器代码库交给通用编码 agent，看它能改出什么。南方科技大学的团队选了五个组合优化问题：置换流水车间调度（PFSP）、21,215 到 47,608 个城市的旅行商问题（TSP），以及 ROADEF/EURO 2018、2020、2022 三届工业挑战赛。参赛的是 Codex（GPT-6-Astra）、Kimi-code（KIMI-K3）、Zcode（GLM-5.3）和 DeepSeek Harness（DeepSeek-V4-Flash），对照是固定流程的 ReEvo 和 OpenEvolve，以及人写的参考求解器。[2]

[![论文 Figure 1：统一实验框架，agent 在只读得到训练实例和检查器的隔离工作区里开发，冻结后的程序在留出的大实例上独立测试；改进现有算法和从零开发两种任务只差给不给初始代码](/assets/evolution-vs-refinement-token-budget/aad-fig1-framework.webp)](https://arxiv.org/abs/2611.36339)

*图：论文 Figure 1。开发和测试完全分开，agent 看不到留出实例。*

验收在这里很干净。agent 只拿到题面、训练实例和检查器，交出的程序冻结以后，在更大的留出实例上按固定时间预算重跑。PFSP 是 300 到 800 个工件的 180 个实例，每个跑 10 次；TSP 是 21 个实例，最少 21,215 个城市，每个跑 10 次、每次一小时。[2]

PFSP 上，四个 agent 把人写的迭代贪心（IG）从 2.05% 的平均差距降到 0.45% 到 1.08%；同样用 DeepSeek，OpenEvolve 到 0.91%，比 DeepSeek Harness 的 1.08% 还好。从零写的三个求解器更狠，留出集平均差距 −0.46% 到 −0.22%，也就是比基准给的上界还好。论文翻了代码：GPT 加了自适应破坏和延迟接受，GLM 同时改了邻域评估、强化、扰动和接受准则，这些是真的机制改动。[2]

TSP 是另一回事。人写的 GA-EAX 默认种群 300，留出集平均差距 2.24%。四个 agent 都把它降到 0.014% 到 0.073%，看起来是两个数量级的进步。但作者加了一个对照：只把种群从 300 改成 100，什么代码都不动，差距是 0.014315%，比最好的 Kimi-code 的 0.014367% 还低一点。[2]

[![论文 Table 6：TSP 留出集 21 个实例，EAX 种群 300 平均差距 2.240530%，种群 100 为 0.014315%；OpenEvolve 0.041151%；Kimi-code 0.014367%，DeepSeek Harness 0.020342%，Zcode 0.051087%，Codex 0.073410%](/assets/evolution-vs-refinement-token-budget/aad-table6-eax-population.webp)](https://arxiv.org/abs/2611.36339)

*图：论文 Table 6。第二行是只改种群的人工对照。*

这个对照为什么能打平，看代码就明白。仓库里的运行脚本 `problems/tsp/runtime/run_eax.py` 给每个 agent 的程序指定了种群：Kimi 在超过 14,000 个城市时从 100 起步，每次重启后按剩余时间往上调，上限 300；DeepSeek 和 GPT 用 100；只有 GLM 保持 300，但初始化用掉一成预算时就停下，种群缩成已生成的个数（至少 40）。去掉空白差异后，四个 agent 对 EAX 的 C++ 源码只新增了 19 到 202 行，集中在交叉打分里熵的指数、阶段切换和重启上限。四个 agent 都保留了 EAX 交叉这个核心机制。[2][5]

TSP 这一半按论文的一小时预算，在留出实例 irx28268（28,268 个城市）上重跑了 6 个程序，种子 1111，全部跑满 3,600 秒，检查器全部通过。相对已知最好长度 72,607，本地差距是：种群 300 为 0（长度 72,607），种群 100 为 0.0041%（72,610），Kimi-code 和 DeepSeek Harness 同为 0.0041%，Codex 为 0.0055%（72,611），Zcode 也到了 72,607。论文在同一实例上的 10 次均值是：种群 300 为 2.1166%，种群 100 为 0.0059%，四个 agent 从 0.0055% 到 0.1397%。[^2] 这一颗种子上，种群 300 也撞上了最好值，没有再现均值里 2.12% 对 0.006% 的分界。单次运行解释不了 21 个实例的均值，种群效应仍以论文 Table 6 为准。

[![终端输出：Agentic-AAD，TSP 留出实例 irx28268，种子 1111，每个程序 3,600 秒，6 次全部通过检查器；长度分别为种群 100：72,610，种群 300：72,607，Kimi 和 DeepSeek：72,610，Zcode：72,607，Codex：72,611；已知最好值 72,607](/assets/evolution-vs-refinement-token-budget/aad-tsp-irx28268-rerun.webp)](https://github.com/Antoniano1963/Agentic-AAD)

*图：用公开的冻结求解器重跑 TSP 留出实例 irx28268。*

PFSP 那一半可以在本地缩小复现。取 300 工件、20 台机器的 10 个留出实例，按论文的 0.06·n·m 秒（每次 360 秒），每个实例跑一个种子，结论和论文一致：OpenEvolve 和三个 agent 改过的 IG、GLM 从零写的求解器，10 个实例上全部赢了人写的 IG，ReEvo 只赢 4 个。[^1] 平均差距依次是：人写 IG 1.464%，ReEvo 1.428%，DeepSeek Harness 0.567%，OpenEvolve 0.479%，Zcode 0.368%，Codex 0.282%，GLM 从零写的 −0.121%。论文在同样 10 个实例上的 10 次均值是 1.644%、1.717%、0.948%、0.682%、0.396%、0.518%、−0.084%。本地的数整体偏低，Codex 和 Zcode 的名次对调了，但分界没变：agent 的改动明显好过人写的 IG，ReEvo 没有。

[![终端输出：Agentic-AAD 3174b58，PFSP 留出集 VFR300_20 共 10 个实例，每次 360 秒、一个种子，70 次运行全部通过检查器；平均差距 IG 1.464%、ReEvo 1.428%、OpenEvolve 0.479%、DeepSeek Harness 0.567%、Codex 0.282%、Zcode 0.368%、Zcode 从零写 −0.121%，除 ReEvo 4/10 外都在 10/10 个实例上赢 IG；右列为论文 10 次均值](/assets/evolution-vs-refinement-token-budget/aad-pfsp-heldout-rerun.webp)](https://github.com/Antoniano1963/Agentic-AAD)

*图：用 Agentic-AAD 公开的冻结求解器重跑 PFSP 留出集的一组实例。*

## 验收这一步也有账：BranchCert

前两篇算的是搜索的钱。环里还有另一笔钱：每一轮要把候选程序和当前程序（父程序）都在一批任务上打分，才能决定留哪个。全量打分最稳也最贵，小批量打分便宜但容易判错。GEPA 的默认做法就是在 3 道题的小批量上比父程序和候选，候选严格更好才收。

BranchCert 的做法是只读一部分分数表，但让判决在任何时候停下都有效。具体做三件事。第一，所有候选和父程序按同一个随机顺序读任务，父程序那一行只付一次钱，读过的任务就是一个均匀随机样本。第二，用无放回抽样的置信序列给每个候选和父程序的配对差加区间，区间一旦能下结论就停，结论只有三种：接受某个候选、没有更好的、预算用完未决。第三，增强版 Σ+H 在本轮开始前，用前几轮已经付过钱的分数预测每个候选在每道题上的差，只对预测之外的残差下注。预测是事先固定的，所以不管准不准，保证都还在；预测准，读得就少。[3]

在 6 条 Qwen3.5-9B 改写自己系统提示的链上，Σ+H 平均读 19.4% 的分数表就判完每一轮，没有一次判错；只用最坏情况界的精确证书要读 39.9%。作者把 GEPA 的规则加上一个对照小批量后重放：三题小批量门在 384 次里 57.8% 错误接受，小批量加到 10 题、30 题，错误接受反而升到 78.6% 和 77.1%。GEPA 的完整流水线不会错误接受，但在 56 次本该接受的运行里有 40 次判了「没有更好的」，因为合格的候选先被小批量刷掉了。[3]

<figure class="not-prose my-6"><svg viewBox="0 0 700 344" role="img" aria-label="验收门读了多少分数，又判错了多少" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:700px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah3" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">验收门读了多少分数，又判错了多少</text><text x="230" y="52" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">读了整张分数表的比例</text><text x="440" y="52" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">判错的比例</text><text x="10" y="79" font-size="12" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="0.95">BranchCert-Σ+H</text><rect x="230" y="66" width="147.2576" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="383.2576" y="79" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">19.4%</text><text x="446.0" y="79" font-size="11.5" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.0%</text><text x="10" y="109" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">GEPA 流水线†</text><rect x="230" y="96" width="136.7392" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="372.7392" y="109" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">18.0%</text><rect x="440.0" y="96" width="19.79173" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="465.79173000000003" y="109" font-size="11.5" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">10.4%</text><text x="10" y="139" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">固定随机子集（同样读量）</text><rect x="230" y="126" width="147.02960000000002" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="383.0296" y="139" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">19.3%</text><rect x="440" y="126" width="32.16149" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="472.16149" y="126" width="7.9167299999999985" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="486.07822" y="139" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">21.1%</text><text x="10" y="169" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">小批量门†，3 题</text><rect x="230" y="156" width="1.824" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="237.824" y="169" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">0.2%</text><rect x="440" y="156" width="109.84375" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="549.84375" y="156" width="6.92702" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="562.77077" y="169" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">61.5%</text><text x="10" y="199" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">小批量门†，10 题</text><rect x="230" y="186" width="4.7348" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="240.7348" y="199" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">0.6%</text><rect x="440" y="186" width="149.42702" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="589.42702" y="186" width="3.95827" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="599.3852899999999" y="199" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">80.7%</text><text x="10" y="229" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">小批量门†，30 题</text><rect x="230" y="216" width="14.44" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="250.44" y="229" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">1.9%</text><rect x="440" y="216" width="146.45827" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="586.45827" y="216" width="1.97923" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="594.4375" y="229" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">78.1%</text><text x="230" y="252" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.55">0–25%</text><text x="440" y="252" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.55">0–100%</text><rect x="240" y="263" width="12" height="10" rx="2" fill="#ef4444" fill-opacity="0.8"/><text x="258" y="272" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">错误接受（留下了不合格的候选）</text><rect x="240" y="281" width="12" height="10" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="258" y="290" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">错误判「没有更好的」（漏掉了合格的候选）</text><text x="10" y="316" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">数据：6 条 Qwen3.5-9B 自改系统提示的链，48 轮各 8 种读取顺序，共 384 次；以完整分数表的结论为准。</text><text x="10" y="330" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">† 作者在 GEPA 的规则上加了对照小批量。本地重放 1,920 次与论文表 2 逐条一致（arXiv:2611.41181）。</text></svg></figure>

*图：同一批记录上，各种验收门读了多少、错了多少。*

用在真正跑起来的环上，差别会累积。同样 108,000 个打分格子的预算，Σ+H 的环在 MATH 测试集上到 92.4%，全量打分的环只来得及跑 4 轮、到 86.5%，三题小批量门的环接受了 22 个候选，其中 18 个不合格，最后比初始提示还低。把 135 个 SWE-bench Verified 提交按时间排成一个「环」，小批量门 26.4% 的时候接受了不合格的 agent，证书在 8,704 次运行里没有判错一次。[3]

这篇的代码和记录都公开，CPU 就能跑。复现脚本跑下来，18 组论文数字逐项比对全部 match，两张完整分数表的物理重执行记录也都 match；GEPA 规则的重放 1,920 次运行与论文记录逐条一致，用时不到一秒。[3]

[![终端输出：BranchCert 快速示例三种证书都接受候选 b，Σ 读 1172/4000 格，Σ+H 读 984 格，精确证书 2502 格；复现脚本 18 组数字全部 match，两张表物理重执行 match；小批量门重放：Σ+H 读 19.4%、正确 100%，三题门读 0.24%、错误接受 57.8%，GEPA 流水线读 18.0%、错误判无更优 10.4%，1920 次记录全部一致](/assets/evolution-vs-refinement-token-budget/branchcert-replay.webp)](https://github.com/ZenAlexa/pay-once-certify-every-round)

*图：BranchCert 公开代码在本地的复现与重放。*

它的边界也要说清。证书只回答「这个候选在这批任务上是否比父程序好出要求的幅度」。上期我们把 SealedLoop 的检验门装到 skill 账本上，它照样放行了 LiveMath 的捷径；BranchCert 也一样，任务池里有捷径，它会很有效率地确认捷径。

## 同一周的其他证据

这一周标题或摘要带「递归自我改进」「自进化」的论文有几十篇，相当一部分是机器人、视频、3D 领域套用同一个环。下面几篇和本期的两笔账直接相关。

- **RSI-Atlas**（arXiv:2611.38294，11 月 27 日）。从 7,317 篇论文里找出 1,236 条「后一篇引用前一篇并指出其局限」的引用链，把链上的一段变成任务，后一篇论文当隐藏参考答案。20 个任务的试点里，Codex 加 GPT-6-Astra 在 12 个任务上超过起点，Claude Code 加 Opus 5 在 10 个上超过。要求降成本的任务，18 份提交里 16 份做到了；要求效果更好的任务，18 份可比提交只有 8 份做到。参考答案比起点好 10% 以上时，8 份里成了 7 份；后一篇只比前一篇好不到 4% 时，6 份一份没成。agent 自己做了消融的两条链上，12 个改进里有 3 个的消融结果和它声称的机制矛盾。[6] 这和 TSP 那张表说的是同一件事：指标涨了，解释不一定对。
- **TAME**（arXiv:2611.40416，11 月 30 日，Tulane）。把各种自改进环的验收规则统一成四个部件：分类容差、对照锚点、平均分余量、评测数据。常用的「和当前版本比」锚点会让损失一点点累积；在 Reasoning Gym 的提示编辑环上，不设锚点时，30 次运行里有 13 次在某个已部署的版本上让一类任务跌出了容差，而平均分一直在涨，只看最终版本发现不了；用起点或历史最好做锚点，30 次里一次都没有。[7]
- **自进化记忆为什么不涨了**（arXiv:2611.39847，11 月 29 日，中科院自动化所）。在三个对话记忆基准上逐题检查，同一个系统不改动重评一次，失败的题目集合就会变，被接受的单步涨分至少一半落在这个噪声里；改动修了目标题，同时弄坏别的题；几轮之后修复数掉到和不改动时答案翻转的水平。加上验证反馈、修复轮和配对验收后，留出集准确率涨 3 到 5 分，运行间波动小很多。[8]
- **Self-Regression-Test**（arXiv:2611.36802，11 月 27 日）。给每个 skill 配一套版本化的回归测试，从过去的轨迹里合成结果、轨迹和反例谓词，改 skill 之前先过测试，不过就修或回滚。四种进化算子、三个基准上，保留准确率高 8.3 到 11.4 分，适应代价 0.8 到 1.5 分，开销约 14%。[9]
- **FantasticML**（arXiv:2612.03329，12 月 2 日）。48 个由领域专家参与把关的机器学习前沿任务，每个任务都先把竞争方法复现到当前最好水平。前沿模型几乎在每个任务上都超过人类最好方法，但专家评审认为多数方法是广而不深，组合现有技巧，没有诊断现有方法为什么不行。[10]

## 上期的悬案

SealedLoop 仓库仍停在 `ce76572`，训练脚本还是「coming soon」。Which Failure 的仓库 11 月 30 日补了引用文件、把中文注释译成英文（HEAD `7088cf4`），arXiv 12 月 2 日出了 v2；这周没看到新方法拿它的账本做基线。Resolution Hypothesis 的项目页仍无代码，ELITE 仍是 v1。TransHarness 11 月 28 日出了 v2，改动主要是引用格式；上期问的重复次数其实 v1 附录里就有：DeepSWE v1.1 上三次独立运行，涨幅 0.0 到 6.2 个百分点，涨幅的 95% 区间是 [−2.4, 8.8]，跨过了零。[11] SkillOpt-Lite 的 main 仍是 `4cb4eee`。OpenEvolve 最新仍是 v0.4.1，GEPA 仍是 v0.1.4。

## 我的判断

站内综述说「归档加搜索比爬山强」，我现在会加一个限定：在按 token 计价、从冷启动出发、预算在几十万 token 这一档时，没有证据说档案值它的价。档案的好处是多样性，坏处是每个提示都变贵；当模型本身已经很会「看报错、改一处」时，多样性能换来的东西被价格吃掉了。AlphaEvolve 那种长时间运行、从强程序起步的设定是另一个区间，这周的证据管不到那里。

第二篇提醒的是另一件事：涨分的来源要拆开看。TSP 上两个数量级的进步，拆开以后是一个参数。这和前两期讲的评测捷径不是一回事，评测没有被钻空子，涨分在留出集上也成立，只是它不是 agent 设计出来的机制。RSI-Atlas 的 3/12 说的也是这个。以后读「AI 改进了某某求解器」的报告，我会先找三样东西：调过参数的人工对照、代码改了哪几行、改动的解释有没有被消融支持。

BranchCert 是这三篇里最能直接用的。如果你的环现在用 GEPA 式的小批量门，可以换成共享父程序行、按随机顺序读取的证书。在作者的六条链上，它读两成左右的分数表就判完每一轮，没有一次判错。它不解决评测本身的问题，但把「判错」从一个被忽视的大头变成了一个能写在纸上的上界。

下周继续跟：FlashEvolve 代码是否放出；有没有人在按 token 计价的设定下重跑 AlphaEvolve 式的长预算搜索；BranchCert 有没有被装进开源的 GEPA 或 OpenEvolve；SealedLoop 训练脚本；Resolution Hypothesis 和 ELITE 的代码。

[^1]: 论文在这 10 个实例上每个跑 10 个种子再取平均。本地只跑了 manifest 里的第一个种子，时间预算同为 0.06·n·m 秒，差距相对 manifest 里的已知最好值（bkr）计算。所以数字不能和论文的 10 次均值一一对应，只用来核对排序和分界。本地没跑 Kimi-code 改进版和另外两个从零写的求解器。

[^2]: 论文 Table 24 是该实例 10 个种子的均值。本地只跑了种子 1111（manifest 未列出种子时的默认值）。已知最好长度 72,607 来自仓库的 `reference_lengths.json`。运行脚本记录的种群与设定一致：对照为 300 和 100，Kimi、DeepSeek、Codex 为 100，Zcode 为 300。

## 参考来源

1. Xu et al., *Is Evolution Worth Its Tokens? A Token-Fair Study of LLM Program Search*, arXiv:2611.40326，2026-11-30：<https://arxiv.org/abs/2611.40326>；论文所列代码地址 <https://github.com/WujiangXu/flashevolve>（截至 2026-12-04 无法访问）
2. Lv, Zhang, Liu, Tang, *How Good Are Coding Agents at Automatic Algorithm Design?*, arXiv:2611.36339，2026-11-26（UTC）：<https://arxiv.org/abs/2611.36339>；代码与冻结求解器：<https://github.com/Antoniano1963/Agentic-AAD>（commit `3174b58`）；数据：<https://huggingface.co/datasets/Antoniano1963G/AAD-Finaltest>
3. Wang et al., *Pay Once, Certify Every Round: Anytime-Valid Verdicts for Self-Improving Programs*（BranchCert）, arXiv:2611.41181，2026-11-30：<https://arxiv.org/abs/2611.41181>；代码与记录：<https://github.com/ZenAlexa/pay-once-certify-every-round>（commit `2638146`）
4. OpenEvolve v0.4.1：<https://github.com/algorithmicsuperintelligence/openevolve/tree/v0.4.1>；默认配置 `configs/default_config.yaml`
5. Agentic-AAD 仓库中的 `problems/tsp/runtime/run_eax.py` 与 `solvers/tsp/improve/*/source/`：<https://github.com/Antoniano1963/Agentic-AAD>
6. Xiao et al., *RSI-Atlas: From Paper Chains to Verified Research Steps*, arXiv:2611.38294，2026-11-27：<https://arxiv.org/abs/2611.38294>
7. Hamm, Zhang, *TAME: A Unified Acceptance Model for Self-Improvement Loops with Statistical Guarantees*, arXiv:2611.40416，2026-11-30：<https://arxiv.org/abs/2611.40416>
8. Fang et al., *Where Self-Evolving Memory Systems Lose Their Gains: Failure Modes of the Evolution Loop*, arXiv:2611.39847，2026-11-29：<https://arxiv.org/abs/2611.39847>
9. Yi et al., *Self-Regression-Test: Persistent Behavioral Contracts for Skill-Evolving Agents*, arXiv:2611.36802，2026-11-27：<https://arxiv.org/abs/2611.36802>
10. Lyu et al., *Fantastic ML Discoveries and Where to Find Them: Expert-Verified Evaluation of Agents at the Frontier of ML Research*, arXiv:2612.03329，2026-12-02：<https://arxiv.org/abs/2612.03329>
11. Xia et al., *TransHarness: From Benchmark Overfitting to Transferable Harness Evolution*, arXiv:2611.33757v2，2026-11-28：<https://arxiv.org/abs/2611.33757>
12. 站内：[自进化 agent 综述](/cn/blog/self-evolving-agents-survey-2026/)、[递归自我改进综述](/cn/blog/rsi-recursive-self-improvement-survey-2026/)、[第二期：自进化 skill 卡在哪](/cn/blog/self-evolving-skills-stall-sealed-judge/)、[SAGE 统计验收门](/cn/blog/sage-statistical-acceptance-gate-self-evolving-skills/)

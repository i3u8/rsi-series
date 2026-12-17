---
title: "進化探索はトークンに見合うか：同じ予算なら、1 つのプログラムを直し続ける方がアーカイブ型の進化に勝った"
seoTitle: "AlphaEvolve 型の進化探索は割に合うか：FlashEvolve のトークン公平比較、コーディングエージェントによるソルバー改良、BranchCert の受け入れ判定"
description: "RSI フロンティア第 3 回。arXiv:2611.40326 は LLM によるプログラム探索を 1 冊のトークン台帳で比べ、ALE-Bench の 40 問で 1 つのプログラムを繰り返し修正する探索が ShinkaEvolve 型のアーカイブ進化を 140 点、OpenEvolve を約 200 点上回ることを示した。arXiv:2611.36339 ではコーディングエージェントが成熟したソルバーを直接改良したが、TSP で最良の改良は個体数を 300 から 100 に変えるだけの対照と同等だった。arXiv:2611.41181 の BranchCert はスコア表の約 5 分の 1 を読むだけで受け入れを判定し、GEPA 型の 3 問ミニバッチゲートは再生実験の 57.8% で不合格の候補を受け入れた。本稿は 2 本目と 3 本目の公開コードとデータを再実行し、OpenEvolve のプロンプトに占めるアーカイブの割合を測った。"
pubDate: 2026-12-04T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "algorithm-discovery"]
lang: "ja"
translatedFrom: "evolution-vs-refinement-token-budget"
series: rsi
---

**結論から：** 今週もっとも役に立つ 3 本は、どれも自己改善ループの勘定をしている。Rutgers を中心とするトークン公平比較は、すべてのモデル呼び出しを 1 冊の台帳に記録した。ALE-Bench の 40 問、1 問 600k トークンの予算で、1 つのプログラムを直し続ける探索は ShinkaEvolve 型のアーカイブを 140 点、OpenEvolve を約 200 点上回った。アーカイブは評価 1 本あたりの値段を上げ、しかも 1 本あたりの伸びが小さい。[1] 南方科技大学の研究は、人が書いた成熟ソルバーを Codex や Kimi-code などのコーディングエージェントに渡した。PFSP では本物の探索機構が加わった。TSP では、最良の改良でも個体数を 300 から 100 に変えるだけの対照と同じくらいだった。[2] 香港科技大学を中心とする BranchCert は受け入れ判定の代金を数える。スコア表の 19.4% を読むだけで判定し、誤判定は一度もない。同じ記録の上で、3 問ミニバッチゲートは 57.8% の確率で不合格の候補を受け入れた。[3] 2 本目と 3 本目はコードとデータを公開しており、以下の再実行はそれを使っている。

| | 何を改善するのか | 誰が受け入れるのか | 進歩は本物か |
| --- | --- | --- | --- |
| Is Evolution Worth Its Tokens?（arXiv:2611.40326、11 月 30 日） | モデルではなく、同じトークンの使い方：新しく書く、アーカイブで進化させる、繰り返し修正する | 隠しテストケースを各ベンチマークの公式ルールで採点。予測は各実験バッチの前に提出 | 修正型の優位は ALE-Bench では成立。CO-Bench と新しいコンテストでは best-of-N と区別できない |
| How Good Are Coding Agents at AAD?（arXiv:2611.36339、11 月 26 日） | コーディングエージェントが自分で場所を選んでソルバー全体を改良 | 凍結したプログラムを未見の大規模インスタンスで再実行 | PFSP では本物の機構改良。TSP の大幅改善は大部分がパラメータ |
| BranchCert（arXiv:2611.41181、11 月 30 日） | 探索ではなく「この回で候補を残すか」の判定方法 | いつ止めても有効な信頼系列。完全なスコア表を正解とする | 読み取り量の節約は本物。「このタスク群で良いか」にしか答えず、タスク自体の抜け穴は扱わない |

AlphaEvolve 型や OpenEvolve 型のプログラム探索を回しているなら、今週すぐ使えるのは次の 4 点だ。

1. 予算はトークンで数える。プログラムを書かない呼び出しも含める。評価した 1 本あたりのトークンを見て、次に 1 本あたりの伸びを見る。
2. まず安い対照を走らせる。問題文から始め、最良プログラムと直近の失敗だけを持たせる繰り返し修正だ。アーカイブがそれに勝てないなら、アーカイブは元が取れていない。
3. 成熟したソルバーの改善を報告する前に、主要パラメータを調整した対照を置き、エージェントが変えた行を読む。
4. 残すか捨てるかを 3 問のミニバッチで決めない。親プログラムの行を共有し、ランダムな順序で読み、いつでも止められる検定を使う。

本サイトの[自己進化エージェントのサーベイ](/ja/blog/self-evolving-agents-survey-2026/)は、DGM と AlphaEvolve を根拠に、アーカイブと探索は山登りより強いと述べた。今週の証拠は条件を 1 つ加える。比較はトークンで値付けすること。[第 1 回](/ja/blog/agent-evolution-resolution-hypothesis-elite/)と[第 2 回](/ja/blog/self-evolving-skills-stall-sealed-judge/)は受け入れ判定の信頼性の話だった。今回は探索の値打ちと、受け入れ判定でどれだけ節約できるかの話だ。

## 同じトークン、3 通りの使い方

プログラム探索では、モデルがプログラムを書き、公開ケースで走らせ、スコアとエラーを読んで直す。FunSearch、AlphaEvolve、OpenEvolve、ShinkaEvolve はこのループをプログラムのアーカイブで包む。修正を頼むプロンプトには、親プログラムとアーカイブ内の「インスピレーション」プログラムが毎回何本か入る。

これらのシステムは予算を世代数、時間、ドルで報告し、著者が比べたシステムのどれもトークンでは報告していない。[1] 論文は 1 問に 1 冊の台帳を作り、すべての呼び出しの入力・出力・推論トークンを記録した。メモや新規性チェックのような、プログラムを生まない呼び出しも含む。各プログラムには、返ってきた時点の消費トークンを記録する。こうすると 1 回の実行を任意の小さい予算で読み直せ、評価 1 本あたりのトークン価格、つまり予算をその予算内で評価した本数で割った値が出る。

[![論文 Figure 1：(a) 同じトークン予算の 2 通りの使い方。best-of-N は多くのプログラムを評価するが一度も修正しない。アーカイブ進化は大きなプロンプトと補助呼び出しのために 1 本ごとの幅が広い。(b) FlashEvolve は短く再開可能な修正を使い、最良プログラムを再利用し、行き詰まれば止め、失敗すれば戦略を変える](/assets/evolution-vs-refinement-token-budget/flashevolve-fig1-two-ways.webp)](https://arxiv.org/abs/2611.40326)

*論文 Figure 1。1 マスが評価された 1 本のプログラムで、幅はそれを書くのに使ったトークン。*

best-of-N は呼び出しのたびに新しいプログラムを書く。600k トークンで 96 本を評価し、1 本も直さない。アーカイブ進化は毎回のプロンプトに親とインスピレーションを載せる。著者が既定設定で移植した ShinkaEvolve では、インスピレーションがプロンプトのほぼ半分を占め、600k で 27 本しか評価できなかった。[1] 論文のプローブ FlashEvolve にはアーカイブがない。プロンプトに載せるのは最大 2 本、現時点の最良と直近の失敗、それにケースごとの状態とエラーだけだ。最良から始めた試みは 2 回続けて伸びなければ止める。新記録が出なければ、次の試みは再スタートし、別のアルゴリズムを求められる。これらの規則は公開結果を読むだけで、追加のモデル呼び出しは要らない。

アーカイブの値段は OpenEvolve 自身のプロンプトでわかる。OpenEvolve v0.4.1 の既定設定と `PromptSampler` で、Agentic-AAD が公開している実在の PFSP ソルバー 7 本をアーカイブに入れてプロンプトを組み立てると、7 本のコードがすべて丸ごと入る。内訳は親、上位 3 本、多様な 2 本、インスピレーションだ。確かめるのにモデル呼び出しは要らない。

[![ターミナル出力：OpenEvolve v0.4.1 の既定値は num_top_programs 3、num_diverse_programs 2。親プログラムは 5,957 トークン。既定のプロンプトは 17,278 トークン、アーカイブのプログラムを除くと 6,377 トークンで、アーカイブがプロンプトの 63.1% を占める。7 本のプログラム本文がすべてそのまま入っている](/assets/evolution-vs-refinement-token-budget/openevolve-prompt-price.webp)](https://github.com/algorithmicsuperintelligence/openevolve/tree/v0.4.1)

*OpenEvolve v0.4.1 の既定設定で組み立てた 1 回分のプロンプト。トークン数は tiktoken o200k による推定。*

このプロンプトは 17,278 トークンで、その 63.1% がアーカイブだ。[4] 割合はプログラムの長さと設定で変わり、論文の ShinkaEvolve 移植版では「ほぼ半分」だった。どちらにしても、モデルはアーカイブ内のプログラムを呼び出しのたびに読み直し、そのたびにトークンを払う。

## 結果：多く直した方が勝ち、多く試した方は勝たなかった

事前登録した第 4 バッチは Claude Sonnet 4.6、1 問 600k トークン、ALE-Bench 公式の公開ケース 5 件と公式採点を使い、探索ごとに 3 回走らせた。FlashEvolve は ShinkaEvolve 移植版を 140 点（40 問中 27 勝、Holm 補正後 p = 0.002）、best-of-N を 116 点（29 勝、p = 0.014）上回った。毎回問題文だけから始める独立修正は、同じ 2 つを 158 点と 133 点上回った。第 5 バッチの OpenEvolve v0.4.1 移植版は 1 問 26 本を評価し、著者の採点で FlashEvolve より 194 点、独立修正より 207 点低く、40 問中それぞれ 35 問と 36 問で負けた。[1]

[![論文 Table 1：事前登録した第 4 バッチで best-of-N 1426、ShinkaEvolve 移植版 1402、逐次修正 1458、AIDE 1429、独立修正 1560、FlashEvolve 1542。第 5 バッチでは OpenEvolve 移植版 1411 に対し FlashEvolve 1605（著者による採点）](/assets/evolution-vs-refinement-token-budget/flashevolve-table1.webp)](https://arxiv.org/abs/2611.40326)

*論文 Table 1。Prog. 列は 1 問あたりに評価したプログラム数。*

<figure class="not-prose my-6"><svg viewBox="0 0 700 390" role="img" aria-label="同じ 600k トークン：たくさん試すより、直し続ける方が高い" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:700px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah1" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">同じ 600k トークン：たくさん試すより、直し続ける方が高い</text><text x="14" y="46" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">AtCoder パフォーマンス（公式ルール、公開ケース 5 件）</text><line x1="80" y1="269.09090909090907" x2="660" y2="269.09090909090907" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="273.09090909090907" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1400</text><line x1="80" y1="216.8181818181818" x2="660" y2="216.8181818181818" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="220.8181818181818" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1450</text><line x1="80" y1="164.54545454545456" x2="660" y2="164.54545454545456" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="168.54545454545456" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1500</text><line x1="80" y1="112.27272727272728" x2="660" y2="112.27272727272728" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="116.27272727272728" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1550</text><line x1="80" y1="60.0" x2="660" y2="60.0" stroke="currentColor" stroke-opacity="0.15" stroke-width="1"/><text x="72" y="64.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1600</text><text x="80.0" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">0</text><text x="185.45454545454544" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">20</text><text x="290.9090909090909" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">40</text><text x="396.3636363636363" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">60</text><text x="501.8181818181818" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">80</text><text x="607.2727272727273" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">100</text><line x1="80" y1="290" x2="660" y2="290" stroke="currentColor" stroke-opacity="0.5" stroke-width="1"/><text x="370.0" y="328" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">1 問あたりに試したプログラム数</text><circle cx="586.1818181818181" cy="241.9090909090909" r="6" fill="#ef4444"/><text x="578.1818181818181" y="231.9090909090909" font-size="11.5" text-anchor="end" font-weight="normal" fill="#ef4444" fill-opacity="1">Best-of-N（書くだけ）  1426</text><circle cx="222.36363636363637" cy="267.0" r="6" fill="#ef4444"/><text x="232.36363636363637" y="283.0" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">ShinkaEvolve 移植版（アーカイブ付き）  1402</text><circle cx="269.8181818181818" cy="208.45454545454544" r="6" fill="#3b82f6"/><text x="279.8181818181818" y="200.45454545454544" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">逐次修正  1458</text><circle cx="327.8181818181818" cy="238.77272727272728" r="6" fill="#3b82f6"/><text x="337.8181818181818" y="254.77272727272728" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">AIDE  1429</text><circle cx="364.72727272727275" cy="101.81818181818181" r="6" fill="#3b82f6"/><text x="374.72727272727275" y="105.81818181818181" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">独立修正  1560</text><circle cx="296.1818181818182" cy="120.63636363636365" r="6" fill="#3b82f6"/><text x="286.1818181818182" y="110.63636363636365" font-size="11.5" text-anchor="end" font-weight="normal" fill="#3b82f6" fill-opacity="1">FlashEvolve  1542</text><circle cx="86" cy="344" r="6" fill="#3b82f6"/><text x="98" y="348" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">修正系</text><circle cx="266" cy="344" r="6" fill="#ef4444"/><text x="278" y="348" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">修正なし・アーカイブ付き</text><text x="10" y="372" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">データ：ALE-Bench 40 問、Claude Sonnet 4.6、事前登録の第 4 バッチ、各探索 3 回の平均（arXiv:2611.40326 表 1）。</text></svg></figure>

*Table 1 第 4 バッチの評価本数と得点を 1 枚に描いたもの。*

いちばん多く試した best-of-N は上にいない。いちばん少ないアーカイブ移植版も上にいない。上の集団はすべて修正型だ。論文の説明は 2 つある。1 つは価格で、第 3 バッチでは移植版が最初の 20 本に 480k トークンを使い、FlashEvolve は 298k だった。もう 1 つは見返りで、1.2M トークンを与えた移植版は 47 本を評価し、FlashEvolve が 600k で評価した 39 本より多かったが、それでも 108 点低かった。[1] アーカイブのプログラムは高くつき、しかも伸びが小さい。

アブレーションは修正そのものを指している。FlashEvolve が独立修正に加えた規則は、どれも単独では差が出なかった。最良から始める規則のリードは 41 点で、5 回の実行で区別できる 47 点の内側だ。メモは 39%〜54% の割合で採用されたが、外しても点は下がらない。修復にはフィードバックの細かさが効く。ケースごとの状態とエラーを渡さないと、独立修正で一部失敗のプログラムを次の 1 回で全件有効にできる割合は 52% から 36% に下がった。ただし 600k 時点の最終得点には差が出なかった。[1]

著者は限界をはっきり書いている。重要なのは次の 3 点だ。

- best-of-N に対する優位が有意なのは ALE-Bench だけ。CO-Bench の 36 問では 4.6 点、モデルの知識カットオフ後の 10 コンテストでは 2.3 点で、どちらも区別できない。GPT-5.2 と Gemini 3 Flash では、どちらのモデル単独でも区別できない。3 つのベンチマーク計 84 問を合わせると、問題内標準偏差で 0.65 だった。
- 公式ルール・5 ケースでは、優位は開発中に使った 10 問に頼っている。その 10 問で 260 点、残り 30 問で 67 点（p = 0.17）。
- アーカイブ探索は著者による ShinkaEvolve v0.0.7 既定設定の移植版で、600k から 1.2M トークンでまだ 54 点伸びる。ShinkaEvolve v0.0.8 は 11 月 13 日に出ている。論文が示すリポジトリ `WujiangXu/flashevolve` は 404 を返すため、FlashEvolve 自体はまだ再実行できない。

正確な主張は狭い。トークンで値付けし、問題文からコールドスタートする設定では、アーカイブ進化は値段に見合うことを示せておらず、繰り返し修正が少なくとも同等だった。これは AlphaEvolve の発見を否定しない。あちらははるかに大きな予算と強い出発点のプログラムを使っている。

## 自分で直す場所を選ぶコーディングエージェント

2 本目は、人が何年もかけて磨いたソルバーのコードベースを汎用コーディングエージェントに渡す。固定の進化手順も、直す関数の指定もない。南方科技大学のチームは組合せ最適化を 5 つ選んだ。順列フローショップスケジューリング（PFSP）、21,215〜47,608 都市の巡回セールスマン問題（TSP）、ROADEF/EURO の 2018、2020、2022 年の産業チャレンジだ。エージェントは Codex（GPT-6-Astra）、Kimi-code（KIMI-K3）、Zcode（GLM-5.3）、DeepSeek Harness（DeepSeek-V4-Flash）。対照は固定手順の ReEvo と OpenEvolve、それに人が書いた参照ソルバーだ。[2]

[![論文 Figure 1：統一実験フレームワーク。エージェントは学習インスタンスとチェッカーだけが読める隔離ワークスペースで開発し、凍結したプログラムを留保した大規模インスタンスで独立にテストする。既存アルゴリズムの改良とゼロからの開発の違いは初期コードの有無だけ](/assets/evolution-vs-refinement-token-budget/aad-fig1-framework.webp)](https://arxiv.org/abs/2611.36339)

*論文 Figure 1。開発とテストは完全に分かれており、エージェントは留保インスタンスを見られない。*

ここでの受け入れ判定はきれいだ。エージェントが受け取るのは問題文、学習インスタンス、チェッカーだけ。凍結したプログラムは、より大きな留保インスタンスで固定の時間予算のもと再実行される。PFSP は 300〜800 ジョブの 180 インスタンス、TSP は 21 インスタンスで、どれも 10 回ずつ、TSP は 1 回 1 時間だ。[2]

PFSP では、4 つのエージェントが人の反復貪欲法（IG）の留保平均ギャップを 2.05% から 0.45%〜1.08% に下げた。同じ DeepSeek でも OpenEvolve は 0.91% で、DeepSeek Harness の 1.08% より良い。ゼロから書いた 3 つのソルバーは −0.46%〜−0.22% で、ベンチマークが固定した上界より良い。論文はコードも読んでいる。GPT は適応的な破壊と遅延受理を組み合わせ、GLM は近傍評価、集中化、摂動、受理基準を同時に変えた。これらは機構の変更だ。[2]

TSP は違う。人が書いた GA-EAX は個体数 300 で、留保平均ギャップは 2.24%。4 つのエージェントはこれを 0.014%〜0.073% に下げ、2 桁の進歩に見える。著者は対照を 1 つ加えた。コードに触れず、個体数を 300 から 100 に変えるだけだ。この対照は 0.014315% で、最良の Kimi-code の 0.014367% をわずかに下回る。[2]

[![論文 Table 6：TSP の留保 21 インスタンスで、EAX 個体数 300 の平均ギャップは 2.240530%、個体数 100 は 0.014315%。OpenEvolve 0.041151%、Kimi-code 0.014367%、DeepSeek Harness 0.020342%、Zcode 0.051087%、Codex 0.073410%](/assets/evolution-vs-refinement-token-budget/aad-table6-eax-population.webp)](https://arxiv.org/abs/2611.36339)

*論文 Table 6。2 行目が個体数だけを変えた人手の対照。*

理由は実行スクリプト `problems/tsp/runtime/run_eax.py` にある。このスクリプトが各エージェントのプログラムの個体数を決めている。Kimi は 14,000 都市を超えると 100 から始め、再スタートのたびに残り時間に応じて増やし、上限は 300。DeepSeek と GPT は 100。GLM は 300 を保つが、予算の 1 割を使った時点で初期化を止め、それまでに作った個体（最低 40）だけを使う。空白の差を除くと、エージェントが EAX の C++ ソースに加えた行は 19〜202 行で、交叉の採点に使うエントロピーの指数、段階の切り替え、再スタートの上限に集中している。4 つとも EAX 交叉そのものは残した。[2][5]

TSP の半分は、論文と同じ 1 時間の予算で留保インスタンス irx28268（28,268 都市）を再実行した。シードは 1111、6 本とも 3,600 秒を使い切り、チェッカーをすべて通った。既知最良長 72,607 に対する手元のギャップは、個体数 300 と Zcode が 0（長さ 72,607）、個体数 100、Kimi-code、DeepSeek Harness が 0.0041%（72,610）、Codex が 0.0055%（72,611）だった。論文の同一インスタンスの 10 回平均は、個体数 300 が 2.1166%、個体数 100 が 0.0059%、4 つのエージェントは 0.0055%〜0.1397% だ。[^2] このシードでは個体数 300 も最良値に達し、平均にある 2.12% 対 0.006% の線引きは現れなかった。1 回の実行では 21 インスタンスの平均は説明できない。個体数の効果は、なお論文の Table 6 を根拠にする。

[![ターミナル出力：Agentic-AAD、TSP 留保インスタンス irx28268、シード 1111、各 3,600 秒、6 回すべてチェッカー通過。長さは個体数 100 が 72,610、個体数 300 が 72,607、Kimi と DeepSeek が 72,610、Zcode が 72,607、Codex が 72,611。既知最良は 72,607](/assets/evolution-vs-refinement-token-budget/aad-tsp-irx28268-rerun.webp)](https://github.com/Antoniano1963/Agentic-AAD)

*公開されている凍結ソルバーで、TSP 留保インスタンス irx28268 を再実行した結果。*

PFSP の半分は小さな規模で再現できる。300 ジョブ・20 機械の留保インスタンス 10 個で、論文と同じ 0.06·n·m 秒（1 回 360 秒）、各インスタンス 1 シードで走らせると、論文と同じ線引きになる。OpenEvolve、エージェントが直した 3 つの IG、GLM がゼロから書いたソルバーは、10 インスタンスすべてで人の IG に勝った。ReEvo が勝ったのは 4 個だけだ。[^1] 平均ギャップは、人の IG 1.464%、ReEvo 1.428%、DeepSeek Harness 0.567%、OpenEvolve 0.479%、Zcode 0.368%、Codex 0.282%、GLM のゼロからのソルバー −0.121%。同じ 10 インスタンスでの論文の 10 回平均は 1.644%、1.717%、0.948%、0.682%、0.396%、0.518%、−0.084% だ。手元の値は全体に低く、Codex と Zcode の順位が入れ替わった。それでも線引きは変わらない。エージェントの改良は人の IG をはっきり上回り、ReEvo は上回らない。

[![ターミナル出力：Agentic-AAD 3174b58、PFSP 留保セット VFR300_20 の 10 インスタンス、1 回 360 秒・1 シード、70 回すべてチェッカー通過。平均ギャップは IG 1.464%、ReEvo 1.428%、OpenEvolve 0.479%、DeepSeek Harness 0.567%、Codex 0.282%、Zcode 0.368%、Zcode ゼロから −0.121%。ReEvo（10 中 4）以外はすべて 10 中 10 で IG に勝つ。右列は論文の 10 回平均](/assets/evolution-vs-refinement-token-budget/aad-pfsp-heldout-rerun.webp)](https://github.com/Antoniano1963/Agentic-AAD)

*Agentic-AAD が公開している凍結ソルバーで、PFSP 留保セットの 1 グループを再実行した結果。*

## 受け入れ判定にも勘定がある：BranchCert

ループには 2 つ目の代金がある。毎回、候補と現行プログラム（親）を一群のタスクで採点してから、何を残すかを決める。全件評価はいちばん確実でいちばん高い。ミニバッチは安いがよく間違える。GEPA の既定は 3 問で親と候補を比べ、候補が厳密に良いときだけ受け入れる。

BranchCert はスコア表の一部しか読まないが、いつ止めても判定が有効だ。すべての候補と親が同じランダムな順序でタスクを読むので、親の行の代金は 1 回で済み、読んだタスクは一様なランダム標本になる。非復元抽出の信頼系列で各候補と親の対差を押さえ、どれかの区間が結論を出した時点で読むのを止める。判定は 3 種類で、候補を受け入れる、より良いものはない、予算切れのどれかだ。強化版の Σ+H は、前の回で払ったスコアを使って各候補の各タスクでの差を回の開始前に予測し、残差にだけ賭ける。予測は事前に固定されるので、精度にかかわらず保証は残る。予測が良ければ読む量が減るだけだ。[3]

Qwen3.5-9B が自分のシステムプロンプトを書き換える 6 本のチェーンで、Σ+H は平均してスコア表の 19.4% を読むだけで各回を判定し、誤判定は一度もなかった。未読のスコアを最小値と最大値だけで押さえる厳密証明書は 39.9% を読む。著者は GEPA の規則に対照用ミニバッチを加えて再生した。3 問ゲートは 384 回中 57.8% で誤って受け入れ、10 問と 30 問のミニバッチでは 78.6% と 77.1% だった。GEPA の完全なパイプラインは誤って受け入れない。ただし合格する候補がある 56 回のうち 40 回で「より良いものはない」と返した。合格する候補はすべて、先にミニバッチで落とされていたからだ。[3]

<figure class="not-prose my-6"><svg viewBox="0 0 700 344" role="img" aria-label="受け入れゲートはスコア表をどれだけ読み、どれだけ誤るか" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:700px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah3" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">受け入れゲートはスコア表をどれだけ読み、どれだけ誤るか</text><text x="230" y="52" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">スコア表を読んだ割合</text><text x="440" y="52" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">誤判定の割合</text><text x="10" y="79" font-size="12" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="0.95">BranchCert-Σ+H</text><rect x="230" y="66" width="147.2576" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="383.2576" y="79" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">19.4%</text><text x="446.0" y="79" font-size="11.5" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.0%</text><text x="10" y="109" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">GEPA パイプライン†</text><rect x="230" y="96" width="136.7392" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="372.7392" y="109" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">18.0%</text><rect x="440.0" y="96" width="19.79173" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="465.79173000000003" y="109" font-size="11.5" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">10.4%</text><text x="10" y="139" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">同じ読み量のランダム部分集合</text><rect x="230" y="126" width="147.02960000000002" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="383.0296" y="139" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">19.3%</text><rect x="440" y="126" width="32.16149" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="472.16149" y="126" width="7.9167299999999985" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="486.07822" y="139" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">21.1%</text><text x="10" y="169" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">ミニバッチゲート†、3 問</text><rect x="230" y="156" width="1.824" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="237.824" y="169" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">0.2%</text><rect x="440" y="156" width="109.84375" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="549.84375" y="156" width="6.92702" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="562.77077" y="169" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">61.5%</text><text x="10" y="199" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">ミニバッチゲート†、10 問</text><rect x="230" y="186" width="4.7348" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="240.7348" y="199" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">0.6%</text><rect x="440" y="186" width="149.42702" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="589.42702" y="186" width="3.95827" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="599.3852899999999" y="199" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">80.7%</text><text x="10" y="229" font-size="12" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">ミニバッチゲート†、30 問</text><rect x="230" y="216" width="14.44" height="18" rx="3" fill="#3b82f6" fill-opacity="0.85"/><text x="250.44" y="229" font-size="11.5" text-anchor="start" font-weight="normal" fill="#3b82f6" fill-opacity="1">1.9%</text><rect x="440" y="216" width="146.45827" height="18" rx="2" fill="#ef4444" fill-opacity="0.8"/><rect x="586.45827" y="216" width="1.97923" height="18" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="594.4375" y="229" font-size="11.5" text-anchor="start" font-weight="normal" fill="#ef4444" fill-opacity="1">78.1%</text><text x="230" y="252" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.55">0–25%</text><text x="440" y="252" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.55">0–100%</text><rect x="240" y="263" width="12" height="10" rx="2" fill="#ef4444" fill-opacity="0.8"/><text x="258" y="272" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">誤採用（基準を満たさない候補を残す）</text><rect x="240" y="281" width="12" height="10" rx="2" fill="#f59e0b" fill-opacity="0.85"/><text x="258" y="290" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">誤った「改善なし」（基準を満たす候補を見落とす）</text><text x="10" y="316" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">データ：Qwen3.5-9B が自分のシステムプロンプトを書き換える 6 本の連鎖、48 ラウンド × 8 通りの読み順で計 384 回。</text><text x="10" y="330" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">完全なスコア表の結論を正解とする。† 著者が GEPA の規則に対照ミニバッチを加えたもの。ローカル再実行 1,920 回は表 2 と一致。</text></svg></figure>

*同じ記録の上で、各受け入れゲートがどれだけ読み、どれだけ間違えたか。*

実際に回るループでは差が積み重なる。1 ループ 108,000 セルの予算で、Σ+H のループは MATH で 92.4% に達した。全件評価は 4 回しか回せず 86.5%。3 問ミニバッチのループは 22 個の候補を受け入れ、うち 18 個が不合格で、最後は初期プロンプトより低くなった。SWE-bench Verified の提出 135 件を日付順に流すと、ミニバッチゲートは 26.4% の実行で不合格のエージェントを受け入れ、証明書は 8,704 回の実行で一度も誤判定しなかった。[3]

コードと記録は公開されており、CPU で動く。再現スクリプトは論文の数字 18 組すべてと、2 つの完全なスコア表の物理的な再実行に一致した。ミニバッチゲートの再生は、記録された 1,920 回の実行を 1 秒未満ですべて再現した。[3]

[![ターミナル出力：BranchCert のクイックスタートで 3 種類の証明書がいずれも候補 b を受け入れ、Σ は 4000 セル中 1172、Σ+H は 984、厳密証明書は 2502 セルを読む。再現スクリプトは 18 組すべて match、2 つの表の物理再実行も match。ミニバッチゲート再生では Σ+H が 19.4% を読み正解率 100%、3 問ゲートは 0.24% を読み誤受け入れ 57.8%、GEPA パイプラインは 18.0% を読み「より良いものなし」の誤判定 10.4%。1920 回の記録がすべて一致](/assets/evolution-vs-refinement-token-budget/branchcert-replay.webp)](https://github.com/ZenAlexa/pay-once-certify-every-round)

*BranchCert の公開コードを手元で再現・再生した結果。*

証明書が答えるのは 1 つだけで、この候補がこのタスク群で親より要求幅以上に良いかどうかだ。前回、skill 台帳にかけた SealedLoop のゲートは LiveMath の抜け穴を通してしまった。BranchCert も同じ限界を持つ。タスク群に抜け穴があれば、BranchCert はその抜け穴を効率よく認定する。

## 同じ週のほかの証拠

今週、タイトルや要旨に「再帰的自己改善」「自己進化」を含む論文は数十本あった。多くはロボット、動画、3D に同じループを当てはめたものだ。今回の 2 つの勘定に直接関わるのは次の論文だ。

- **RSI-Atlas**（arXiv:2611.38294、11 月 27 日）は、7,317 本の論文から、後の論文が前の論文の限界を指摘する引用チェーン 1,236 本を見つけ、その 1 区間を、後の論文を隠れた参照解とするタスクにした。20 タスクの試行で、Codex と GPT-6-Astra は 12 タスク、Claude Code と Opus 5 は 10 タスクで出発点を上回った。コスト削減タスクは 18 件中 16 件、性能向上タスクは 18 件中 8 件が成功した。参照解が出発点より 10% 以上良いと 8 件中 7 件が成功し、4% 未満だと 6 件中 0 件だった。エージェントが自分でアブレーションした 2 本のチェーンでは、12 個の改善のうち 3 個で、アブレーションが主張した機構と矛盾した。[6] TSP と同じく、指標が上がっても説明が正しいとは限らない。
- **TAME**（arXiv:2611.40416、11 月 30 日、Tulane）は受け入れ規則を 4 つの部品で表す。カテゴリごとの許容幅、比較の基準点（アンカー）、平均点の余裕、評価データだ。アンカーなしの Reasoning Gym のプロンプト編集ループでは、30 回中 13 回で、デプロイしたどこかの版で 1 カテゴリが落ちた。その間も平均点は上がり、最終版には現れなかった。出発点か過去最良をアンカーにすると、30 回中 0 回だった。[7]
- **自己進化メモリはどこで伸びを失うか**（arXiv:2611.39847、11 月 29 日、中国科学院自動化研究所）。変更していないシステムを評価し直すだけで失敗する問題の集合が変わり、受け入れた 1 ステップの伸びの少なくとも半分はこのノイズに収まる。変更は対象外の問題を壊し、修正数は答えの反転の水準まで落ちる。検証付きフィードバック、修正ラウンド、対応のある受け入れ判定で、留保正答率は約 3〜5 点上がり、実行ごとのばらつきもずっと小さくなった。[8]
- **Self-Regression-Test**（arXiv:2611.36802、11 月 27 日）は、過去の軌跡から合成したバージョン管理付きの回帰テストを各 skill に付ける。テストに通らない変更は修正するか巻き戻す。4 つの演算子と 3 つのベンチマークで、保持精度は 8.3〜11.4 点上がり、適応のコストは 0.8〜1.5 点、オーバーヘッドは約 14% だった。[9]
- **FantasticML**（arXiv:2612.03329、12 月 2 日）は、専門家が検証した ML 最前線のタスク 48 個を持ち、どのタスクも競合手法を現時点の最良水準まで再現してある。最前線のモデルはほぼすべてのタスクで人間の最良手法を上回ったが、専門家は多くの手法を広く浅いと評価した。[10]

## 前回からの宿題

SealedLoop はまだ `ce76572` で、学習スクリプトは「coming soon」のままだ。Which Failure のリポジトリは 11 月 30 日に引用ファイルを追加し（HEAD `7088cf4`）、arXiv では 12 月 2 日に v2 が出た。Resolution Hypothesis にはまだコードがなく、ELITE もまだ v1 だ。TransHarness v2（11 月 28 日）の変更は主に引用形式。前回尋ねた繰り返し回数は v1 の付録にあった。DeepSWE v1.1 で 3 回実行し、伸びは 0.0〜6.2 ポイント、95% 区間は [−2.4, 8.8] でゼロをまたぐ。[11] SkillOpt-Lite の main はまだ `4cb4eee`。OpenEvolve は v0.4.1、GEPA は v0.1.4 のままだ。

## 私の見立て

本サイトのサーベイは、アーカイブと探索は山登りより強いと書いた。今は条件を付ける。トークンで値付けし、コールドスタートから始め、予算が数十万トークンのとき、アーカイブが値段に見合うという証拠はない。アーカイブは多様性を買い、その代金をすべてのプロンプトが払う。モデルがすでにエラーを読んで 1 か所直すのが上手なら、多様性で得るものは値段で消える。強いプログラムから長時間回す AlphaEvolve の設定は別の領域で、今週の証拠はそこまで届かない。

2 本目の教訓は、伸びを評価する前に分解することだ。TSP の 2 桁の進歩は 1 つのパラメータだった。評価はすり抜けられておらず、伸びは留保インスタンスでも成り立つ。ただ、エージェントが設計したものではなかった。RSI-Atlas の 12 個中 3 個も同じことを示す。AI がソルバーを改良したという報告を読むとき、私はまず、調整済みの人手の対照、変わった行、主張した機構を支えるアブレーションを探す。

いちばん導入しやすいのは BranchCert だ。ループで GEPA 型のミニバッチゲートを使っているなら、親の行を共有しランダムな順序で読む証明書に置き換えられる。著者の 6 本のチェーンでは、スコア表の約 5 分の 1 で各回を判定し、誤判定はなかった。評価そのものは直らないが、誤判定に書き出せる上限が付く。

来週も追うもの：FlashEvolve のコードが出るか。トークン課金で長時間の AlphaEvolve 型探索を再実行する人が出るか。BranchCert が GEPA や OpenEvolve に入るか。SealedLoop の学習スクリプト。Resolution Hypothesis と ELITE のコード。

[^1]: 論文はこれら 10 インスタンスのそれぞれで 10 シードの平均を報告している。手元の再実行は manifest の最初のシードだけを使い、時間予算は同じく 0.06·n·m 秒、ギャップは manifest の既知最良値（bkr）に対して計算する。したがって数字を論文の 10 回平均と 1 対 1 では比べられず、順位と線引きの確認に使う。このバッチには Kimi-code の改良版と、残り 2 つのゼロから書いたソルバーは含めていない。

[^2]: 論文の Table 24 は、このインスタンスの 10 シード平均である。手元の実行はシード 1111（manifest にシードがないときの既定値）だけ。既知最良長 72,607 はリポジトリの `reference_lengths.json` による。実行スクリプトが記録した個体数は設定どおりで、対照が 300 と 100、Kimi、DeepSeek、Codex が 100、Zcode が 300 だった。

## 参考文献

1. Xu et al., *Is Evolution Worth Its Tokens? A Token-Fair Study of LLM Program Search*, arXiv:2611.40326, 2026-11-30：<https://arxiv.org/abs/2611.40326>。論文記載のコード所在 <https://github.com/WujiangXu/flashevolve>（2026-12-04 時点でアクセス不可）
2. Lv, Zhang, Liu, Tang, *How Good Are Coding Agents at Automatic Algorithm Design?*, arXiv:2611.36339, 2026-11-26（UTC）：<https://arxiv.org/abs/2611.36339>。コードと凍結ソルバー：<https://github.com/Antoniano1963/Agentic-AAD>（commit `3174b58`）。データ：<https://huggingface.co/datasets/Antoniano1963G/AAD-Finaltest>
3. Wang et al., *Pay Once, Certify Every Round: Anytime-Valid Verdicts for Self-Improving Programs*（BranchCert）, arXiv:2611.41181, 2026-11-30：<https://arxiv.org/abs/2611.41181>。コードと記録：<https://github.com/ZenAlexa/pay-once-certify-every-round>（commit `2638146`）
4. OpenEvolve v0.4.1：<https://github.com/algorithmicsuperintelligence/openevolve/tree/v0.4.1>。既定設定 `configs/default_config.yaml`
5. Agentic-AAD リポジトリの `problems/tsp/runtime/run_eax.py` と `solvers/tsp/improve/*/source/`：<https://github.com/Antoniano1963/Agentic-AAD>
6. Xiao et al., *RSI-Atlas: From Paper Chains to Verified Research Steps*, arXiv:2611.38294, 2026-11-27：<https://arxiv.org/abs/2611.38294>
7. Hamm, Zhang, *TAME: A Unified Acceptance Model for Self-Improvement Loops with Statistical Guarantees*, arXiv:2611.40416, 2026-11-30：<https://arxiv.org/abs/2611.40416>
8. Fang et al., *Where Self-Evolving Memory Systems Lose Their Gains: Failure Modes of the Evolution Loop*, arXiv:2611.39847, 2026-11-29：<https://arxiv.org/abs/2611.39847>
9. Yi et al., *Self-Regression-Test: Persistent Behavioral Contracts for Skill-Evolving Agents*, arXiv:2611.36802, 2026-11-27：<https://arxiv.org/abs/2611.36802>
10. Lyu et al., *Fantastic ML Discoveries and Where to Find Them: Expert-Verified Evaluation of Agents at the Frontier of ML Research*, arXiv:2612.03329, 2026-12-02：<https://arxiv.org/abs/2612.03329>
11. Xia et al., *TransHarness: From Benchmark Overfitting to Transferable Harness Evolution*, arXiv:2611.33757v2, 2026-11-28：<https://arxiv.org/abs/2611.33757>
12. 本サイト：[自己進化エージェントのサーベイ](/ja/blog/self-evolving-agents-survey-2026/)、[再帰的自己改善のサーベイ（英語）](/blog/rsi-recursive-self-improvement-survey-2026/)、[第 2 回：自己進化 skill はどこで止まるか](/ja/blog/self-evolving-skills-stall-sealed-judge/)、[SAGE 統計的受け入れゲート（英語）](/blog/sage-statistical-acceptance-gate-self-evolving-skills/)

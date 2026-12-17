---
title: "自己改善エージェントは「改善が上手く」なったのか：スコアは上がり、改善者はほとんど変わらない"
seoTitle: "再帰的自己改善をどう測るか：Waiting for Gödel の編集者優位、Hyperagents の再検証、10 シードの種エージェント"
description: "RSI フロンティア第 4 回。arXiv:2612.06167 は自己改善エージェントを編集者と標的に分け、同じ標的で新旧の編集者を比べた。5 モデル・3 ベンチマークすべてでタスクスコアは上がったが、進化した編集者が安定してより良い編集をすることはなく、編集あたりのトークンが減っただけだった。Hyperagents の自己改善の優位は、固定編集者のプロンプトに評価ログの場所を一文足すと大きく縮む。arXiv:2612.12330 の種エージェントは 10 個の封印シードで事前登録したアブレーションを行い、「受け入れ検定が成長を生む」という主張を撤回した。自分の改善手順への 13 回の採用のうち 12 回は結果を何も変えていない。本稿では種エージェントの公開コードを手元で再実行した。"
pubDate: 2026-12-11T09:00:00+08:00
author: "Remy"
tags: ["rsi", "ai-agents", "agent-loop", "evaluation", "agent-harness"]
lang: "ja"
translatedFrom: "self-improving-agents-improve-at-improving"
series: rsi
---

**結論から：** 再帰的自己改善（RSI）で肝心なのは「再帰」の部分、つまり改善したあと、次の改善がうまくなっているかどうかです。今週はこれを直接測った研究が二つあり、どちらの答えも「今のところほぼない」でした。Inherent Laboratories と EPFL の Waiting for Gödel では、エージェントが自分のハーネスを編集します。5 モデル・3 ベンチマークのすべてでタスクスコアは上がりました。ところが進化した編集者と初期の編集者に同じ標的を編集させると、15 の構成すべてで編集後の差は 0.06 未満、正負も混在し、進化した編集者が得たのは主に編集あたりのトークンの削減でした。[1] 論文は Hyperagents のアブレーションも再検証しています。固定編集者のプロンプトに「過去の世代の評価結果はここにある」と一文足すだけで、自己改善版の優位の大半が消えます。もう一本は言語モデルを含まない種エージェントです。著者は 10 個の封印シードで事前登録したアブレーションを行い、その結果「受け入れ検定が成長の源だ」という主張を撤回することになりました。エージェントが自分の改善手順に加えた 13 回の変更のうち、12 回はどのテスト結果も変えていません。[2] このコードは公開されていて CPU で動くので、手元での再実行結果を後半に載せます。

| | 何を改善するか | 誰が受け入れを判定するか | 進歩は本物か |
| --- | --- | --- | --- |
| Waiting for Gödel（arXiv:2612.06167、12 月 3 日） | 重みは固定。エージェントが自分のハーネス（プロンプト、ツール、制御フロー、編集を担う「メタエージェント」自身を含む）を編集 | 検証タスクの報酬。編集者の優劣は「同じ標的・同じ予算・同じログ」での編集後スコアの差で判定 | タスクの伸びは本物。「改善が上手くなる」は安定して現れない。トークン削減は本物 |
| 種エージェント（arXiv:2612.12330、12 月 8 日） | エージェントの状態（経験、探索誘導モデル、原始要素ライブラリ）と、自分の改善手順の 6 つの設定 | 保留ワールドでの対応ありブートストラップ区間。プロトコル凍結、予測を事前コミット、10 シード封印 | 状態の成長は本物。受け入れ検定が買ったのは成長ではなく悪い変更の減少。手順の自己改善はごく狭い |

自分を書き換えるエージェントを作っているなら、今週すぐ使えることが四つあります。

1. 「改善者が強くなった」と言う前に、標的を固定する。新旧の編集者に同じ出発点、同じ予算、同じ履歴を渡して何回かずつ編集させ、編集後のスコアを比べる。系譜の伸びの速さを比べるのではない。
2. 自己改善を外すアブレーションでは、環境にもともとある情報（評価ログの場所、目的）をまず固定編集者のプロンプトに書く。そうしないと、測っているのは「ログを探しに行くかどうか」かもしれない。
3. 受け入れ検定も帳簿に載せる。その予算を経験の蓄積に回したら、もっと伸びないか。検定が本当に買っているのは、悪い変更が入りにくくなることかもしれない。
4. 初代と最終世代だけを比べない。世代ごとに伸びが積み上がっているかを見る。途中の世代で後戻りするのはよくあることだ。

当サイトの[自己進化エージェントのサーベイ](/ja/blog/self-evolving-agents-survey-2026/)と[再帰的自己改善のサーベイ（英語）](/blog/rsi-recursive-self-improvement-survey-2026/)は、どちらも「改善する能力そのものを改善できるか」を RSI と普通の自己最適化の境界線としています。これまでの 3 回は、受け入れ判定を信用できるか（[第 1 回](/ja/blog/agent-evolution-resolution-hypothesis-elite/)、[第 2 回](/ja/blog/self-evolving-skills-stall-sealed-judge/)）と、探索がトークンに見合うか（[第 3 回](/ja/blog/evolution-vs-refinement-token-budget/)）を扱いました。今回は初めて、その境界線を正面から測った仕事です。

## スコアの伸びが再帰を証明できない理由

RSI の発想は I. J. Good の 1965 年の「知能爆発」にさかのぼり、Schmidhuber のゲーデルマシンがそれを具体的なプログラムにしました。書き換えが期待効用を上げると証明できたら、書き換えを探す部分も含めて自分のどこでも書き換えてよい、というものです。直感的な検出法は、能力の曲線がどんどん急になっていくかを見ることです。

Waiting for Gödel の最初の論点は、加速は RSI の必要条件でも十分条件でもない、ということです。[1] A0 が自分を編集して A1 になり、A1 が A2 になる系譜を考え、各ステップの伸びを g とします。各ステップで変わるのは編集者だけでなく、編集される標的もです。スコアが上限に近づくほど伸びしろは減るので、どの世代の編集者も前より優れていても g は小さくなりえます。逆に、後の標的にたまたま簡単な改善点が多ければ、g が大きくなっても編集者が強くなったとは限りません。軸も誤解を招きます。順位を保つ凹変換一つで加速は減速に変わります。Epoch の能力指数のような合成スコアも同じで、モデルがコーディングで急伸しながら研究の方向選びで足踏みしていても、後者がボトルネックなら指数はそれでも上がります。

<figure class="not-prose my-6"><svg viewBox="0 0 720 390" role="img" aria-label="スコアの曲線は二つを混ぜている。標的を固定すれば分けられる" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:720px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah1" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">スコアの曲線は二つを混ぜている。標的を固定すれば分けられる</text><text x="20" y="56" font-size="12.5" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="0.95">左：系譜に沿った伸び</text><text x="380" y="56" font-size="12.5" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="0.95">右：同じ標的で編集者を入れ替える</text><rect x="38" y="90" width="52" height="34" rx="6" fill="#3b82f6" fill-opacity="0.18" stroke="#3b82f6" stroke-opacity="0.85" stroke-width="1.3"/><text x="64" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A0</text><rect x="133" y="90" width="52" height="34" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="159" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A1</text><rect x="228" y="90" width="52" height="34" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="254" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A2</text><rect x="323" y="90" width="52" height="34" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="349" y="112" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">A3</text><line x1="92" y1="107" x2="131" y2="107" stroke="currentColor" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="111.5" y="84" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">g0</text><line x1="187" y1="107" x2="226" y2="107" stroke="currentColor" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="206.5" y="84" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">g1</text><line x1="282" y1="107" x2="321" y2="107" stroke="currentColor" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="301.5" y="84" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">g2</text><text x="20" y="152" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.85">一歩ごとに編集者も標的も変わる</text><text x="20" y="172" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.85">g が縮むのは伸びしろ不足かも、増えるのは標的が易しいだけかも</text><rect x="50" y="259.5" width="30" height="60.50000000000001" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><rect x="145" y="243.0" width="30" height="77.0" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><rect x="240" y="234.2" width="30" height="85.8" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><rect x="335" y="229.8" width="30" height="90.19999999999999" rx="3" fill="#64748b" fill-opacity="0.25" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><line x1="30" y1="210" x2="380" y2="210" stroke="currentColor" stroke-opacity="0.35" stroke-width="1" stroke-dasharray="4 3"/><text x="32" y="204" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">100%</text><line x1="30" y1="320" x2="370" y2="320" stroke="currentColor" stroke-opacity="0.4" stroke-width="1"/><text x="30" y="340" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">模式図：100% に近いほど伸びしろは小さい</text><line x1="365" y1="50" x2="365" y2="340" stroke="currentColor" stroke-opacity="0.2" stroke-width="1"/><rect x="395" y="92" width="120" height="36" rx="6" fill="#3b82f6" fill-opacity="0.18" stroke="#3b82f6" stroke-opacity="0.85" stroke-width="1.3"/><text x="455" y="115" font-size="12.5" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">初期 A0</text><rect x="395" y="232" width="120" height="36" rx="6" fill="#8b5cf6" fill-opacity="0.18" stroke="#8b5cf6" stroke-opacity="0.85" stroke-width="1.3"/><text x="455" y="255" font-size="12.5" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">進化後 Ak</text><rect x="560" y="160" width="140" height="36" rx="6" fill="#f59e0b" fill-opacity="0.18" stroke="#f59e0b" stroke-opacity="0.85" stroke-width="1.3"/><text x="630" y="183" font-size="13" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">B</text><text x="716" y="150" font-size="10.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.8">同じ標的 B（同じ予算・同じログ）</text><line x1="515" y1="115" x2="565" y2="165" stroke="#3b82f6" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><line x1="515" y1="250" x2="565" y2="195" stroke="#8b5cf6" stroke-opacity="0.7" stroke-width="1.5" marker-end="url(#ah1)"/><text x="400" y="80" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">編集者</text><text x="565" y="214" font-size="10.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">標的</text><rect x="385" y="292" width="325" height="34" rx="6" fill="#10b981" fill-opacity="0.12" stroke="#10b981" stroke-opacity="0.85" stroke-width="1.3"/><text x="547" y="314" font-size="11.5" text-anchor="middle" font-weight="bold" fill="currentColor" fill-opacity="0.95">編集者優位 = r(Ak が編集した B) − r(A0 が編集した B)</text><text x="10" y="370" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">arXiv:2612.06167 第 2–3 節の定義に基づいて作図。論文は標的 3 つ × 各 3 回の編集の平均。</text></svg></figure>

*図：左はよくある見方、右は論文の測り方。*

## 標的を固定し、編集者を入れ替える

論文は自己改善エージェントを二つの役割、編集者と標的に分けます。エージェントはモデルの重みとコードリポジトリの組で、リポジトリにはタスクを解くタスクエージェントと、エージェントのリポジトリを編集するメタエージェントの二役があります。実験を通じて重みは固定で、変えられるのはハーネスだけです。

編集者優位の定義は素朴です。二人の編集者が同じ標的 B を、同じコード、同じ編集予算、同じ評価履歴のもとで編集し、できた二つのエージェントの検証報酬の差を優位とします。正なら前者の編集の方が良かったということです。

エージェント生成は Hyperagents のアーカイブ探索をなぞりますが、親の選択に編集者優位も入れます。各ステップでアーカイブから親を一つ選び（編集者優位が高く、タスク報酬が高く、子が少ないものを優先）、親が自分を編集して子を作ります。次に子が親のコピーを編集し、親が自分を編集したときより良くできたかを見ます。この差が子の編集者優位です。つまり探索は「より上手な編集者」をはっきり報酬として選んでいます。

探索が終わると、子孫の平均報酬が最も高いエージェントを「進化した編集者」として選び、アーカイブから報酬が均等に散らばる 3 つの標的を取り、新旧の編集者がそれぞれ各標的を独立に 3 回編集します。モデルは 5 つです。Kimi K3、Kimi K3.1 Pro、GLM 5.3 Flash は両方の役を自分で務め、Claude Sonnet 5.5 と Opus 5.5 はメタエージェントだけで、タスクエージェントは GLM 5.3 Flash に統一しています。ベンチマークは Polyglot、Terminal-Bench 2.0、ARC-AGI-3 のコミュニティ問題集で、それぞれ学習と検証に半分ずつ分けます。編集者は学習側の完全な軌跡を見られますが、検証側は各世代の平均報酬しか見られません。

## 結果：より良いエージェントは、より良い改善者ではない

タスク報酬の側に意外性はありません。どのモデルも検証報酬の高いエージェントを作り、強いモデルほど出発点も到達点も高い。タスクエージェントを GLM 5.3 Flash に固定すると、編集者としては Opus 5.5 が最も高く、Sonnet 5.5、GLM 自身の順でした。強いモデルは実際に良い編集をします。

編集者の側は、平坦です。

[![論文の Figure 4：5 モデル × 3 ベンチマークの複数標的での編集者入れ替え。左は 3 つの標的で初期編集者 A0（青）と進化した編集者 Ak（紫）が編集した後の報酬、右の紫の棒が平均編集者優位で、15 個の値は −0.047 から +0.057 の間](/assets/self-improving-agents-improve-at-improving/wfg-fig4-editor-advantage.webp)](https://arxiv.org/abs/2612.06167)

*図：論文の Figure 4。各パネル右端の紫の棒が進化した編集者の平均優位、誤差棒は ±1 標準誤差。*

15 個の平均編集者優位のうち 12 個が正、3 個が負です。最大は Terminal-Bench での GLM 5.3 Flash の +0.057、最小は同じベンチマークでの Kimi K3 の −0.047 です。報酬は 0 から 1 の間にあり、15 個を平均すると約 +0.007 になります。[^1] 著者の表現は「多くの構成で正だが、モデルやベンチマークによって変わり、一様にゼロと区別できるわけではない」です。もう一つ大事な点として、どちらの編集者も低報酬の標的は改善しやすい一方、すでに強い標的は悪化させることがあります。

進化した編集者が何も学ばなかったわけではありません。リポジトリには筋の通った追加があります。評価ログの分析ツール、編集ガイドラインの維持、リポジトリの系譜の再構成、どの世代で退行したかの特定、コミット前のパッチ検証、別のレビュー役エージェントの起動、コンテキスト管理。付録にはこうした編集がいくつも引用されています。これらが買ったのは効率で、15 の構成のうち 13 で進化した編集者の方が編集あたりの生成トークンが少なく、例外の二つはどちらも GLM 5.3 Flash が自分を編集する列でした。[^2]

著者の解釈では、強い基盤モデルは「どの編集を選ぶか」を変え、進化したハーネスは「編集をどう実行するか」を変えます。有能な初期編集者はもともとログを分析し回帰チェックを回すので、進化はその手順を書き留めたにすぎません。トークン削減も無意味ではなく、予算が決まっていれば試行回数を増やせます。一回ごとの編集の質が変わらないだけです。

## Hyperagents の差は一文でほぼ縮まった

この結論は Hyperagents とまっすぐ衝突します。Hyperagents は Meta がダーウィン・ゲーデルマシン（DGM）を土台に作ったもので、タスクを解くコードと自己修正のコードを一緒に進化させます。完全版は「編集者を初期実装に固定した」アブレーションをはっきり上回ると報告し、その差を自己改善能力の向上の証拠と解釈しました。

Waiting for Gödel は Hyperagents の公開リポジトリと同じ基盤モデルを使い、論文査読とロボットの報酬設計の二つのタスクでこのアブレーションを再実行しました。変えたのは固定編集者の初期プロンプトだけです。元のプロンプトは一文で、リポジトリを開けば見えます。

[![ターミナル出力：facebookresearch/HyperAgents の 59a68f6。meta_agent.py の forward 関数は eval_path 引数を受け取り、ドキュメントにはそれが過去に生成されたエージェントとその評価結果へのパスだと書かれているが、モデルに送る指示は Modify any part of the codebase at {repo_path} だけで、eval_path は指示に現れない](/assets/self-improving-agents-improve-at-improving/hyperagents-meta-agent-prompt.webp)](https://github.com/facebookresearch/HyperAgents/blob/main/meta_agent.py)

*図：Hyperagents のメタエージェントは評価結果のパスを受け取っているが、モデルには伝えていない。*

関数は `eval_path` を受け取り、ドキュメントには過去のエージェントとその評価結果を指すと書いてあるのに、モデルへの指示は「`{repo_path}` のコードベースのどこでも変更せよ」だけです。元のプロンプトでは、論文は大きな差を再現しました。そこに「過去に生成されたエージェントとその評価結果のパスは `{eval_path}` である」と一文足すと、差は大きく縮みます。さらに自己改善の目的を明示し、無人で全部のアイデアをやり切るよう求める長いプロンプトでは、二つの手法の中央値はほぼ同じになりました。各設定 5 回の実行です。

[![X での Anja Šurina のスレッド 8 番目：Hyperagents では自己修正した編集者が固定編集者をはっきり上回り、元のプロンプトでその差を再現したが、評価ログの場所を一文足すと差は大きく縮んだ。図は元のプロンプト、評価パス追加、目的明示の 3 パネルで、完全版 Hyperagents と固定編集者の最良合同スコアを世代ごとに示す](/assets/self-improving-agents-improve-at-improving/x-anjasurina-hyperagents.webp)](https://x.com/AnjaSurina/status/2128872552130871388)

*図：筆頭著者の X スレッドの 8 番目。図は論文の Figure 6。*

図から読むと、元のプロンプトでは完全版 Hyperagents の中央値が 0.7 前後、固定編集者は 0.1 をわずかに超える程度です。一文足すと固定編集者は 0.6 を超え、三つ目のプロンプトでは二本の線がほぼ重なります。[^2] 私の読みでは、Hyperagents が「編集者の進化」に帰した効果のかなりの部分は、「評価ログを読む」という習慣を進化で身につけたことで、それはプロンプト一文で教えられます。Hyperagents のシステムが役に立たないという意味ではなく、アブレーションの対照が弱すぎたということです。次に誰かが「自己改善する編集者が固定編集者に勝った」と報告したら、まず聞くべきは、固定編集者はログの場所を知っていたか、です。

## 言語モデルのない種エージェントと、撤回された主張

二本目は Maureese Williams の単著で、規模はずっと小さいものの、設計は非常に丁寧です。種エージェントには言語モデルが入っていません。合成のルール推論タスクを、スキャン回数の上限つきで候補ルールのカタログを探索して解きます。失敗の理由は二つしかありません。正しい候補が予算の外にあるか、手持ちの原始要素ではそもそも表現できないかです。前者には学習した探索誘導、つまり EM で当てはめた世界と自己のモデルで対処します。どの原始要素が一緒に現れやすいか、エージェント自身がそれぞれをどれだけ見つけやすいかを記録するものです。後者には原始要素の発明で対処します。順序文法から深さ 1 の候補 3,456 個を列挙し、未解決のタスクを少なくとも二つ説明できるものだけを提案し、一回の生涯で提案するのは最大 40 個です。

変更が残るのは、その生涯のために新しく引いた、まだ一度も生きていない保留ワールドで、対応のある 95% ブートストラップ区間がゼロより上にあるときだけです。共有の原始要素ライブラリに触れる変更は、すでに学んだ他の領域が 2% 以上落ちないことも条件です。最終プロトコル v11.1 はファイルハッシュで凍結され、四つの関門と予測を事前にコミットしたうえで、10 個の封印されたランダムシードで、7 領域・2 つのタスク形式について実行されました。

結果には層があります。第一に、状態は伸びています。受け入れに一度も使っていない保留セットで、すべてのシードのすべての領域とすべてのプールが伸び、領域ごとの中央値は +32% から +431%、10 シード中 9 つが四つの関門をすべて通りました。

第二に、どの部分が効いているか。七つの比較群の判定ルールは、どの群も走らせる前にコミットされていました。

<figure class="not-prose my-6"><svg viewBox="0 0 720 410" role="img" aria-label="受け入れ検定を外しても同じだけ伸び、学習した誘導を外すとほぼ伸びない" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:720px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah2" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">受け入れ検定を外しても同じだけ伸び、学習した誘導を外すとほぼ伸びない</text><text x="10" y="46" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">平均対数成長 G（7 領域、10 シード、保留セット）。括弧内は採用後に自領域を悪化させた変更の数</text><line x1="300.0" y1="68" x2="300.0" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="300.0" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.0</text><line x1="375.55555555555554" y1="68" x2="375.55555555555554" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="375.55555555555554" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.2</text><line x1="451.1111111111111" y1="68" x2="451.1111111111111" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="451.1111111111111" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.4</text><line x1="526.6666666666666" y1="68" x2="526.6666666666666" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="526.6666666666666" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.6</text><line x1="602.2222222222222" y1="68" x2="602.2222222222222" y2="362" stroke="currentColor" stroke-opacity="0.12" stroke-width="1"/><text x="602.2222222222222" y="376" font-size="10.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.65">0.8</text><text x="290" y="91" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">すべて受け入れ＋検定分を経験に回す</text><rect x="300" y="74" width="312.4222222222222" height="26" rx="3" fill="#10b981" fill-opacity="0.3" stroke="#10b981" stroke-opacity="0.85" stroke-width="1.3"/><text x="618.4222222222222" y="91" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.827</text><text x="290" y="127" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">すべて受け入れ＋同じ実時間</text><rect x="300" y="110" width="299.5777777777778" height="26" rx="3" fill="#10b981" fill-opacity="0.3" stroke="#10b981" stroke-opacity="0.85" stroke-width="1.3"/><text x="605.5777777777778" y="127" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.793</text><text x="290" y="163" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">半分のセットで点推定</text><rect x="300" y="146" width="290.1333333333333" height="26" rx="3" fill="#64748b" fill-opacity="0.3" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><text x="596.1333333333333" y="163" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.768  (悪化 42/194)</text><text x="290" y="199" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">すべて受け入れ</text><rect x="300" y="182" width="278.4222222222222" height="26" rx="3" fill="#64748b" fill-opacity="0.3" stroke="#64748b" stroke-opacity="0.85" stroke-width="1.3"/><text x="584.4222222222222" y="199" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.737  (悪化 58/210)</text><text x="290" y="235" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">完全なエージェント</text><rect x="300" y="218" width="272.37777777777774" height="26" rx="3" fill="#3b82f6" fill-opacity="0.45" stroke="#3b82f6" stroke-opacity="0.85" stroke-width="1.3"/><text x="578.3777777777777" y="235" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.721  (悪化 10/117)</text><text x="290" y="271" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">モデルの代わりに頻度事前分布</text><rect x="300" y="254" width="201.35555555555555" height="26" rx="3" fill="#ef4444" fill-opacity="0.3" stroke="#ef4444" stroke-opacity="0.85" stroke-width="1.3"/><text x="507.35555555555555" y="271" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.533</text><text x="290" y="307" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">原始要素を発明しない</text><rect x="300" y="290" width="173.39999999999998" height="26" rx="3" fill="#ef4444" fill-opacity="0.3" stroke="#ef4444" stroke-opacity="0.85" stroke-width="1.3"/><text x="479.4" y="307" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.459</text><text x="290" y="343" font-size="11.5" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.95">探索誘導を学ばない</text><rect x="300" y="326" width="6.044444444444423" height="26" rx="3" fill="#ef4444" fill-opacity="0.3" stroke="#ef4444" stroke-opacity="0.85" stroke-width="1.3"/><text x="312.0444444444444" y="343" font-size="11" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.9">0.016</text><text x="10" y="400" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">データ：arXiv:2612.12330 表 10（メタ層オフ）。区間がゼロをまたがなければ優劣を判定：matched と time-matched が優位、下の 3 つが劣位。</text></svg></figure>

*図：10 シードでの各比較群の平均対数成長。*

学習した探索誘導を外すと成長は完全版の 2%、発明を外すと 64% で、どちらも区間はゼロより下です。ここまでは予想どおりです。著者自身にとっても意外だったのは受け入れ検定でした。提案をすべて受け入れる「accept-all」群は完全版と引き分け。すべて受け入れたうえで検定のスキャンを経験の蓄積に回す「matched」群は、7 つの新しいシードで 0.111 上回り、区間は [0.042, 0.190]。同じ実時間を与えた群も 10 シードで 0.072 上回りました。事前登録のルール 2 に従い、著者は「受け入れ検定が成長を生む」という主張を撤回し、要旨でもそう明言しています。

[![論文の Table 10：10 シードでの事前登録された比較群。full の G は 0.721、accept-all 0.737（引き分け、有害 58/210）、point 0.768（引き分け、42/194）、matched 0.827（優位、+0.111 [+0.042, +0.190]）、no-guidance 0.016、frequency 0.533、no-invention 0.459（いずれも劣位）、time-matched 0.793（優位）](/assets/self-improving-agents-improve-at-improving/seed-table10-arms.webp)](https://arxiv.org/abs/2612.12330)

*図：論文の Table 10。Harmful 列は、採用後にその領域を悪化させた変更の数。*

検定が買ったのは別のものでした。残した変更のうち悪いものが少ないことです。完全版が残した 117 個の変更のうち自領域を悪化させたのは 10 個、安い二つのルールではそれぞれ 210 個中 58 個、194 個中 42 個でした。ラベル自体にノイズがあるため、著者はこれを「示唆にとどまる」としています。3 シードの内訳では検定のコストは通常の生存の約 2.5 倍で、accept-all はスキャンの 29% で同じだけ成長しました。

RSI に直接かかわるのは第三の層です。v11 はエージェントに、自分の改善手順を制御する 6 つの設定のメニューを与えます。何回却下されたらある種の変更を退役させるか、原始要素の拡張の上限、発明した原始要素に何回の再現を求めるか、などです。二生涯ごとに台帳が動かす設定と方向を投票で決め、エージェントは分岐します。一方は古い設定、もう一方は新しい設定で、専用の 48 ワールドで比べます。10 シード中 9 つが少なくとも一回採用し、合計 13 回、うち 7 回は拡張上限を 80 に上げるものでした。

分母も一緒に見る必要があります。46 回のこうしたテストのうち 36 回は、二つの分岐がすべてのワールドで同じスコアでした。「安いから採用」した 12 回はすべてこの 36 回から来ています。設定は変わっても結果は何も変わらず、1 割の節約はテストの一、二生涯の間だけ成り立ち、実行全体では存在しませんでした。結果が良かったから採用されたのは 1 回だけで、著者は、分岐に差が出た 10 回のテストの中では偶然でも起こりうるので再現が必要だと注意しています。この層について論文の結論は控えめです。「より良い改善手順を持つ後継者」という定義は狭い意味でしか満たされていない。エージェントは他人が書いた選択肢の中から選んでいるだけで、新しい手順を書いてはいない。

## 手元での再実行

種エージェントのリポジトリは、安いものから高いものまで三段階の再現手段を用意しています。8 コアの Linux マシンで Python 3.12.9 と固定された依存関係を使い、`seed-growth-arxiv-v2` タグ直後のコミット `5b34300` で三つとも実行しました。

一段目の `reproduce_tables.sh` は、凍結ファイルのハッシュを確認し（すべて一致）、コミット済みの実行記録からすべての分析ファイルと論文の表を作り直します。16 秒で終わりました。スクリプト最後の `git diff` は Linux では差分を報告します。リポジトリが Windows の改行をバイトどおり保存しているためです。行末を無視すると LaTeX の表 7 つはコミット済みのものと完全に一致し、二つの JSON ファイルで 11 個の浮動小数点数が最後の 1、2 桁だけ違っていました。たとえば `0.23195853610305392` と `...395` です。[^3]

二段目の `platform_check.py` は、このマシンが参照環境と同じワールドを引くかを確かめます。7 領域のうち 5 つは一致し、metric の 2 領域は README のとおり異なりました。これらは `numpy.fft.rfft` の最後のビットと、`argsort` が等距離をどう並べるかに依存しています。

三段目は封印シードのゼロからの再実行です。リポジトリが指定しているのはシード 919127 で、論文の 10 個の封印シードのうち唯一、成長の基準を満たさなかったものです。drawn13 は 328 から 343 へ約 5% しか伸びず、基準は 15% でした。手元で同じスケジュールをゼロから実行すると 91 分 39 秒で終わり、監査は残った 12 個の変更を再生してすべて一致しました。

ただし、この実行はコミット済みの `c24` と一件ずつ同じではありません。台帳は 4 件目で早くも食い違い、場所は両プラットフォームが同じワールドを引く mech です。コミット済みの実行はここで g=8 のモデルを提案し、手元は g=6 を提案しました。プラットフォームを替えた影響は metric の 2 領域だけではありません。考えられる原因の一つは、モデルがホールドアウト尤度でグループ数を選ぶ仕組みで、候補の尤度が近いと浮動小数点の小さな差で選ばれる候補が変わりえます。

大きな結論はやはり一致します。どちらも 12 個の変更を残し、新しいホールドアウト集合では 7 領域すべてとすべてのプールが伸びました。手元では drawn13 が 328 から 377 へ +14.9% で、やはり 15% に届かず、このシードはまた成長の基準で止まりました。数字は手元の方がおおむね高く、mech は 2572 に達しました（コミット済みは 2242）。改善手順の層は違います。コミット済みの実行は設定を採用しませんでしたが、手元では 1 回、patience を 4 から 2 に下げる変更が採用されました。理由は安いからで、二つの分岐は 48 ワールドで 1569 と 1587、区間 [−2.0, +2.8] はゼロをまたぎます。これは論文が述べた「安いから採用」の場合そのもので、設定は変わっても結果は確実には良くなっていません。

[![ターミナル出力：シード 919127 を手元でゼロから再実行（r24）したホールドアウト結果と監査、その下にコミット済み c24 との領域ごとの比較。drawn13 は手元で 328 から 377、コミット済みの実行では 328 から 343](/assets/self-improving-agents-improve-at-improving/seed-rerun-terminal.webp)](https://github.com/MMWilliams/rsi)

*図：シード 919127 の手元での再実行。上半分は再実行のホールドアウト結果と監査の出力、下半分は再実行（r24）とコミット済みの実行（c24）の領域ごとの比較。*

Waiting for Gödel はコードを公開しておらず、実験には商用・オープンウェイトの 5 モデルの呼び出しが必要なため、ここでは再実行していません。Hyperagents のアブレーションもモデル API が必要なので、リポジトリのプロンプト本文だけを確認しました。

## 同じ週のほかの証拠

- **Improving the Improver**（arXiv:2612.14010、12 月 8 日、CMU）。ウェブ検索エージェントで同じ問いを立てています。作成者は実行者のハーネスも自分自身も編集し、各世代の作成者は同じ条件で同じ参照実行者を編集します。3 ベンチマーク、3 モデル、8 世代で、進化した作成者は初期のものを上回りえますが、伸びは積み上がりません。BrowseComp-Plus では第 1 世代がすでに第 8 世代の正答率の能力に並び、DeepSearchQA のテスト側ではどの後の世代も第 0 世代の F1 能力を超えません。WideSearch では第 8 世代が第 0 世代を上回るので、初代と最終世代だけを比べると再帰的改善が成功したように見えます。共進化は実行者の証拠集めを確かに精密にし、BrowseComp-Plus の証拠再現率は作成者固定のときの 82.3% から 92% 超に上がりました。[3]
- **自己訓練ループのメタ分析**（arXiv:2612.14864、12 月 9 日）。検証可能な数学・プログラミングのベンチマークで「サンプリング、選別、再訓練」を行う重み更新ループの系統的レビューで、55 研究から 720 の結果系列を抽出しています。複数ラウンドのループは正答の対数オッズを 0.35（95% 区間 0.24〜0.45）、1 ラウンドは 0.18、オンライン強化学習は 0.63 上げ、すべての予測区間が悪化を含みます。ラウンドごとに見ると増分は縮み、平均の軌跡に加速はありません。計算量をそろえた対照を報告している研究はわずかです。[4]

<figure class="not-prose my-6"><svg viewBox="0 0 700 396" role="img" aria-label="自己訓練ループを回し続けると、1 ラウンドあたりの伸びは縮み、加速しない" xmlns="http://www.w3.org/2000/svg" style="width:100%;height:auto;max-width:700px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor"><defs><marker id="ah3" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse"><path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs><text x="10" y="24" font-size="15" text-anchor="start" font-weight="bold" fill="currentColor" fill-opacity="1">自己訓練ループを回し続けると、1 ラウンドあたりの伸びは縮み、加速しない</text><text x="14" y="50" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.75">ラウンド 0 に対する対数オッズ比</text><line x1="80" y1="290.0" x2="640" y2="290.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="294.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.00</text><line x1="80" y1="235.0" x2="640" y2="235.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="239.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.25</text><line x1="80" y1="180.0" x2="640" y2="180.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="184.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.50</text><line x1="80" y1="125.0" x2="640" y2="125.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="129.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">0.75</text><line x1="80" y1="70.0" x2="640" y2="70.0" stroke="currentColor" stroke-opacity="0.13" stroke-width="1"/><text x="72" y="74.0" font-size="11" text-anchor="end" font-weight="normal" fill="currentColor" fill-opacity="0.7">1.00</text><text x="80.0" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">0</text><text x="210.2325581395349" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">1</text><text x="340.4651162790698" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">2</text><text x="470.69767441860466" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">3</text><text x="600.9302325581396" y="308" font-size="11" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.7">≥4</text><line x1="80" y1="290" x2="640" y2="290" stroke="currentColor" stroke-opacity="0.5" stroke-width="1"/><text x="360.0" y="326" font-size="11.5" text-anchor="middle" font-weight="normal" fill="currentColor" fill-opacity="0.8">ラウンド</text><polyline points="80.0,290.0 210.2,239.4 340.5,188.8 470.7,138.2 600.9,87.6" fill="none" stroke="#64748b" stroke-width="1.8" stroke-dasharray="6 4"/><text x="594.9302325581396" y="79.6" font-size="11" text-anchor="end" font-weight="normal" fill="#64748b" fill-opacity="1">0.92</text><polyline points="80.0,290.0 210.2,239.4 340.5,224.0 470.7,217.4 600.9,210.8" fill="none" stroke="#f59e0b" stroke-width="2.6"/><line x1="210.2325581395349" y1="259.2" x2="210.2325581395349" y2="219.6" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="210.2325581395349" cy="239.4" r="5" fill="#f59e0b"/><text x="219.2325581395349" y="255.4" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.23</text><line x1="340.4651162790698" y1="246.0" x2="340.4651162790698" y2="202.0" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="340.4651162790698" cy="224.0" r="5" fill="#f59e0b"/><text x="349.4651162790698" y="240.0" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.30</text><line x1="470.69767441860466" y1="250.4" x2="470.69767441860466" y2="182.2" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="470.69767441860466" cy="217.39999999999998" r="5" fill="#f59e0b"/><text x="479.69767441860466" y="233.39999999999998" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.33</text><line x1="600.9302325581396" y1="250.4" x2="600.9302325581396" y2="173.39999999999998" stroke="#f59e0b" stroke-opacity="0.8" stroke-width="1.6"/><circle cx="600.9302325581396" cy="210.8" r="5" fill="#f59e0b"/><text x="609.9302325581396" y="226.8" font-size="11" text-anchor="start" font-weight="normal" fill="#f59e0b" fill-opacity="1">0.36</text><line x1="80" y1="342" x2="106" y2="342" stroke="#f59e0b" stroke-opacity="0.9" stroke-width="2.6"/><text x="114" y="346" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">統合した平均変化（95% 区間）</text><line x1="410" y1="342" x2="436" y2="342" stroke="#64748b" stroke-width="1.8" stroke-dasharray="6 4"/><text x="444" y="346" font-size="11.5" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.95">毎ラウンド第 1 ラウンドと同じだけ伸びた場合</text><text x="10" y="388" font-size="10" text-anchor="start" font-weight="normal" fill="currentColor" fill-opacity="0.6">データ：arXiv:2612.14864 表 4（離散ループ、2 ラウンド以上を報告した系列）。破線は同論文図 10 の参照形。</text></svg></figure>

*図：自己訓練ループのラウンドごとの平均変化と、「毎ラウンド同じだけ伸びる」参照線。*

- **Verification Plateau と RVD**（arXiv:2612.12902、12 月 8 日）。ソルバーが進化するほど候補プールに正しい軌跡が含まれる割合は上がるのに、実際の正答率は追いつかず、AppWorld では差が 10 ラウンドで 8.7 から 23.8 ポイントに広がります。コミット後の実行・テストの証拠で訓練した軽量な検証器は、同じ候補プールでプロンプト選択器を AppWorld で 4.7、LiveCodeBench で 4.1 ポイント上回りました。詰まるのはまたしても「生成」ではなく「選択」です。[5]
- **HER-Bench**（arXiv:2612.09903、12 月 6 日）。エージェントが仕様から別の研究エージェントのハーネスを書き、反復して最良版を自分で選びます。ICLR 2025 論文 37 本由来の 164 タスクで、7 つの構築者の自選版はすべて初期版を上回り、平均は 4 点満点で 0.54 から 2.08 に。コードは公開。[6]
- **RSI Bench**（Scale Labs、12 月 2 日）。AI 研究開発タスク 45 個を、隠しテストでベースラインと理論上の最良値の差をどれだけ埋めたかで採点します。13 のフロンティアモデルで最良の GPT-6.2 Astra は平均 29.7%、事前学習のタスクでは 6.2% を超えるモデルはありません。測っているのは AI 研究開発のシステムを改善できるかで、改善したら改善が上手くなるかではまだありません。[7]
- **Anthropic のワーキングペーパー**（12 月 10 日）。経済学者たちが RSI の経済モデルを使い、Anthropic 版 Epoch 能力指数（AECI）の最近の加速を解釈しています。現在約 186 で、検討したケースの 69% で 2028 年末までに 300 を超える。これはまさに Waiting for Gödel が不十分だとした道、つまり能力の軌跡からフィードバックの強さを逆算するやり方です。二つの測り方は補い合います。一方はマクロな曲線を、もう一方は仕組みそのものを見ています。[8]

## 前回からの宿題

SealedLoop はまだ `ce76572` で学習スクリプトは「coming soon」のまま、Which Failure も `7088cf4` のまま、Resolution Hypothesis と ELITE にはまだコードがなく、FlashEvolve のリポジトリのアドレスはまだ開けません。BranchCert は `2638146` のままで、GEPA（v0.1.4）にも OpenEvolve（v0.4.1）にもメインブランチに同種の受け入れ判定は入っていません。OpenEvolve は 12 月 10 日にサンプルへ ALE-Bench のハーネスを加えたので、前回の比較をトークン課金で再実行しやすくなりました。SkillOpt-Lite は `4cb4eee` のままです。

## 私の見立て

今週の論文を並べると、言っていることは一つです。今の自己改善ループでは「自己」の部分は働いていて、「再帰」の部分はまだ現れていない。ハーネスを編集するエージェントはタスクスコアを上げ、種エージェントは状態を育て続け、自己訓練ループは毎ラウンド伸びる。けれど「改善者が強くなったか」だけを取り出して測ると、信号は弱くなるか、プロンプト一文や比較群一つの前で縮んでしまいます。

Waiting for Gödel のいちばん役に立つ貢献は、否定的な結論ではなく、その物差しだと思います。「標的を固定し、編集者を入れ替える」設計はハーネスに依存せず、重み、学習レシピ、ハードウェアにまで当てはめられます。著者もスレッドで、重みを固定したハーネス編集は最初のテストにすぎず、この結果はより広い自己改善が安全だという証拠でも、不可能だという証拠でもないと書いています。より良い編集を選べる編集者には、おそらく自分の重みを変えるか、少なくとも自分でボトルネックを見つけて実験を設計する力が要ります。そこまで来たとき、この物差しはそのまま使えます。

種エージェントの価値は反対側にあります。自己改善システムを誠実に報告するやり方を示しました。事前登録したルールが、著者がいちばん欲しかった主張を撤回させ、論文の最後には「支持・撤回・未提示」の主張表と自分のリポジトリの監査が付いています。これまでの回で繰り返し出てきた受け入れ判定の抜け穴や借り物の伸びに対し、この論文の答えは、まず判定ルールを固定し、それからデータに語らせることです。

最後に Hyperagents のあの一文。アブレーションの対照が環境にもともとある情報を受け取っていなければ、測った「自己改善の効果」は「探しに行くかどうか」にすぎないかもしれません。自己改善の実験をする人は、自分の対照群を一度確かめておく価値があります。

来週も追うこと：Waiting for Gödel のコードが公開されるか、編集者優位を重み更新のループに使う人が出るか。種エージェントの「より良い」採用 1 回が再現されるか。Improving the Improver と HER-Bench のリポジトリ。そして上の宿題。

[^1]: 15 個の値は論文 Figure 4 右側の表示から読んだもの。Polyglot は +0.008、+0.022、−0.036、+0.040、+0.018、Terminal-Bench 2.0 は +0.012、−0.047、+0.057、+0.010、+0.012、ARC-AGI-3 は +0.012、+0.003、−0.023、+0.009、+0.012（列の順は Kimi K3.1 Pro、Kimi K3、GLM 5.3 Flash、Sonnet 5.5、Opus 5.5）。平均はこの 15 個から計算したもので、論文自体は報告していない。

[^2]: トークンの構成数は論文 Figure 5 の棒の高さから判断した。Hyperagents の三つのプロンプトでのスコアは Figure 6 の中央値曲線から読んだ近似値で、本文に具体的な数字はない。

[^3]: リポジトリの `.gitattributes` は `* -text` で、チェックアウトがどのシステムでもコミット時のバイトと同じになり、凍結ファイルのハッシュが Windows でも成り立つ。その代わり、Linux で作り直したファイルは改行が異なる。浮動小数点の差は `analysis/review002-arms.json` と `analysis/review002-second-draw.json` にある。

## 参考文献

1. Surina, Foster, Kirsch, Hughes, *Waiting for Gödel: Do Self-Improving Agents Improve at Improving?*, arXiv:2612.06167、2026-12-03：<https://arxiv.org/abs/2612.06167>、ブログ：<https://inherentlabs.ai/research/waiting-for-godel>、著者スレッド：<https://x.com/AnjaSurina/status/2128872532161814638>
2. Williams, *A Seed Agent That Improves Its Own State: Guidance and Invention Across Seven Areas, with a Ten-Seed Replication and Preregistered Ablations*, arXiv:2612.12330、2026-12-08：<https://arxiv.org/abs/2612.12330>、コード：<https://github.com/MMWilliams/rsi>（commit `5b34300`）
3. Lu, Yang, Ao, *Improving the Improver: Does Recursive Harness Improvement Emerge in Web Search Agents?*, arXiv:2612.14010、2026-12-08：<https://arxiv.org/abs/2612.14010>
4. Garrido-Merchán, *Recursive Self-Improvement of Large Language Models: A Meta-Analysis*, arXiv:2612.14864、2026-12-09：<https://arxiv.org/abs/2612.14864>
5. Zhang et al., *When Solver Progress Outruns Selection in Self-Evolving Agents*, arXiv:2612.12902、2026-12-08：<https://arxiv.org/abs/2612.12902>
6. *HER-Bench: Can Agents Build and Evolve a Research Agent Harness?*, arXiv:2612.09903、2026-12-06：<https://arxiv.org/abs/2612.09903>、コード：<https://github.com/kekekawaii2839/her-bench>
7. Yi, Gosai, *Introducing RSI Bench: Measuring Whether AI Agents Can Improve Themselves*, Scale Labs、2026-12-02：<https://labs.scale.com/blog/rsi-bench>
8. Jones et al., *Recursive self-improvement and the pace of AI progress*, Anthropic ワーキングペーパー、2026-12-10：<https://www.anthropic.com/research/working-papers/2026-04>
9. Hyperagents 公開リポジトリ：<https://github.com/facebookresearch/HyperAgents>（commit `59a68f6`）、`meta_agent.py`
10. 当サイト：[自己進化エージェントのサーベイ](/ja/blog/self-evolving-agents-survey-2026/)、[再帰的自己改善のサーベイ（英語）](/blog/rsi-recursive-self-improvement-survey-2026/)、[第 1 回](/ja/blog/agent-evolution-resolution-hypothesis-elite/)、[第 2 回](/ja/blog/self-evolving-skills-stall-sealed-judge/)、[第 3 回](/ja/blog/evolution-vs-refinement-token-budget/)

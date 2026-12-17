#!/usr/bin/env python3
"""Inline SVG figures (cn/en/ja) for agent-evolution-resolution-hypothesis-elite. Output: one-line SVG files."""
import html, os
OUT = os.path.dirname(os.path.abspath(__file__))
BLUE, GREEN, AMBER, GRAY, RED, PURPLE = "#3b82f6", "#10b981", "#f59e0b", "#64748b", "#ef4444", "#8b5cf6"

def T(x, y, s, size=12.5, anchor="start", bold=False, op=0.95, fill="currentColor"):
    return (f'<text x="{x}" y="{y}" font-size="{size}" text-anchor="{anchor}" font-weight="{"bold" if bold else "normal"}" '
            f'fill="{fill}" fill-opacity="{op}">{html.escape(s)}</text>')
def R(x, y, w, h, color, op=0.16, rx=6, stroke=True):
    s = f' stroke="{color}" stroke-opacity="0.85" stroke-width="1.3"' if stroke else ""
    return f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{color}" fill-opacity="{op}"{s}/>'
def L(x1, y1, x2, y2, op=0.6, arrow=False, dash=False, color="currentColor", w=1.5, mid="ah"):
    a = f' marker-end="url(#{mid})"' if arrow else ""
    d = ' stroke-dasharray="4 3"' if dash else ""
    return f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{color}" stroke-opacity="{op}" stroke-width="{w}"{d}{a}/>'
def svg(w, h, label, mid, body):
    return (f'<svg viewBox="0 0 {w} {h}" role="img" aria-label="{html.escape(label)}" xmlns="http://www.w3.org/2000/svg" '
            f'style="width:100%;height:auto;max-width:{w}px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor">'
            f'<defs><marker id="{mid}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
            '<path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs>' + "".join(body) + "</svg>")

# ---------- Figure 1: resolution floor on a pp axis ----------
F1 = {
 "cn": dict(title="分辨率地板：多数方法差距落在单次运行的噪声里", axis="百分点（pp）",
   r1="单次评测噪声 σ", r1n="SSB / OfficeQA / ALFWorld 1.0–3.7，Terminal-Bench 4.5",
   r2="跑一次、评一次的总标准差", r2n="各基准中位数 1.7–4.1",
   r3="论文里新方法领先最强对手", r3n="171 个结果，中位 3.4，四分位 1.2–6.6，均无方差",
   r4="评测捷径带来的报告涨分", r4n="修好评测后中位数 17.6 → 0.8",
   foot="数据：arXiv:2611.23068 第 4 节、表 6、附录 D.3/E。浅色带为范围，竖线为中位数，灰底为单次噪声区。"),
 "en": dict(title="The resolution floor: most method gaps sit inside single-run noise", axis="percentage points (pp)",
   r1="Noise of one evaluation, σ", r1n="SSB / OfficeQA / ALFWorld 1.0–3.7, Terminal-Bench 4.5",
   r2="SD of one run evaluated once", r2n="per-benchmark medians 1.7–4.1",
   r3="New method's lead in papers", r3n="171 results, median 3.4, IQR 1.2–6.6, no variances",
   r4="Reported gains from eval shortcuts", r4n="median 17.6 → 0.8 after the grader is repaired",
   foot="Data: arXiv:2611.23068 §4, Table 6, App. D.3/E. Bands are ranges, ticks are medians, gray is single-run noise."),
 "ja": dict(title="分解能の床：手法間の差の多くは 1 回の実行のノイズに収まる", axis="パーセントポイント（pp）",
   r1="1 回の評価のノイズ σ", r1n="SSB / OfficeQA / ALFWorld 1.0–3.7、Terminal-Bench 4.5",
   r2="1 回進化・1 回評価の標準偏差", r2n="ベンチマーク別中央値 1.7–4.1",
   r3="論文で新手法が最強相手につける差", r3n="171 件、中央値 3.4、IQR 1.2–6.6、分散の報告なし",
   r4="評価の抜け穴による報告上の伸び", r4n="評価を直すと中央値 17.6 → 0.8",
   foot="データ：arXiv:2611.23068 第 4 節、表 6、付録 D.3/E。帯は範囲、縦線は中央値、灰色は単発ノイズ域。"),
}
def fig1(lang):
    t = F1[lang]; W, x0, x1 = 680, 40, 650; vmax = 20.0
    X = lambda v: x0 + (x1 - x0) * min(v, vmax) / vmax
    b = [T(10, 24, t["title"], 15, bold=True, op=1)]
    rows = [(t["r1"], t["r1n"], 1.0, 4.5, None, BLUE), (t["r2"], t["r2n"], 1.7, 4.1, None, PURPLE),
            (t["r3"], t["r3n"], 1.2, 6.6, 3.4, AMBER)]
    y = 50
    for lab, note, lo, hi, med, col in rows:
        b.append(T(x0, y, lab, 12.5, bold=True)); b.append(T(x1, y, note, 11, anchor="end", op=0.75))
        b.append(R(X(lo), y + 8, X(hi) - X(lo), 18, col, 0.28))
        if med is not None: b.append(L(X(med), y + 4, X(med), y + 30, 0.95, color=col, w=2.5))
        y += 58
    # shortcut row: 17.6 vs 0.8
    b.append(T(x0, y, t["r4"], 12.5, bold=True)); b.append(T(x1, y, t["r4n"], 11, anchor="end", op=0.75))
    b.append(R(X(10), y + 8, X(20) - X(10), 18, RED, 0.18)); b.append(L(X(17.6), y + 4, X(17.6), y + 30, 0.95, color=RED, w=2.5))
    b.append(T(X(17.6), y + 44, "17.6", 11, anchor="middle", fill=RED, op=1))
    b.append(L(X(0.8), y + 4, X(0.8), y + 30, 0.95, color=GREEN, w=2.5)); b.append(T(X(0.8) + 4, y + 44, "0.8", 11, fill=GREEN, op=1))
    b.append(L(X(17.2), y + 17, X(1.3), y + 17, 0.55, arrow=True, dash=True, mid="ah-f1"))
    y += 62
    # axis
    b.append(L(x0, y, x1, y, 0.7))
    for v in range(0, 21, 2):
        b.append(L(X(v), y, X(v), y + 5, 0.7)); b.append(T(X(v), y + 18, str(v) + ("+" if v == 20 else ""), 10.5, anchor="middle", op=0.8))
    b.append(T((x0 + x1) / 2, y + 34, t["axis"], 11, anchor="middle", op=0.8))
    # shaded noise zone
    b.insert(1, R(X(0), 40, X(4.1) - X(0), y - 40, GRAY, 0.07, rx=0, stroke=False))
    b.append(T(10, y + 56, t["foot"], 10.5, op=0.7))
    return svg(W, y + 66, t["title"], "ah-f1", b)

# ---------- Figure 2: loop and three places to intervene ----------
F2 = {
 "cn": dict(title="进化环的三步，以及这周几篇工作各自动了哪一步",
   p="提案", p1="写候选：prompt、skill、", p2="记忆、harness 代码",
   e="评测", e1="跑基准拿分数", e2="分数 = 真实质量 + 噪声",
   s="选择", s1="分数更高就接受", s2="不可逆，下一轮在新版本上改",
   rh="Resolution Hypothesis：瓶颈在这里", rh1="提案里有好东西（Quality@100 比空模型高 3.3–3.4 pp）",
   rh2="单次 rollout 选优 49.7%，LLM 评委 45.4–49.0%", rh3="对策：重复评测、过程指标、修评测、报 σ 和 τ",
   el="ELITE：干脆不在环里评测", el1="同一父代并行实现 7 个改动，读代码判断互补或冲突",
   el2="整合成一个后代，只过编译、接口、冒烟测试", el3="基准只在事后测，不回流给进化",
   gd="SAGE / GUARD：让选择更难被运气骗", gd1="逐题配对记赢和回归，回归惩罚更重",
   gd2="统计上站不住就弃权，现任版本不动",
   foot="依据：arXiv:2611.23068、arXiv:2611.21056、arXiv:2611.23476、站内 SAGE 解读。"),
 "en": dict(title="The three steps of the loop, and which step each paper this week changes",
   p="Propose", p1="write candidates: prompts, skills,", p2="memory, harness code",
   e="Evaluate", e1="run the benchmark, get a score", e2="score = true quality + noise",
   s="Select", s1="accept if the score is higher", s2="no undo: the next round edits it",
   rh="Resolution Hypothesis: the bottleneck is here", rh1="proposals contain real wins (Quality@100 is 3.3–3.4 pp above the null)",
   rh2="one-rollout selection 49.7%, LLM judges 45.4–49.0%", rh3="fix: repeat evals, process metrics, repair graders, report σ and τ",
   el="ELITE: no evaluation inside the loop", el1="7 changes built in parallel from one parent, code read for overlap or conflict",
   el2="merged into one child that only has to pass build, interface, smoke tests", el3="benchmarks run afterwards and never feed back",
   gd="SAGE / GUARD: make selection harder to fool", gd1="per-task paired ledger, regressions cost more than wins",
   gd2="abstain when the win is not significant; keep the incumbent",
   foot="Sources: arXiv:2611.23068, arXiv:2611.21056, arXiv:2611.23476, and this site's SAGE write-up."),
 "ja": dict(title="進化ループの 3 段階と、今週の論文がそれぞれ手を入れた段階",
   p="提案", p1="候補を書く：prompt、skill、", p2="メモリ、harness のコード",
   e="評価", e1="ベンチマークを回して点数を得る", e2="点数 = 真の品質 + ノイズ",
   s="選択", s1="点数が高ければ採用", s2="元に戻せず、次の回は新版を改造する",
   rh="Resolution Hypothesis：ボトルネックはここ", rh1="提案には本物の改善がある（Quality@100 はヌルより 3.3–3.4 pp 高い）",
   rh2="1 ロールアウトでの選択 49.7%、LLM 審査 45.4–49.0%", rh3="対策：評価の反復、過程指標、評価の修理、σ と τ の報告",
   el="ELITE：ループ内では評価しない", el1="同じ親から 7 つの変更を並行実装し、コードを読んで補完か衝突かを判断",
   el2="1 つの子に統合し、ビルド・インターフェース・スモークテストだけ通す", el3="ベンチマークは事後に測るだけで進化には戻さない",
   gd="SAGE / GUARD：選択を運に騙されにくくする", gd1="問題ごとに勝ちと退行を記録し、退行を重く罰する",
   gd2="統計的に勝ちと言えなければ棄権し、現行版を残す",
   foot="出典：arXiv:2611.23068、arXiv:2611.21056、arXiv:2611.23476、本サイトの SAGE 解説。"),
}
def fig2(lang):
    t = F2[lang]; W = 700
    b = [T(10, 24, t["title"], 15, bold=True, op=1)]
    bx = [(20, t["p"], t["p1"], t["p2"], GREEN), (250, t["e"], t["e1"], t["e2"], AMBER), (480, t["s"], t["s1"], t["s2"], BLUE)]
    for x, h, a, c, col in bx:
        b += [R(x, 44, 200, 78, col, 0.14), T(x + 100, 66, h, 14, anchor="middle", bold=True), T(x + 100, 88, a, 11, anchor="middle", op=0.85), T(x + 100, 106, c, 11, anchor="middle", op=0.85)]
    b += [L(220, 83, 248, 83, 0.7, arrow=True, mid="ah-f2"), L(450, 83, 478, 83, 0.7, arrow=True, mid="ah-f2"),
          f'<path d="M 580 122 C 580 150, 120 150, 120 124" fill="none" stroke="currentColor" stroke-opacity="0.5" stroke-width="1.4" stroke-dasharray="4 3" marker-end="url(#ah-f2)"/>']
    y = 172
    for head, l1, l2, l3, col, ax in [(t["rh"], t["rh1"], t["rh2"], t["rh3"], RED, 350), (t["el"], t["el1"], t["el2"], t["el3"], PURPLE, 350), (t["gd"], t["gd1"], t["gd2"], None, BLUE, 580)]:
        hgt = 82 if l3 else 64
        b += [R(20, y, 660, hgt, col, 0.08), T(34, y + 21, head, 13, bold=True, fill=col, op=1), T(34, y + 41, l1, 11.5, op=0.9), T(34, y + 59, l2, 11.5, op=0.9)]
        if l3: b.append(T(34, y + 77, l3, 11.5, op=0.9))
        y += hgt + 12
    b.append(T(10, y + 10, t["foot"], 10.5, op=0.7))
    return svg(W, y + 20, t["title"], "ah-f2", b)

# ---------- Figure 3: in-loop vs true gain ----------
F3 = {
 "cn": dict(title="环内分数涨了多少 vs 真实能力涨了多少", sub="左：论文里 8 次 SkillOpt-Lite 和 8 次 GEPA 在 Terminal-Bench 上；右：本文的玩具模型，10 轮，4000 次",
   loop="环内分数", true="重新评测 / 真实值", a="论文·环内", b="论文·重评",
   s1="σ=4.5，评 1 次", s2="σ=4.5，评 16 次", s3="σ=1，评 1 次",
   foot="论文数值是范围（6.9–9.0 与 +0.4 到 −3.2 pp），画成区间。模型设定见正文。"),
 "en": dict(title="How much the in-loop score rose vs how much capability rose", sub="Left: 8 SkillOpt-Lite and 8 GEPA runs on Terminal-Bench in the paper. Right: this post's toy model, 10 rounds, 4,000 runs",
   loop="in-loop score", true="re-evaluated / true", a="in-loop", b="re-eval",
   s1="σ=4.5, 1 eval", s2="σ=4.5, 16 evals", s3="σ=1, 1 eval",
   foot="Paper values are ranges (6.9 to 9.0 and +0.4 to −3.2 pp), drawn as intervals. The model setup is described in the text."),
 "ja": dict(title="ループ内の点数の伸び vs 実力の伸び", sub="左：論文の Terminal-Bench 上の SkillOpt-Lite 8 回と GEPA 8 回。右：本稿のおもちゃモデル、10 ラウンド、4000 回",
   loop="ループ内の点数", true="再評価 / 真の値", a="ループ内", b="再評価",
   s1="σ=4.5、評価 1 回", s2="σ=4.5、評価 16 回", s3="σ=1、評価 1 回",
   foot="論文の値は範囲（6.9〜9.0 と +0.4〜−3.2 pp）なので区間で描いた。モデルの設定は本文を参照。"),
}
def fig3(lang):
    t = F3[lang]; W, H = 680, 392; y0, ytop = 270, 80  # y0 = 0 pp, scale: 10 pp = 150 px
    Y = lambda v: y0 - v * 15
    b = [T(10, 24, t["title"], 15, bold=True, op=1), T(10, 44, t["sub"], 10.5, op=0.75)]
    b.append(L(40, Y(0), 660, Y(0), 0.6))
    for v in (-4, 0, 4, 8):
        b += [L(36, Y(v), 40, Y(v), 0.6), T(32, Y(v) + 4, f"{v:+d}" if v else "0", 10, anchor="end", op=0.75), L(40, Y(v), 660, Y(v), 0.12, dash=True)]
    # paper intervals
    b += [R(70, Y(9.0), 50, Y(6.9) - Y(9.0), BLUE, 0.45), T(95, y0 + 82, t["a"], 10.5, anchor="middle"),
          R(140, Y(0.4), 50, Y(-3.2) - Y(0.4), AMBER, 0.45), T(165, y0 + 82, t["b"], 10.5, anchor="middle")]
    b.append(L(225, 70, 225, 330, 0.3, dash=True))
    sims = [(t["s1"], 8.4, 1.7), (t["s2"], 7.0, 6.2), (t["s3"], 7.1, 6.3)]
    x = 260
    for lab, lp, tr in sims:
        b += [R(x, Y(lp), 38, Y(0) - Y(lp), BLUE, 0.45), T(x + 19, Y(lp) - 5, f"+{lp}", 10.5, anchor="middle"),
              R(x + 44, Y(tr), 38, Y(0) - Y(tr), AMBER, 0.45), T(x + 63, Y(tr) - 5, f"+{tr}", 10.5, anchor="middle"),
              T(x + 41, y0 + 82, lab, 10.5, anchor="middle")]
        x += 135
    b += [R(470, 58, 12, 12, BLUE, 0.45), T(488, 68, t["loop"], 11), R(570, 58, 12, 12, AMBER, 0.45), T(588, 68, t["true"], 11)]
    b.append(T(10, H - 8, t["foot"], 10.5, op=0.7))
    return svg(W, H, t["title"], "ah-f3", b)

for lang in ("cn", "en", "ja"):
    for name, fn in (("floor", fig1), ("loop", fig2), ("inloop", fig3)):
        open(os.path.join(OUT, f"{name}-{lang}.svg"), "w").write(fn(lang))
print("ok")

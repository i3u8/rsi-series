#!/usr/bin/env python3
"""Inline SVGs (cn/en/ja) for self-evolving-skills-stall-sealed-judge. Numbers only from the article sources / ledger runs."""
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
def C(x, y, r, color): return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>'
def P(pts, color, w=2.2): return f'<polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in pts)}" fill="none" stroke="{color}" stroke-width="{w}"/>'
def svg(w, h, label, mid, body):
    return (f'<svg viewBox="0 0 {w} {h}" role="img" aria-label="{html.escape(label)}" xmlns="http://www.w3.org/2000/svg" '
            f'style="width:100%;height:auto;max-width:{w}px;display:block;margin:0 auto;font-family:inherit;color:inherit" fill="currentColor">'
            f'<defs><marker id="{mid}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
            '<path d="M0,0 L10,5 L0,10 z" fill="currentColor" fill-opacity="0.7"/></marker></defs>' + "".join(body) + "</svg>")

# ---------- Fig A: skill gain vs harness level (Qwen3.5-9B, ledger) ----------
FA = {
 "cn": dict(title="同一个冻结的 skill，harness 每升一级，它值多少分都在变", y="比不加 skill 多几分",
   h=["H0 最简", "H1 +答题接口", "H2 +报错重试", "H3 +反思一次"],
   s1="被吸收：SQuAD + Trace2Skill（教的是答题格式）", s2="被救回：FullWiki + Direct（错误动作被报错拦住）", s3="保住：UCSB SOP + SkillOpt（补上不报错的前置检查）",
   foot="数据：Qwen3.5-9B，Default 预算，3 次重复的均值，由公开执行账本重算（arXiv:2611.29290）。"),
 "en": dict(title="One frozen skill, four harness levels: its value keeps changing", y="gain over NoSkill (points)",
   h=["H0 minimal", "H1 +interface", "H2 +errors, retries", "H3 +one revision"],
   s1="Absorbed: SQuAD + Trace2Skill (it teaches answer format)", s2="Rescued: FullWiki + Direct (bad actions now return errors)", s3="Preserved: UCSB SOP + SkillOpt (adds a check that raises no error)",
   foot="Data: Qwen3.5-9B, Default budget, mean of 3 repeats, recomputed from the public ledger (arXiv:2611.29290)."),
 "ja": dict(title="同じ凍結 skill でも、harness を一段上げるたびに価値が変わる", y="NoSkill からの上積み（pt）",
   h=["H0 最小", "H1 +回答 IF", "H2 +エラー・再試行", "H3 +見直し 1 回"],
   s1="吸収：SQuAD + Trace2Skill（教えているのは回答形式）", s2="救済：FullWiki + Direct（誤った操作にエラーが返る）", s3="維持：UCSB SOP + SkillOpt（エラーの出ない前提チェックを補う）",
   foot="データ：Qwen3.5-9B、Default 予算、3 回反復の平均。公開実行台帳から再計算（arXiv:2611.29290）。"),
}
SER = [([66.2, 18.4, 2.2, -0.1], BLUE), ([-22.8, -22.0, 1.7, 2.9], AMBER), ([13.5, 15.2, 13.3, 3.6], GREEN)]
OFF = {(BLUE, 2): (0, 18, "middle"), (BLUE, 3): (0, 18, "middle"),
       (AMBER, 2): (-8, -6, "end"), (AMBER, 3): (-8, 16, "end"), (GREEN, 1): (7, 16, "start"), (GREEN, 3): (0, -10, "middle")}
def figA(lang):
    t = FA[lang]; W, H = 700, 400; x0, x1, y0, y1 = 80, 660, 70, 290; vmin, vmax = -30, 70
    Y = lambda v: y1 - (v - vmin) / (vmax - vmin) * (y1 - y0)
    X = lambda i: x0 + i * (x1 - x0) / 3
    b = [T(10, 24, t["title"], 15, bold=True, op=1)]
    for v in (-20, 0, 20, 40, 60):
        b.append(L(x0 - 6, Y(v), x1, Y(v), 0.18 if v else 0.55, w=1))
        b.append(T(x0 - 10, Y(v) + 4, f"{v:+d}" if v else "0", 11, anchor="end", op=0.7))
    b.append(T(14, 52, t["y"], 11.5, op=0.75))
    for i, lab in enumerate(t["h"]): b.append(T(X(i), y1 + 22, lab, 11.5, anchor="middle", op=0.85))
    for vals, col in SER:
        pts = [(X(i), Y(v)) for i, v in enumerate(vals)]
        b.append(P(pts, col))
        for i, ((x, y), v) in enumerate(zip(pts, vals)):
            dx, dy, an = OFF.get((col, i), (7, -7, "start"))
            b.append(C(x, y, 4, col)); b.append(T(x + dx, y + dy, f"{v:+.1f}".replace("-", "−"), 10.5, anchor=an, fill=col, op=1))
    ly = y1 + 48
    for k, col in zip(("s1", "s2", "s3"), (BLUE, AMBER, GREEN)):
        b.append(R(x0, ly - 9, 12, 10, col, 0.9, rx=2, stroke=False)); b.append(T(x0 + 18, ly, t[k], 11.5)); ly += 18
    b.append(T(10, H - 6, t["foot"], 10, op=0.6))
    return svg(W, H + 4, t["title"], "ah-a", b)

# ---------- Fig B: where a reported gain can be fake, and what catches each part ----------
FB = {
 "cn": dict(title="环内报告的涨分，要过三道关才算真进步", g0="环内报告的涨分", g0n="在线裁判在自己的数据上打的分",
   g1="环内数据上的真实涨分", g2="密封池上的涨分", g3="能力上的真涨分",
   e1="裁判误差 E", e1n="分类器在一代里把 196 次失败中的 65 次判成成功",
   e2="迁移缺口 T", e2n="自己的帧上 +0.047～+0.058，没见过的城市 −0.107～−0.075",
   e3="池子本身的捷径", e3n="LiveMath 有元选项的 53 题，SealedLoop 门 100/100 放行",
   c1="换更强的裁判只能减小它", c2="只有密封池能看见", c3="密封也看不见：拆题、单条规则测试",
   foot="E、T 的例子来自 SealedLoop（arXiv:2611.33794）；第三关的例子是本文在公开 skill 账本上的实测。"),
 "en": dict(title="A gain reported inside the loop has to clear three gates", g0="Gain the loop reports", g0n="in-loop judge, on the loop's own data",
   g1="True gain on loop data", g2="Gain on the sealed pool", g3="Real capability gain",
   e1="Judge error E", e1n="a classifier passed 65 of 196 failures in one generation",
   e2="Transfer gap T", e2n="+0.047 to +0.058 on own frames, −0.107 to −0.075 in an unseen city",
   e3="Shortcut inside the pool", e3n="53 LiveMath items with the meta-option: gate keeps 100/100",
   c1="a stronger judge only shrinks it", c2="only a sealed pool exposes it", c3="sealing misses it: split items, one-rule test",
   foot="E and T examples: SealedLoop (arXiv:2611.33794). Third gate: this article's run on the public skill ledger."),
 "ja": dict(title="ループ内で報告された伸びが本物になるまでの三つの関門", g0="ループが報告する伸び", g0n="ループ内の審判が自分のデータで採点",
   g1="ループ内データの真の伸び", g2="封印プールでの伸び", g3="能力としての本当の伸び",
   e1="審判誤差 E", e1n="分類器が 1 世代で失敗 196 件中 65 件を成功と判定",
   e2="移転ギャップ T", e2n="自分のフレームで +0.047〜+0.058、未見の都市で −0.107〜−0.075",
   e3="プール自体の抜け穴", e3n="メタ選択肢つき LiveMath 53 問：ゲートは 100/100 で採用",
   c1="強い審判でも縮むだけ", c2="封印プールでしか見えない", c3="封印でも見えない：問題分割・1 ルール検査",
   foot="E と T の例は SealedLoop（arXiv:2611.33794）。三つ目は本記事が公開 skill 台帳で実測した例。"),
}
def figB(lang):
    t = FB[lang]; W, H = 700, 470
    b = [T(10, 24, t["title"], 15, bold=True, op=1)]
    xs = [20, 190, 360, 530]; bw = 150
    cols = [GRAY, BLUE, PURPLE, GREEN]
    labs = [t["g0"], t["g1"], t["g2"], t["g3"]]
    for i, (x, c, lab) in enumerate(zip(xs, cols, labs)):
        b.append(R(x, 46, bw, 58, c, 0.15)); b.append(T(x + bw / 2, 80, lab, 12, anchor="middle", bold=True))
        if i < 3:
            b.append(L(x + bw, 75, xs[i + 1] - 2, 75, 0.7, arrow=True, mid="ah-b"))
            b.append(T(x + bw + 10, 66, ["E", "T", "!"][i], 11, anchor="middle", bold=True, fill=[AMBER, RED, PURPLE][i], op=1))
    b.append(T(20 + bw / 2, 120, t["g0n"], 10, anchor="middle", op=0.65))
    rows = [(t["e1"], t["e1n"], t["c1"], AMBER, 1), (t["e2"], t["e2n"], t["c2"], RED, 2), (t["e3"], t["e3n"], t["c3"], PURPLE, 3)]
    y = 150
    for name, note, catch, col, k in rows:
        b.append(R(20, y, 660, 84, col, 0.07))
        b.append(T(36, y + 24, name, 13, bold=True, fill=col, op=1))
        b.append(T(36, y + 46, note, 11.5, op=0.9))
        b.append(T(36, y + 68, "→ " + catch, 11.5, bold=True, op=0.9))
        y += 96
    b.append(T(10, H - 8, t["foot"], 10, op=0.6))
    return svg(W, H, t["title"], "ah-b", b)

# ---------- Fig C: peeking vs anytime-valid gate under a no-gain null ----------
FC = {
 "cn": dict(title="没有真涨分时，边看边判会放行多少", nom="名义水平 5%", a="t 检验，每 10 题看一次", b="SealedLoop 的下注置信序列门",
   r1="Hotpot FullWiki，Direct（300 题）", r2="Spreadsheet，Trace2Skill（280 题）",
   foot="真实配对差随机翻符号构造零假设，各 1000 次；本文用 sealedloop.gate_path 实测。"),
 "en": dict(title="With no real gain, how often does a peeking rule keep the candidate?", nom="nominal 5%", a="t-test re-read every 10 items", b="SealedLoop's betting confidence-sequence gate",
   r1="Hotpot FullWiki, Direct (300 items)", r2="Spreadsheet, Trace2Skill (280 items)",
   foot="Null built by random sign flips of real paired differences, 1000 sims each; run with sealedloop.gate_path."),
 "ja": dict(title="本当の伸びがないとき、途中で何度も見る判定はどれだけ採用してしまうか", nom="名目水準 5%", a="t 検定を 10 問ごとに再読", b="SealedLoop の賭け型信頼系列ゲート",
   r1="Hotpot FullWiki、Direct（300 問）", r2="Spreadsheet、Trace2Skill（280 問）",
   foot="実際の対差の符号をランダムに反転して帰無を作成、各 1000 回。sealedloop.gate_path で実測。"),
}
def figC(lang):
    t = FC[lang]; W, H = 700, 300; x0, x1 = 250, 660; vmax = 25.0
    X = lambda v: x0 + (x1 - x0) * v / vmax
    b = [T(10, 24, t["title"], 15, bold=True, op=1)]
    data = [(t["r1"], 22.9, 1.0), (t["r2"], 22.6, 1.1)]
    y = 60
    for lab, a, g in data:
        b.append(T(20, y + 22, lab, 12, bold=True))
        b.append(R(x0, y, X(a) - x0, 18, RED, 0.75, rx=3, stroke=False)); b.append(T(X(a) + 6, y + 14, f"{a:.1f}%", 11.5, fill=RED, op=1))
        b.append(R(x0, y + 24, max(X(g) - x0, 2), 18, GREEN, 0.85, rx=3, stroke=False)); b.append(T(X(g) + 6, y + 38, f"{g:.1f}%", 11.5, fill=GREEN, op=1))
        y += 80
    b.append(L(X(5), 50, X(5), y - 10, 0.7, dash=True)); b.append(T(X(5) + 4, 48, t["nom"], 10.5, op=0.75))
    for v in (0, 10, 20): b.append(T(X(v), y + 4, f"{v}%", 10.5, anchor="middle", op=0.6))
    ly = y + 30
    b.append(R(20, ly - 10, 12, 10, RED, 0.75, rx=2, stroke=False)); b.append(T(38, ly, t["a"], 11.5))
    b.append(R(330, ly - 10, 12, 10, GREEN, 0.85, rx=2, stroke=False)); b.append(T(348, ly, t["b"], 11.5))
    b.append(T(10, H - 8, t["foot"], 10, op=0.6))
    return svg(W, H, t["title"], "ah-c", b)

for lang in ("cn", "en", "ja"):
    for name, f in (("ladder", figA), ("gates", figB), ("peek", figC)):
        open(f"{OUT}/{name}-{lang}.svg", "w").write(f(lang))
print("ok")

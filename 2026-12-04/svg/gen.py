#!/usr/bin/env python3
"""Inline SVGs (cn/en/ja) for RSI issue 3. Numbers only from the cited papers and local runs."""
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

# ---------- Fig 1: programs tested vs score, ALE-Bench fourth batch (arXiv:2611.40326 Table 1) ----------
F1 = {
 "cn": dict(title="同样 600k token：测得多不等于分高，改得多才高", x="每题测试的程序数", y="AtCoder 表现分（官方规则，5 个公开用例）",
   names={"bon": "Best-of-N（只写不改）", "port": "ShinkaEvolve 移植版（带档案）", "seq": "顺序修改", "aide": "AIDE", "ind": "独立修改", "fe": "FlashEvolve"},
   ref="修改类", arc="不修改或带档案",
   foot="数据：ALE-Bench 40 题，Claude Sonnet 4.6，预注册第四批，每种搜索 3 次运行的均值（arXiv:2611.40326 表 1）。"),
 "en": dict(title="Same 600k tokens: testing more programs does not win, refining does", x="programs tested per problem", y="AtCoder performance (official rules, 5 public cases)",
   names={"bon": "Best-of-N (never revises)", "port": "ShinkaEvolve port (archive)", "seq": "Sequential refinement", "aide": "AIDE", "ind": "Independent refinement", "fe": "FlashEvolve"},
   ref="refinement", arc="no revision or archive",
   foot="Data: ALE-Bench, 40 problems, Claude Sonnet 4.6, pre-registered fourth batch, mean of 3 runs per search (arXiv:2611.40326, Table 1)."),
 "ja": dict(title="同じ 600k トークン：たくさん試すより、直し続ける方が高い", x="1 問あたりに試したプログラム数", y="AtCoder パフォーマンス（公式ルール、公開ケース 5 件）",
   names={"bon": "Best-of-N（書くだけ）", "port": "ShinkaEvolve 移植版（アーカイブ付き）", "seq": "逐次修正", "aide": "AIDE", "ind": "独立修正", "fe": "FlashEvolve"},
   ref="修正系", arc="修正なし・アーカイブ付き",
   foot="データ：ALE-Bench 40 問、Claude Sonnet 4.6、事前登録の第 4 バッチ、各探索 3 回の平均（arXiv:2611.40326 表 1）。"),
}
PTS1 = [("bon", 96, 1426, RED), ("port", 27, 1402, RED), ("seq", 36, 1458, BLUE), ("aide", 47, 1429, BLUE), ("ind", 54, 1560, BLUE), ("fe", 41, 1542, BLUE)]
LAB1 = {"bon": (-8, -10, "end"), "port": (10, 16, "start"), "seq": (10, -8, "start"), "aide": (10, 16, "start"), "ind": (10, 4, "start"), "fe": (-10, -10, "end")}
def fig1(lang):
    t = F1[lang]; W, H = 700, 380; x0, x1, y0, y1 = 80, 660, 60, 290
    xmin, xmax, vmin, vmax = 0, 110, 1380, 1600
    X = lambda v: x0 + (v - xmin) / (xmax - xmin) * (x1 - x0)
    Y = lambda v: y1 - (v - vmin) / (vmax - vmin) * (y1 - y0)
    b = [T(10, 24, t["title"], 15, bold=True, op=1), T(14, 46, t["y"], 11.5, op=0.75)]
    for v in (1400, 1450, 1500, 1550, 1600):
        b.append(L(x0, Y(v), x1, Y(v), 0.15, w=1)); b.append(T(x0 - 8, Y(v) + 4, str(v), 11, anchor="end", op=0.7))
    for v in (0, 20, 40, 60, 80, 100):
        b.append(T(X(v), y1 + 18, str(v), 11, anchor="middle", op=0.7))
    b.append(L(x0, y1, x1, y1, 0.5, w=1)); b.append(T((x0 + x1) / 2, y1 + 38, t["x"], 11.5, anchor="middle", op=0.8))
    for k, n, s, col in PTS1:
        b.append(C(X(n), Y(s), 6, col))
        dx, dy, an = LAB1[k]
        b.append(T(X(n) + dx, Y(s) + dy, f'{t["names"][k]}  {s}', 11.5, anchor=an, fill=col, op=1))
    ly = y1 + 58
    b.append(C(x0 + 6, ly - 4, 6, BLUE)); b.append(T(x0 + 18, ly, t["ref"], 11.5))
    b.append(C(x0 + 186, ly - 4, 6, RED)); b.append(T(x0 + 198, ly, t["arc"], 11.5))
    b.append(T(10, H - 8, t["foot"], 10, op=0.6))
    return svg(W, H + 10, t["title"], "ah1", b)

# ---------- Fig 3: acceptance gates, share of table read vs wrong verdicts (arXiv:2611.41181 Table 2, replayed locally) ----------
F3 = {
 "cn": dict(title="验收门读了多少分数，又判错了多少", a="读了整张分数表的比例", w="判错的比例",
   wa="错误接受（留下了不合格的候选）", wn="错误判「没有更好的」（漏掉了合格的候选）",
   rows=["BranchCert-Σ+H", "GEPA 流水线†", "固定随机子集（同样读量）", "小批量门†，3 题", "小批量门†，10 题", "小批量门†，30 题"],
   foot=["数据：6 条 Qwen3.5-9B 自改系统提示的链，48 轮各 8 种读取顺序，共 384 次；以完整分数表的结论为准。",
         "† 作者在 GEPA 的规则上加了对照小批量。本地重放 1,920 次与论文表 2 逐条一致（arXiv:2611.41181）。"]),
 "en": dict(title="How much of the score table each gate reads, and how often it is wrong", a="share of the score table read", w="wrong verdicts",
   wa="wrong accept (keeps a non-qualifying candidate)", wn="wrong none-better (misses a qualifying one)",
   rows=["BranchCert-Σ+H", "GEPA pipeline†", "Random subset, matched size", "Minibatch gate†, 3 tasks", "Minibatch gate†, 10 tasks", "Minibatch gate†, 30 tasks"],
   foot=["Data: six Qwen3.5-9B chains that rewrite their own system prompt, 48 rounds x 8 reading orders = 384 runs.",
         "The complete table defines the right verdict. † GEPA rules extended with a control minibatch by the authors.",
         "The local replay of 1,920 runs matches Table 2 record by record (arXiv:2611.41181)."]),
 "ja": dict(title="受け入れゲートはスコア表をどれだけ読み、どれだけ誤るか", a="スコア表を読んだ割合", w="誤判定の割合",
   wa="誤採用（基準を満たさない候補を残す）", wn="誤った「改善なし」（基準を満たす候補を見落とす）",
   rows=["BranchCert-Σ+H", "GEPA パイプライン†", "同じ読み量のランダム部分集合", "ミニバッチゲート†、3 問", "ミニバッチゲート†、10 問", "ミニバッチゲート†、30 問"],
   foot=["データ：Qwen3.5-9B が自分のシステムプロンプトを書き換える 6 本の連鎖、48 ラウンド × 8 通りの読み順で計 384 回。",
         "完全なスコア表の結論を正解とする。† 著者が GEPA の規則に対照ミニバッチを加えたもの。ローカル再実行 1,920 回は表 2 と一致。"]),
}
DATA3 = [(19.376, 0.0, 0.0), (17.992, 0.0, 10.4167), (19.346, 16.9271, 4.1667), (0.240, 57.8125, 3.6458), (0.623, 78.6458, 2.0833), (1.900, 77.0833, 1.0417)]
def fig3(lang):
    t = F3[lang]; W, H = 700, 350; lx, ax, wx, bw = 10, 230, 440, 190
    b = [T(10, 24, t["title"], 15, bold=True, op=1), T(ax, 52, t["a"], 11.5, op=0.75), T(wx, 52, t["w"], 11.5, op=0.75)]
    y = 66
    for name, (rd, wa, wn) in zip(t["rows"], DATA3):
        b.append(T(lx, y + 13, name, 12, op=0.95, bold=name.startswith("BranchCert")))
        b.append(R(ax, y, bw * rd / 25.0, 18, BLUE, 0.85, rx=3, stroke=False))
        b.append(T(ax + bw * rd / 25.0 + 6, y + 13, f"{rd:.1f}%", 11.5, fill=BLUE, op=1))
        w1 = bw * wa / 100.0; w2 = bw * wn / 100.0
        if w1: b.append(R(wx, y, w1, 18, RED, 0.8, rx=2, stroke=False))
        if w2: b.append(R(wx + w1, y, w2, 18, AMBER, 0.85, rx=2, stroke=False))
        b.append(T(wx + w1 + w2 + 6, y + 13, f"{wa + wn:.1f}%", 11.5, fill=RED if wa else AMBER, op=1))
        y += 30
    b.append(T(ax, y + 6, "0–25%", 10, op=0.55)); b.append(T(wx, y + 6, "0–100%", 10, op=0.55))
    y += 26
    b.append(R(wx - 200, y - 9, 12, 10, RED, 0.8, rx=2, stroke=False)); b.append(T(wx - 182, y, t["wa"], 11))
    y += 18
    b.append(R(wx - 200, y - 9, 12, 10, AMBER, 0.85, rx=2, stroke=False)); b.append(T(wx - 182, y, t["wn"], 11))
    yy = y + 26
    for p in t["foot"]:
        b.append(T(10, yy, p, 10, op=0.6)); yy += 14
    return svg(W, yy, t["title"], "ah3", b)

if __name__ == "__main__":
    import sys
    figs = {"budget": fig1, "gates": fig3}
    for name, fn in figs.items():
        for lang in ("cn", "en", "ja"):
            open(os.path.join(OUT, f"{name}-{lang}.svg"), "w").write(fn(lang))
    print("ok")

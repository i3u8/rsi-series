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

# ---------- Fig 1: lineage vs editor swap (arXiv:2612.06167 Sec. 2-3) ----------
F1 = {
 "cn": dict(title="涨分曲线混了两件事，固定靶子才能拆开", l="左：沿谱系看涨分", r="右：同一个靶子，换编辑者",
   l1="每一步换了编辑者，也换了被改的靶子", l2="g 变小可能是靶子没空间了；变大可能只是靶子好改",
   ed="编辑者", tg="靶子", init="初始 A0", evo="进化后 Ak", same="同一个靶子 B（同预算、同日志）",
   adv="编辑者优势 = r(B 被 Ak 改) − r(B 被 A0 改)", ill="示意：分数越接近 100%，能涨的空间越小", foot="依据 arXiv:2612.06167 第 2–3 节的定义绘制。论文在 3 个靶子上各改 3 次取平均。"),
 "en": dict(title="A score curve mixes two things; a fixed target separates them", l="Left: gains along the lineage", r="Right: same target, swap the editor",
   l1="Each step changes the editor and the target", l2="Smaller g may mean less headroom; larger g may mean an easier target",
   ed="editor", tg="target", init="initial A0", evo="evolved Ak", same="same target B (same budget, same logs)",
   adv="editor advantage = r(B edited by Ak) − r(B edited by A0)", ill="Illustration: the closer to 100%, the less room to gain", foot="Drawn from the definitions in arXiv:2612.06167, Sections 2–3. The paper averages 3 edits on each of 3 targets."),
 "ja": dict(title="スコアの曲線は二つを混ぜている。標的を固定すれば分けられる", l="左：系譜に沿った伸び", r="右：同じ標的で編集者を入れ替える",
   l1="一歩ごとに編集者も標的も変わる", l2="g が縮むのは伸びしろ不足かも、増えるのは標的が易しいだけかも",
   ed="編集者", tg="標的", init="初期 A0", evo="進化後 Ak", same="同じ標的 B（同じ予算・同じログ）",
   adv="編集者優位 = r(Ak が編集した B) − r(A0 が編集した B)", ill="模式図：100% に近いほど伸びしろは小さい", foot="arXiv:2612.06167 第 2–3 節の定義に基づいて作図。論文は標的 3 つ × 各 3 回の編集の平均。"),
}
def fig1(lang):
    t = F1[lang]; W, H = 720, 400
    b = [T(10, 24, t["title"], 15, bold=True, op=1)]
    b.append(T(20, 56, t["l"], 12.5, bold=True)); b.append(T(380, 56, t["r"], 12.5, bold=True))
    # left: lineage
    xs = [40, 135, 230, 325]
    for i, x in enumerate(xs):
        b.append(R(x - 2, 90, 52, 34, PURPLE if i else BLUE, 0.18)); b.append(T(x + 24, 112, f"A{i}", 13, anchor="middle", bold=True))
    for i in range(3):
        b.append(L(xs[i] + 52, 107, xs[i + 1] - 4, 107, 0.7, arrow=True, mid="ah1"))
        b.append(T((xs[i] + xs[i + 1] + 48) / 2, 84, f"g{i}", 11.5, anchor="middle", op=0.8))
    b.append(T(20, 152, t["l1"], 11.5, op=0.85)); b.append(T(20, 172, t["l2"], 11.5, op=0.85))
    # small headroom bars under left
    vals = [0.55, 0.70, 0.78, 0.82]
    for i, x in enumerate(xs):
        h = vals[i] * 110
        b.append(R(x + 10, 320 - h, 30, h, GRAY, 0.25, rx=3))
    b.append(L(30, 210, 380, 210, 0.35, dash=True, w=1)); b.append(T(32, 204, "100%", 10.5, op=0.6))
    b.append(L(30, 320, 370, 320, 0.4, w=1)); b.append(T(30, 340, t["ill"], 10.5, op=0.6))
    # divider
    b.append(L(365, 50, 365, 340, 0.2, w=1))
    # right: editor swap
    b.append(R(395, 92, 120, 36, BLUE, 0.18)); b.append(T(455, 115, t["init"], 12.5, anchor="middle", bold=True))
    b.append(R(395, 232, 120, 36, PURPLE, 0.18)); b.append(T(455, 255, t["evo"], 12.5, anchor="middle", bold=True))
    b.append(R(560, 160, 140, 36, AMBER, 0.18)); b.append(T(630, 183, "B", 13, anchor="middle", bold=True))
    b.append(T(716, 150, t["same"], 10.5, anchor="end", op=0.8))
    b.append(L(515, 115, 565, 165, 0.7, arrow=True, mid="ah1", color=BLUE))
    b.append(L(515, 250, 565, 195, 0.7, arrow=True, mid="ah1", color=PURPLE))
    b.append(T(400, 80, t["ed"], 10.5, op=0.6)); b.append(T(565, 214, t["tg"], 10.5, op=0.6))
    b.append(R(385, 292, 325, 34, GREEN, 0.12)); b.append(T(547, 314, t["adv"], 11.5, anchor="middle", bold=True))
    b.append(T(10, H - 30, t["foot"], 10, op=0.6))
    return svg(W, H - 10, t["title"], "ah1", b)

# ---------- Fig 2: seed agent arms, ten seeds (arXiv:2612.12330 Table 10) ----------
F2 = {
 "cn": dict(title="去掉验收检验长得一样多；去掉学到的引导就几乎不长",
   sub="平均对数增长 G（7 个领域，10 颗种子，留出集），括号里是「保留后反而让本领域变差」的改动数",
   names={"full": "完整 agent", "accept-all": "全部接受", "point": "半集点估计", "matched": "全部接受 + 把检验的扫描花在经验上",
          "time-matched": "全部接受 + 同样的墙钟时间", "frequency": "频率先验代替模型", "no-invention": "不发明新原语", "no-guidance": "不学搜索引导"},
   harm="变差", foot="数据：arXiv:2612.12330 表 10（元层关闭）。区间不跨零时判领先或落后：matched、time-matched 领先，后三者落后。"),
 "en": dict(title="Dropping the acceptance test grows as much; dropping learned guidance barely grows",
   sub="Mean log growth G (7 areas, 10 seeds, held-out sets); in brackets, kept changes that made their own area worse",
   names={"full": "full agent", "accept-all": "accept all", "point": "point gain, half set", "matched": "accept all + spend test scans on experience",
          "time-matched": "accept all + same wall-clock time", "frequency": "frequency prior for the model", "no-invention": "no invention", "no-guidance": "no learned guidance"},
   harm="harmful", foot="Data: arXiv:2612.12330, Table 10 (meta-level off). Ahead/behind when the interval excludes zero: matched and time-matched ahead, last three behind."),
 "ja": dict(title="受け入れ検定を外しても同じだけ伸び、学習した誘導を外すとほぼ伸びない",
   sub="平均対数成長 G（7 領域、10 シード、保留セット）。括弧内は採用後に自領域を悪化させた変更の数",
   names={"full": "完全なエージェント", "accept-all": "すべて受け入れ", "point": "半分のセットで点推定", "matched": "すべて受け入れ＋検定分を経験に回す",
          "time-matched": "すべて受け入れ＋同じ実時間", "frequency": "モデルの代わりに頻度事前分布", "no-invention": "原始要素を発明しない", "no-guidance": "探索誘導を学ばない"},
   harm="悪化", foot="データ：arXiv:2612.12330 表 10（メタ層オフ）。区間がゼロをまたがなければ優劣を判定：matched と time-matched が優位、下の 3 つが劣位。"),
}
ARMS = [("matched", 0.827, None, GREEN), ("time-matched", 0.793, None, GREEN), ("point", 0.768, "42/194", GRAY), ("accept-all", 0.737, "58/210", GRAY),
        ("full", 0.721, "10/117", BLUE), ("frequency", 0.533, None, RED), ("no-invention", 0.459, None, RED), ("no-guidance", 0.016, None, RED)]
def fig2(lang):
    t = F2[lang]; W = 720; x0, x1 = 300, 640; top = 74; bh = 26; gap = 10
    X = lambda v: x0 + v / 0.9 * (x1 - x0)
    b = [T(10, 24, t["title"], 15, bold=True, op=1), T(10, 46, t["sub"], 11, op=0.75)]
    for v in (0, 0.2, 0.4, 0.6, 0.8):
        b.append(L(X(v), top - 6, X(v), top + len(ARMS) * (bh + gap), 0.12, w=1))
        b.append(T(X(v), top + len(ARMS) * (bh + gap) + 14, f"{v:.1f}", 10.5, anchor="middle", op=0.65))
    for i, (k, g, harm, col) in enumerate(ARMS):
        y = top + i * (bh + gap)
        b.append(T(x0 - 10, y + 17, t["names"][k], 11.5, anchor="end"))
        b.append(R(x0, y, max(X(g) - x0, 2), bh, col, 0.3 if k != "full" else 0.45, rx=3))
        lab = f"{g:.3f}" + (f"  ({t['harm']} {harm})" if harm else "")
        b.append(T(X(g) + 6, y + 17, lab, 11, op=0.9))
    H = top + len(ARMS) * (bh + gap) + 44
    b.append(T(10, H - 6, t["foot"], 10, op=0.6))
    return svg(W, H + 4, t["title"], "ah2", b)

# ---------- Fig 3: meta-analysis, change by round (arXiv:2612.14864 Table 4, Fig. 10 reference shape) ----------
F3 = {
 "cn": dict(title="自训练环多跑几轮：每轮增量在缩，没有加速", y="相对第 0 轮的对数几率比", x="轮次",
   obs="离散环汇总的平均变化（95% 区间）", ref="若每轮增量不变（t × 第 1 轮）", foot="数据：arXiv:2612.14864 表 4（离散环，至少报告两轮的序列）；虚线是论文图 10 的参照形状。"),
 "en": dict(title="Running a self-training loop for more rounds: increments shrink, no acceleration", y="log odds ratio vs. round 0", x="round",
   obs="pooled mean change (95% CI)", ref="if every round added as much as round 1", foot="Data: arXiv:2612.14864, Table 4 (discrete loops, series with at least two rounds); dashed line is the reference shape of its Figure 10."),
 "ja": dict(title="自己訓練ループを回し続けると、1 ラウンドあたりの伸びは縮み、加速しない", y="ラウンド 0 に対する対数オッズ比", x="ラウンド",
   obs="統合した平均変化（95% 区間）", ref="毎ラウンド第 1 ラウンドと同じだけ伸びた場合", foot="データ：arXiv:2612.14864 表 4（離散ループ、2 ラウンド以上を報告した系列）。破線は同論文図 10 の参照形。"),
}
R3 = [(1, 0.23, 0.14, 0.32), (2, 0.30, 0.20, 0.40), (3, 0.33, 0.18, 0.49), (4, 0.36, 0.18, 0.53)]
def fig3(lang):
    t = F3[lang]; W, H = 700, 380; x0, x1, y0, y1 = 80, 640, 70, 290
    X = lambda r: x0 + (r - 0) / 4.3 * (x1 - x0)
    Y = lambda v: y1 - v / 1.0 * (y1 - y0)
    b = [T(10, 24, t["title"], 15, bold=True, op=1), T(14, 50, t["y"], 11.5, op=0.75)]
    for v in (0, 0.25, 0.5, 0.75, 1.0):
        b.append(L(x0, Y(v), x1, Y(v), 0.13, w=1)); b.append(T(x0 - 8, Y(v) + 4, f"{v:.2f}", 11, anchor="end", op=0.7))
    for r, lab in ((0, "0"), (1, "1"), (2, "2"), (3, "3"), (4, "≥4")):
        b.append(T(X(r), y1 + 18, lab, 11, anchor="middle", op=0.7))
    b.append(L(x0, y1, x1, y1, 0.5, w=1)); b.append(T((x0 + x1) / 2, y1 + 36, t["x"], 11.5, anchor="middle", op=0.8))
    ref = [(X(0), Y(0))] + [(X(r), Y(0.23 * r)) for r in (1, 2, 3, 4)]
    b.append(f'<polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in ref)}" fill="none" stroke="{GRAY}" stroke-width="1.8" stroke-dasharray="6 4"/>')
    b.append(T(X(4) - 6, Y(0.92) - 8, f"0.92", 11, anchor="end", fill=GRAY, op=1))
    pts = [(X(0), Y(0))] + [(X(r), Y(m)) for r, m, lo, hi in R3]
    b.append(P(pts, AMBER, 2.6))
    for r, m, lo, hi in R3:
        b.append(L(X(r), Y(lo), X(r), Y(hi), 0.8, color=AMBER, w=1.6)); b.append(C(X(r), Y(m), 5, AMBER))
        b.append(T(X(r) + 9, Y(m) + 16, f"{m:.2f}", 11, fill=AMBER, op=1))
    ly = y1 + 56
    b.append(L(x0, ly - 4, x0 + 26, ly - 4, 0.9, color=AMBER, w=2.6)); b.append(T(x0 + 34, ly, t["obs"], 11.5))
    b.append(f'<line x1="{x0+330}" y1="{ly-4}" x2="{x0+356}" y2="{ly-4}" stroke="{GRAY}" stroke-width="1.8" stroke-dasharray="6 4"/>'); b.append(T(x0 + 364, ly, t["ref"], 11.5))
    b.append(T(10, H + 8, t["foot"], 10, op=0.6))
    return svg(W, H + 16, t["title"], "ah3", b)

if __name__ == "__main__":
    for name, fn in (("swap", fig1), ("arms", fig2), ("rounds", fig3)):
        for lang in ("cn", "en", "ja"):
            open(os.path.join(OUT, f"{name}-{lang}.svg"), "w").write(fn(lang))
    print("ok")

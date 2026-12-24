#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Draw docs/assets/tasks.gif: the 29 tasks by training regime and kind of work, in the style of the Mini-Frontier-Lab
site (the geometry, colours and fonts of its task distributions). The first frame holds the whole map; then each
training regime and each kind of work lights in turn.

    python3 scripts/make_task_map.py

Needs Pillow and Google Chrome (the variable CHROME names another binary), and the network once, for the IBM Plex fonts.
"""

import base64
import io
import os
import subprocess
import tempfile
import tomllib
import urllib.request
from html import escape
from pathlib import Path

from PIL import Image

REPO = Path(__file__).resolve().parent.parent
OUT = REPO / "docs" / "assets" / "tasks.gif"
CHROME = os.environ.get("CHROME", "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")
W, H = 1200, 675
COLS = [
    ("pretrain", "Pretraining", "from scratch · scaling"),
    ("midtrain", "Mid-training & SFT", "continued PT · SFT · distill"),
    ("rl", "RL", "reasoning RL · preference"),
    ("agents", "Agents", "agent SFT / RL · sandboxes"),
    ("alignment", "Alignment & Serving", "merge · steer · unlearn · interpret · serve"),
]
ROWS = [
    ("model", "Model & algorithm", "arch · optimizer · objective"),
    ("data", "Data, envs & eval", "selection · synthesis · judges"),
    ("train_sys", "Training systems", "throughput · memory · numerics"),
    ("inference", "Inference & serving", "rollouts · decoding · KV"),
]
# Where each task sits, as regime/kind: its main place first, "+" for a place where it is also substantive, "~" for a
# light one.
PLACES = {
    1: "rl/model +rl/train_sys ~rl/inference",
    2: "midtrain/train_sys",
    3: "rl/model +rl/data ~rl/inference ~rl/train_sys",
    4: "agents/train_sys ~agents/data ~rl/train_sys",
    6: "rl/inference +rl/train_sys",
    7: "alignment/model ~alignment/data",
    8: "rl/model +rl/train_sys ~rl/data ~rl/inference",
    9: "alignment/model +alignment/data +alignment/inference",
    10: "alignment/model ~alignment/data ~alignment/inference ~alignment/train_sys",
    11: "agents/model +agents/data +agents/inference +agents/train_sys ~midtrain/model",
    13: "rl/model +rl/inference ~rl/train_sys",
    14: "rl/model +rl/inference ~rl/train_sys",
    15: "pretrain/model +pretrain/train_sys ~pretrain/data",
    16: "pretrain/model ~pretrain/train_sys",
    17: "pretrain/data +pretrain/model",
    18: "rl/model +rl/data +rl/inference ~midtrain/data ~rl/train_sys",
    20: "pretrain/model +pretrain/train_sys",
    21: "midtrain/data +alignment/model +midtrain/model ~midtrain/inference ~midtrain/train_sys",
    22: "agents/data +agents/train_sys ~agents/inference ~midtrain/data",
    30: "midtrain/data +midtrain/model +midtrain/train_sys ~midtrain/inference",
    31: "pretrain/model +pretrain/inference +pretrain/train_sys",
    33: "pretrain/model ~pretrain/train_sys",
    34: "rl/model +agents/model +rl/data +rl/train_sys ~agents/train_sys ~rl/inference",
    35: "alignment/model +alignment/data +alignment/train_sys ~alignment/inference",
    36: "agents/data +agents/inference +agents/train_sys",
    37: "midtrain/model +midtrain/inference +midtrain/train_sys ~midtrain/data",
    38: "alignment/model +alignment/data ~alignment/inference ~alignment/train_sys",
    40: "agents/data +agents/inference +agents/train_sys",
    42: "alignment/inference",
}
LEVELS = {"": "main", "+": "sub", "~": "light"}
LEGEND = [("main", "main lever"), ("sub", "also substantive"), ("light", "light / optional")]
FONTS = {  # family, weight -> its file at jsDelivr's copy of @fontsource
    ("IBM Plex Sans Condensed", 600): "ibm-plex-sans-condensed@5/files/ibm-plex-sans-condensed-latin-600-normal.woff2",
    ("IBM Plex Sans", 400): "ibm-plex-sans@5/files/ibm-plex-sans-latin-400-normal.woff2",
    ("IBM Plex Sans", 500): "ibm-plex-sans@5/files/ibm-plex-sans-latin-500-normal.woff2",
    ("IBM Plex Mono", 400): "ibm-plex-mono@5/files/ibm-plex-mono-latin-400-normal.woff2",
    ("IBM Plex Mono", 500): "ibm-plex-mono@5/files/ibm-plex-mono-latin-500-normal.woff2",
}
CSS = """
html, body { margin: 0; background: #000; }
svg { display: block; }
.bg { fill: #000; }
.rule { fill: none; stroke: #2A2A2A; stroke-width: 1; }
.lit { fill: #F4F2EE; fill-opacity: 0.06; }
.redbar { fill: #FF2D2D; }
.k { font: 600 15px "IBM Plex Sans Condensed"; letter-spacing: 0.12em; text-transform: uppercase; fill: #FF2D2D; }
.brand { font: 600 15px "IBM Plex Sans Condensed"; letter-spacing: 0.14em; text-transform: uppercase; fill: #F4F2EE; }
.hd { font: 600 14px "IBM Plex Sans Condensed"; letter-spacing: 0.1em; text-transform: uppercase; fill: #B4B1AB; }
.hd.red { fill: #FF2D2D; }
.ax { font: 400 12.5px "IBM Plex Mono"; fill: #8E8B85; }
.cap { font: 400 22px "IBM Plex Sans"; fill: #B4B1AB; }
.cap .b { font-weight: 500; fill: #F4F2EE; }
.cb path { fill: #000; stroke-width: 1; stroke-linejoin: round; }
.cb .num { font: 500 11px "IBM Plex Mono"; text-anchor: middle; dominant-baseline: central; }
.cb.main path { stroke: #F4F2EE; }
.cb.main .f { fill: #F4F2EE; }
.cb.main .num { fill: #000; }
.cb.sub path { stroke: #B4B1AB; }
.cb.sub .num { fill: #B4B1AB; }
.cb.light path { stroke: #8E8B85; stroke-dasharray: 2 2; }
.cb.light .num { fill: #8E8B85; }
"""
# the grid, as on the site: left and top edge, size, the width of the row heads and the height of the column heads
X, Y, GW, GH, HW, HH, SIZE, GAP, DEPTH = 60, 92, 1080, 486, 190, 58, 26, 4, 0.32
CW, RH = (GW - HW) / len(COLS), (GH - HH) / len(ROWS)


def cube(x: float, y: float, size: float, level: str, number: int | None, opacity: float = 1) -> str:
    """One cube in the site's cabinet view, with the task's number on its front."""
    f = size / (1 + DEPTH)
    d = f * DEPTH
    text = ""
    if number is not None:
        at = f'x="{x + f / 2:.2f}" y="{y + d + f / 2 + 0.5:.2f}"'
        text = f'<text {at} class="num" style="font-size:{min(12, f * 0.56):.2f}px">{number}</text>'
    return (
        f'<g class="cb {level}" opacity="{opacity}">'
        f'<path class="t" d="M{x},{y + d}L{x + d},{y}h{f}L{x + f},{y + d}Z"/>'
        f'<path class="s" d="M{x + f},{y + d}L{x + f + d},{y}v{f}L{x + f},{y + d + f}Z"/>'
        f'<path class="f" d="M{x},{y + d}h{f}v{f}h{-f}Z"/>{text}</g>'
    )


def cubes() -> list[tuple[int, int, str, int, float, float]]:
    """Every cube of the map: its column, row, level, task number and place. A cell lists the main ones first."""
    cells: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for number, places in PLACES.items():
        for place in places.split():
            col, row = place.lstrip("+~").split("/")
            at = ([c[0] for c in COLS].index(col), [r[0] for r in ROWS].index(row))
            cells.setdefault(at, []).append((list(LEVELS).index(place[0] if place[0] in "+~" else ""), number))
    per = int((CW - 14 + GAP) // (SIZE + GAP))
    out = []
    for (col, row), here in cells.items():
        for i, (rank, number) in enumerate(sorted(here)):
            x = X + HW + col * CW + 12 + (i % per) * (SIZE + GAP)
            y = Y + HH + row * RH + 12 + (i // per) * (SIZE + GAP)
            out.append((col, row, list(LEVELS.values())[rank], number, x, y))
    return out


def frame(col: int | None, row: int | None, caption: str) -> str:
    """The map as one SVG, with one column or row lit, or none."""
    out = [f'<svg width="{W}" height="{H}" viewBox="0 0 {W} {H}"><rect width="{W}" height="{H}" class="bg"/>']
    title = f"{len(PLACES)} tasks — by training regime and kind of work"
    out.append(f'<text x="40" y="44" class="k">{title}</text>')
    out.append(f'<text x="{W - 40}" y="44" text-anchor="end" class="brand">Mini-Frontier-Lab</text>')
    out.append(f'<line x1="40" x2="{W - 40}" y1="60" y2="60" class="rule"/>')
    if col is not None:
        left = X + HW + col * CW
        out.append(f'<rect x="{left}" y="{Y}" width="{CW}" height="{GH}" class="lit"/>')
        out.append(f'<rect x="{left}" y="{Y}" width="{CW}" height="3" class="redbar"/>')
    if row is not None:
        top = Y + HH + row * RH
        out.append(f'<rect x="{X}" y="{top}" width="{GW}" height="{RH}" class="lit"/>')
        out.append(f'<rect x="{X}" y="{top}" width="3" height="{RH}" class="redbar"/>')
    out.append(f'<rect x="{X}" y="{Y}" width="{GW}" height="{GH}" class="rule"/>')
    out.append(f'<line x1="{X}" x2="{X + GW}" y1="{Y + HH}" y2="{Y + HH}" class="rule"/>')
    for i in range(len(COLS)):
        out.append(f'<line x1="{X + HW + i * CW}" x2="{X + HW + i * CW}" y1="{Y}" y2="{Y + GH}" class="rule"/>')
    for i in range(1, len(ROWS)):
        out.append(f'<line x1="{X}" x2="{X + GW}" y1="{Y + HH + i * RH}" y2="{Y + HH + i * RH}" class="rule"/>')
    out.append(f'<text x="{X + 14}" y="{Y + 25}" class="ax">Training regime →</text>')
    out.append(f'<text x="{X + 14}" y="{Y + 45}" class="ax">Kind of work ↓</text>')
    for i, (_, name, _) in enumerate(COLS):
        cut = name.find(" & ")
        lines = [name[:cut], name[cut + 1 :]] if len(name) > 12 and cut > 0 else [name]
        for j, line in enumerate(lines):
            y = Y + (25 + j * 18 if len(lines) > 1 else 34)
            red = " red" if col == i else ""
            out.append(f'<text x="{X + HW + i * CW + 12}" y="{y}" class="hd{red}">{escape(line)}</text>')
    for i, (_, name, _) in enumerate(ROWS):
        red = " red" if row == i else ""
        out.append(f'<text x="{X + 14}" y="{Y + HH + i * RH + RH / 2 + 5}" class="hd{red}">{escape(name)}</text>')
    for c, r, level, number, x, y in cubes():
        lit = (col is None and row is None) or c == col or r == row
        out.append(cube(x, y, SIZE, level, number, 1 if lit else 0.22))
    out.append(f'<line x1="40" x2="{W - 40}" y1="604" y2="604" class="rule"/>')
    out.append(
        f'<rect x="40" y="629" width="10" height="10" class="redbar"/><text x="64" y="641" class="cap">{caption}</text>'
    )
    x = W - 40
    for level, words in reversed(LEGEND):  # the three kinds of cube, at the right of the caption's line
        x -= 8.1 * len(words)
        out.append(f'<text x="{x:.1f}" y="639" class="ax">{words}</text>')
        x -= 28
        out.append(cube(x, 623, 20, level, None))
        x -= 22
    return "".join(out) + "</svg>"


def states() -> list[str]:
    """The whole map, then each regime and each kind of work lit."""
    name = '<tspan class="b">{}</tspan><tspan dx="14">{}</tspan>'
    out = [frame(None, None, f"{len(PLACES)} tasks, each a real step in building an LLM")]
    out += [frame(i, None, name.format(escape(c[1]), escape(c[2]))) for i, c in enumerate(COLS)]
    out += [frame(None, i, name.format(escape(r[1]), escape(r[2]))) for i, r in enumerate(ROWS)]
    return out


def render(svgs: list[str]) -> list[Image.Image]:
    """The pictures of the SVGs, drawn by Chrome with the site's fonts: one tall page, cut into frames."""
    faces = []
    for (family, weight), file in FONTS.items():
        with urllib.request.urlopen(f"https://cdn.jsdelivr.net/npm/@fontsource/{file}", timeout=60) as answer:
            data = base64.b64encode(answer.read()).decode()
        faces.append(
            f'@font-face {{ font-family: "{family}"; font-weight: {weight}; '
            f"src: url(data:font/woff2;base64,{data}) format('woff2'); }}"
        )
    page = f"<!doctype html><meta charset=utf-8><style>{''.join(faces)}{CSS}</style>{''.join(svgs)}"
    with tempfile.TemporaryDirectory() as folder:
        html, png = Path(folder) / "map.html", Path(folder) / "map.png"
        html.write_text(page)
        subprocess.run(
            [
                CHROME,
                "--headless=new",
                "--disable-gpu",
                "--hide-scrollbars",
                "--force-device-scale-factor=1",
                "--virtual-time-budget=5000",
                f"--user-data-dir={folder}/chrome",
                f"--window-size={W},{H * len(svgs)}",
                f"--screenshot={png}",
                html.as_uri(),
            ],
            check=True,
            capture_output=True,
        )
        tall = Image.open(io.BytesIO(png.read_bytes())).convert("RGB")
    return [tall.crop((0, i * H, W, (i + 1) * H)) for i in range(len(svgs))]


def main() -> None:
    assert sorted(PLACES) == sorted(
        row["number"] for row in tomllib.loads((REPO / "tasks/catalog.toml").read_text())["task"]
    )
    pictures = render(states())
    frames, times = [pictures[0]], [2600]  # the whole map first, and for a while
    for last, new in zip(pictures, [*pictures[1:], pictures[0]], strict=True):
        frames += [Image.blend(last, new, k) for k in (0.25, 0.5, 0.75)]  # a short fade between two states
        times += [70, 70, 70]
        if new is not pictures[0]:
            frames.append(new)
            times.append(1150)
    palette = pictures[0].quantize(colors=96, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
    flat = [picture.quantize(palette=palette, dither=Image.Dither.NONE) for picture in frames]
    flat[0].save(OUT, save_all=True, append_images=flat[1:], duration=times, loop=0, disposal=1)
    print(f"{OUT}: {len(frames)} frames, {sum(times) / 1000:.1f} s, {OUT.stat().st_size / 1e6:.2f} MB")


if __name__ == "__main__":
    main()

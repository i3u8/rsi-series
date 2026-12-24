#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# This source code is licensed under the MIT license found in the
# LICENSE file in the root directory of this source tree.

"""Draw docs/assets/banner.svg: the title lockup and the ring of seven cubes of the Mini-Frontier-Lab site, as one
still picture. The geometry and the colours are the site's (its ring.js and title card).

    python3 scripts/make_banner.py
"""

import math
from pathlib import Path

W, H = 1280, 400
CARD, INK, DIM, RED = "#000000", "#F4F2EE", "#B4B1AB", "#FF2D2D"


def norm(a):
    length = math.sqrt(sum(x * x for x in a))
    return [x / length for x in a]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def ring(cx, cy, size, theta=0.5):
    """The ring's visible faces as SVG polygons: far cubes first, back faces left out, one cube red."""
    axis = norm([-0.44, 0.5, 0.75])
    u = norm(cross([0, 0, 1], axis))
    v = cross(u, axis)
    light = norm([0.4, 0.7, 0.6])
    faces = [[0, 1, 3, 2], [4, 6, 7, 5], [0, 4, 5, 1], [2, 3, 7, 6], [0, 2, 6, 4], [1, 5, 7, 3]]
    half, dist, scale = 0.26, 6.2, size / 2 / 1.35
    cubes = []
    for i in range(7):
        a = theta + i * 2 * math.pi / 7
        r = [u[k] * math.cos(a) + v[k] * math.sin(a) for k in range(3)]
        t = [-u[k] * math.sin(a) + v[k] * math.cos(a) for k in range(3)]
        verts = [
            [r[k] + r[k] * sx + t[k] * sy + axis[k] * sz for k in range(3)]
            for sz in (-half, half)
            for sy in (-half, half)
            for sx in (-half, half)
        ]
        cubes.append((i, r, verts))
    out = []
    for i, centre, verts in sorted(cubes, key=lambda cube: cube[1][2]):
        for face in faces:
            mid = [sum(verts[n][k] for n in face) / 4 for k in range(3)]
            normal = norm([mid[k] - centre[k] for k in range(3)])
            if dot(normal, [-mid[0], -mid[1], dist - mid[2]]) <= 0:
                continue
            points = " ".join(
                f"{cx + verts[n][0] * dist / (dist - verts[n][2]) * scale:.1f},"
                f"{cy - verts[n][1] * dist / (dist - verts[n][2]) * scale:.1f}"
                for n in face
            )
            tint = 0.02 + 0.07 * max(0.0, dot(normal, light))
            out.append(
                f'<polygon points="{points}" fill="{CARD}"/>'
                f'<polygon points="{points}" fill="rgba(244,242,238,{tint:.3f})" stroke="{RED if i == 0 else INK}" '
                f'stroke-opacity="{1 if i == 0 else 0.86}" stroke-width="1.6" stroke-linejoin="round"/>'
            )
    return "\n  ".join(out)


def lockup(x, y, width):
    """MINI over FRONTIER flush left, LAB spanning both lines flush right, at half horizontal scale."""
    cap, sx, mini, lead, gutter = 0.6548, 0.5, 0.43, 0.044, 0.075
    ink = {"MINI": (0.0171, 2.4107), "FRONTIER": (0.0171, 5.2872), "LAB": (0.0171, 2.0284)}
    wide = {k: b - a for k, (a, b) in ink.items()}
    lab = 1 + mini + lead / cap
    s2 = width / (sx * wide["FRONTIER"] + gutter + sx * wide["LAB"] * lab)
    s1, s3 = mini * s2, lab * s2
    b1 = cap * s1
    b2 = b1 + lead * s2 + cap * s2
    rows = [
        ("MINI", -sx * ink["MINI"][0] * s1, b1, s1),
        ("FRONTIER", -sx * ink["FRONTIER"][0] * s2, b2, s2),
        ("LAB", width - sx * ink["LAB"][1] * s3, b2, s3),
    ]
    text = "\n  ".join(
        f'<text transform="translate({x + dx:.2f} {y + dy:.2f}) scale({sx} 1)" font-size="{size:.2f}">{word}</text>'
        for word, dx, dy, size in rows
    )
    return text, b2


def main():
    title, title_height = lockup(72, 84, 600)
    below = 84 + title_height
    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" role="img" aria-labelledby="t">
<title id="t">Mini-Frontier-Lab</title>
<rect width="{W}" height="{H}" fill="{CARD}"/>
<g font-family="'Times New Roman', Tinos, 'Liberation Serif', Times, serif" font-weight="700" fill="{INK}">
  {title}
</g>
<g font-family="'IBM Plex Sans', 'Helvetica Neue', Helvetica, Arial, sans-serif" font-size="25" fill="{DIM}">
  <text x="72" y="{below + 62:.0f}">Frontier LLM training tasks for AI agents.</text>
  <text x="72" y="{below + 96:.0f}">One 8-GPU node and 3 to 14 hours per task.</text>
</g>
<rect x="72" y="{below + 122:.0f}" width="10" height="10" fill="{RED}"/>
<g>
  {ring(1010, 200, 330)}
</g>
</svg>
"""
    path = Path(__file__).resolve().parent.parent / "docs" / "assets" / "banner.svg"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(svg)
    print(path, len(svg), "bytes")


if __name__ == "__main__":
    main()

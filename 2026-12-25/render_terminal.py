#!/usr/bin/env python3
"""Render excerpts of run_output.txt as terminal-style PNG images."""
from PIL import Image, ImageDraw, ImageFont

MONO = "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf"
lines = open("run_output.txt", encoding="utf-8").read().splitlines()

def section(start_marker, end_marker=None, start_after=0):
    s = next(i for i, l in enumerate(lines) if l.startswith(start_marker) and i >= start_after)
    if end_marker is None:
        return lines[s:]
    e = next((i for i, l in enumerate(lines) if i > s and l.startswith(end_marker)), len(lines))
    return lines[s:e]

def render(body, path, title):
    font = ImageFont.truetype(MONO, 22)
    bold = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSansMono-Bold.ttf", 22)
    pad, lh, top = 28, 31, 64
    width = max(int(font.getlength(l)) for l in body + [title]) + 2 * pad
    height = top + lh * len(body) + pad
    img = Image.new("RGB", (width, height), "#0f172a")
    d = ImageDraw.Draw(img)
    d.rectangle([0, 0, width, 44], fill="#1e293b")
    for i, c in enumerate(["#ef4444", "#f59e0b", "#22c55e"]):
        d.ellipse([18 + i * 26, 14, 34 + i * 26, 30], fill=c)
    d.text((110, 10), title, font=font, fill="#cbd5e1")
    y = top
    for l in body:
        color = "#e2e8f0"
        f = font
        if l.startswith("PART") or l.startswith("["):
            color, f = "#7dd3fc", bold
        elif l.startswith("====") or l.startswith("----"):
            color = "#475569"
        elif "Pooled Greedy" in l:
            color = "#fca5a5"
        elif "Double-CF" in l:
            color = "#86efac"
        elif "Single-Split" in l:
            color = "#fcd34d"
        elif l.startswith("$"):
            color, f = "#a5b4fc", bold
        d.text((pad, y), l, font=f, fill=color)
        y += lh
    img.save(path)
    print(path, img.size)

p1 = ["$ python3 verify_winners_curse.py"] + lines[:1] + section("PART 1", "PART 2")
p1 = [l for l in p1 if l.strip() != "Saved results.json"]
render(p1, "figs/terminal_part1.png", "verify_winners_curse.py  |  Gaussian score model")

s = next(i for i, l in enumerate(lines) if l.startswith("PART 2"))
p2 = ["$ python3 verify_winners_curse.py   # parts 2 and 3"] + lines[s - 1:]
p2 = [l for l in p2 if l.strip() != "Saved results.json"]
render(p2, "figs/terminal_part23.png", "verify_winners_curse.py  |  15-step evolution and shared shortcut")

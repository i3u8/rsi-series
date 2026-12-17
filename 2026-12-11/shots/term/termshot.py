import html, sys
from playwright.sync_api import sync_playwright
jobs = sys.argv[1:]
with sync_playwright() as p:
    b = p.chromium.launch(executable_path="/usr/bin/google-chrome", args=["--no-sandbox"])
    pg = b.new_page(viewport={"width": 1240, "height": 400}, device_scale_factor=2)
    for j in jobs:
        src, out, title = j.split("::")
        lines = open(src).read().rstrip("\n").split("\n")
        body = "".join(f'<div class="{"cmd" if l.startswith("$ ") else "out"}">{html.escape(l) or "&nbsp;"}</div>' for l in lines)
        pg.set_content(f"""<html><body style="margin:0;background:#e5e7eb"><div id="w" style="display:inline-block;margin:0;background:#0f172a;border-radius:10px;overflow:hidden;font-family:'DejaVu Sans Mono',monospace;font-size:13px;line-height:1.45">
<div style="background:#1e293b;color:#94a3b8;padding:7px 14px;font-size:12px"><span style="color:#f87171">●</span> <span style="color:#fbbf24">●</span> <span style="color:#34d399">●</span>&nbsp;&nbsp;{html.escape(title)}</div>
<div style="padding:12px 16px;white-space:pre;color:#e2e8f0">{body}</div></div>
<style>.cmd{{color:#7dd3fc}} .out{{color:#e2e8f0}}</style></body></html>""")
        pg.locator("#w").screenshot(path=out); print(out)
    b.close()

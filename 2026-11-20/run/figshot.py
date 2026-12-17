import sys, asyncio
from playwright.sync_api import sync_playwright
jobs = [("https://arxiv.org/html/2611.21056v1", "S1.F1", "../shots/elite_fig1.png"),
        ("https://arxiv.org/html/2611.21056v1", "S5.F3", "../shots/elite_fig3.png"),
        ("https://arxiv.org/html/2611.23068v1", "S5.F5", "../shots/rh_fig5.png"),
        ("https://arxiv.org/html/2611.23068v1", "S4.F3", "../shots/rh_fig3.png")]
with sync_playwright() as p:
    b = p.chromium.launch(executable_path="/usr/bin/google-chrome", args=["--no-sandbox"])
    pg = b.new_page(viewport={"width": 1200, "height": 900}, device_scale_factor=2)
    cur = None
    for url, fid, out in jobs:
        if url != cur:
            pg.goto(url, wait_until="networkidle", timeout=90000); cur = url
        el = pg.locator(f'figure[id="{fid}"]')
        el.scroll_into_view_if_needed(); pg.wait_for_timeout(800)
        el.screenshot(path=out); print(out, el.bounding_box())
    b.close()

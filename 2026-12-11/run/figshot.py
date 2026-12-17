from playwright.sync_api import sync_playwright
jobs = [("https://arxiv.org/html/2612.06167v1", "S4.F4", "../shots/wfg_fig4.png"),
        ("https://arxiv.org/html/2612.06167v1", "S4.F5", "../shots/wfg_fig5.png"),
        ("https://arxiv.org/html/2612.06167v1", "S4.F6", "../shots/wfg_fig6.png"),
        ("https://arxiv.org/html/2612.06167v1", "S3.F1", "../shots/wfg_fig1.png"),
        ("https://arxiv.org/html/2612.12330v1", "S6.T10", "../shots/seed_tab10.png"),
        ("https://arxiv.org/html/2612.12330v1", "S3.F1", "../shots/seed_fig1.png"),
        ("https://arxiv.org/html/2612.14010v1", "S5.T1", "../shots/rhi_tab1.png"),
        ("https://arxiv.org/html/2612.14864v1", "S6.F10", "../shots/meta_fig10.png")]
with sync_playwright() as p:
    b = p.chromium.launch(executable_path="/usr/bin/google-chrome", args=["--no-sandbox"])
    pg = b.new_page(viewport={"width": 1200, "height": 900}, device_scale_factor=2)
    cur = None
    for url, fid, out in jobs:
        if url != cur:
            pg.goto(url, wait_until="networkidle", timeout=120000); cur = url
        el = pg.locator(f'[id="{fid}"]').first
        el.scroll_into_view_if_needed(); pg.wait_for_timeout(1000)
        el.screenshot(path=out); print(out, el.bounding_box())
    b.close()

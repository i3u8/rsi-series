from playwright.sync_api import sync_playwright
jobs = [("https://arxiv.org/html/2611.29290v1", "S1.F1", "../shots/wf_fig1.png"),
        ("https://arxiv.org/html/2611.29290v1", "S7.F6", "../shots/wf_fig6.png"),
        ("https://arxiv.org/html/2611.33794v1", "S3.F2", "../shots/sl_fig2.png"),
        ("https://arxiv.org/html/2611.33794v1", "S5.F4", "../shots/sl_fig4.png"),
        ("https://arxiv.org/html/2611.33794v1", "S5.F7", "../shots/sl_fig7.png")]
with sync_playwright() as p:
    b = p.chromium.launch(executable_path="/usr/bin/google-chrome", args=["--no-sandbox"])
    pg = b.new_page(viewport={"width": 1200, "height": 900}, device_scale_factor=2)
    cur = None
    for url, fid, out in jobs:
        if url != cur:
            pg.goto(url, wait_until="networkidle", timeout=120000); cur = url
        el = pg.locator(f'figure[id="{fid}"]')
        el.scroll_into_view_if_needed(); pg.wait_for_timeout(1000)
        el.screenshot(path=out); print(out, el.bounding_box())
    pg.goto("https://zilin-huang.github.io/SealedLoop/", wait_until="networkidle", timeout=120000)
    pg.wait_for_timeout(1500); pg.screenshot(path="../shots/sl_page.png"); print("page ok")
    b.close()

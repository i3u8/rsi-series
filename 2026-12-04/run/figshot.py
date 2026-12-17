from playwright.sync_api import sync_playwright
jobs = [("https://arxiv.org/html/2611.40326v1", "S1.F1", "../shots/fe_fig1.png"),
        ("https://arxiv.org/html/2611.40326v1", "S5.F4", "../shots/fe_fig4.png"),
        ("https://arxiv.org/html/2611.40326v1", "S3.T1", "../shots/fe_tab1.png"),
        ("https://arxiv.org/html/2611.36339v1", "S3.F1", "../shots/aad_fig1.png"),
        ("https://arxiv.org/html/2611.36339v1", "S4.T6", "../shots/aad_tab6.png"),
        ("https://arxiv.org/html/2611.36339v1", "S4.T4", "../shots/aad_tab4.png"),
        ("https://arxiv.org/html/2611.38294v1", "S5.F3", "../shots/atlas_fig3.png"),
        ("https://arxiv.org/html/2611.38294v1", "S1.F1", "../shots/atlas_fig1.png")]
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
    b.close()

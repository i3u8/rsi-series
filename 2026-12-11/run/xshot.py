import sys
from playwright.sync_api import sync_playwright
tid, out = sys.argv[1], sys.argv[2]
with sync_playwright() as p:
    b = p.chromium.launch(executable_path="/usr/bin/google-chrome", args=["--no-sandbox"])
    pg = b.new_page(viewport={"width": 620, "height": 1400}, device_scale_factor=2)
    pg.goto(f"https://platform.twitter.com/embed/Tweet.html?id={tid}&theme=light&dnt=true&lang=en", wait_until="networkidle", timeout=90000)
    pg.wait_for_timeout(4000)
    el = pg.locator("article").first
    print(el.count() if hasattr(el,'count') else '')
    try:
        el.screenshot(path=out); print("ok", el.bounding_box())
    except Exception as e:
        print("ERR", e); pg.screenshot(path=out, full_page=True)
    b.close()

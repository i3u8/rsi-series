import sys
from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    b = p.chromium.launch(executable_path="/usr/bin/google-chrome", args=["--no-sandbox"])
    pg = b.new_page(viewport={"width": 760, "height": 600})
    for f in sys.argv[1:]:
        pg.set_content(f'<html><body style="margin:20px;background:#fff;color:#111;font-family:sans-serif">{open(f).read()}</body></html>')
        pg.screenshot(path=f.replace('.svg','.png'), full_page=True); print(f)
    b.close()

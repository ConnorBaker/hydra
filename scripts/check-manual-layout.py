"""Check the installed manual's math on mobile, at the sidebar breakpoint and on desktop."""

import os
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit

from playwright.sync_api import sync_playwright

site = Path(sys.argv[1]).resolve()
origin = "http://manual.invalid/"


def serve(route):
    request = route.request
    # Search and preview data are independent of KaTeX layout.
    if request.resource_type in ("fetch", "xhr"):
        return route.abort()
    path = (site / unquote(urlsplit(request.url).path.lstrip("/"))).resolve()
    if request.url.startswith(origin) and path.is_relative_to(site) and path.is_file():
        route.fulfill(path=path)
    else:
        route.abort()


with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=os.environ["CHROMIUM"])
    page = browser.new_page(service_workers="block")
    page.route("**/*", serve)
    total = 0
    for path in sorted(site.rglob("index.html")):
        if b'class="bp_math' not in path.read_bytes():
            continue
        name = path.relative_to(site)
        page.goto(origin + str(name))
        count = page.locator("main .bp_math").count()
        if not count:
            continue
        total += count
        for width in (320, 701, 1360):
            page.set_viewport_size({"width": width, "height": 768})
            page.evaluate("document.fonts.ready")
            errors = page.evaluate("""() => {
                const errors = [];
                if (document.documentElement.scrollWidth > innerWidth) errors.push("page overflow");
                for (const math of document.querySelectorAll("main .bp_math")) {
                    const link = math.closest("a[href]");
                    const box = math.classList.contains("display") ? link : math.closest("p,li,main");
                    const parts = math.querySelectorAll(".katex-html > .base");
                    if (!link || !box || !parts.length) {
                        errors.push("missing link or rendering: " + math.innerText);
                        continue;
                    }
                    const bounds = box.getBoundingClientRect();
                    for (const base of parts) {
                        const rect = base.getBoundingClientRect();
                        if (!rect.height || rect.left < bounds.left - 1 || rect.right > bounds.right + 1) {
                            errors.push(link.href);
                            break;
                        }
                    }
                }
                return errors;
            }""")
            if errors:
                sys.exit(f"{name} at {width}px: {errors}")
    browser.close()
    if not total:
        sys.exit("No math found in manual")
    print(f"Checked layout of {total} formulas")

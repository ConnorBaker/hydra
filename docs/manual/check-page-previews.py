"""Exercise the generated summary's real hover binding without downloading bulk JSON."""

import os
import sys
from pathlib import Path
from urllib.parse import unquote, urlsplit

from playwright.sync_api import sync_playwright

site = Path(sys.argv[1]).resolve()
origin = "https://manual.invalid/hydra/"
requests = []


def serve(route):
    url = route.request.url
    if not url.startswith(origin):
        return route.abort()
    path = (site / unquote(urlsplit(url.removeprefix(origin)).path)).resolve()
    if not path.is_relative_to(site) or not path.is_file():
        return route.abort()
    if path.name in ("blueprint-manifest.json", "blueprint-html-cache.json"):
        requests.append(path.name)
        return route.abort()
    if path.suffix == ".bin":
        requests.append(path.name)
    if path.suffix == ".mjs":
        return route.fulfill(path=path, content_type="text/javascript")
    route.fulfill(path=path)


with sync_playwright() as p:
    browser = p.chromium.launch(executable_path=os.environ["CHROMIUM"])
    page = browser.new_page(
        viewport={"width": 1360, "height": 960}, service_workers="block"
    )
    page.route("**/*", serve)
    page.goto(origin + "Blueprint-Summary/index.html", timeout=90000)
    trigger = page.locator(".bp_summary_preview_wrap_active[data-bp-preview-key]").first
    trigger.evaluate("""el => {
        for (let parent = el.parentElement; parent; parent = parent.parentElement)
            if (parent.tagName === "DETAILS") parent.open = true;
    }""")
    key = trigger.get_attribute("data-bp-preview-key")
    trigger.hover()
    panel = page.locator(".bp_summary_preview_panel:visible .bp_preview_panel_body")
    panel.wait_for()
    assert (
        panel.inner_text().strip() and not panel.locator(".bp_preview_message").count()
    ), (key, requests)
    assert requests and all(name.endswith(".bin") for name in requests), (key, requests)
    assert len(requests) == len(set(requests)), (key, requests)

    # Inline references and graph nodes resolve through the same page renderer.
    fetched = requests.copy()
    assert page.evaluate(
        """async key => {
        const runtime = new URL("-verso-data/blueprint-page-runtime.mjs", document.baseURI);
        const { blueprintPageRuntime } = await import(runtime);
        return (await blueprintPageRuntime.resolvePreviewHtml(key)).ok;
    }""",
        key,
    )
    assert requests == fetched, (key, requests)
    browser.close()

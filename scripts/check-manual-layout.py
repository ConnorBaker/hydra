"""Check the installed manual's tables, math and diagrams on mobile, at the sidebar breakpoint and on desktop."""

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


# The diagram and its text alternative must agree. The graph check resolves local hrefs.
check_chart = """figure => {
    const svg = figure.querySelector("svg");
    const pane = svg.parentElement;
    const caption = figure.querySelector("figcaption");
    const summary = figure.querySelector("details summary");
    const visible = el => el?.checkVisibility({opacityProperty: true, visibilityProperty: true});
    if (!visible(caption) || !caption.textContent.trim() || !visible(summary) || !summary.textContent.trim() ||
        !caption.id || [pane, svg].some(el => el.getAttribute("aria-labelledby") !== caption.id) ||
        !pane.clientWidth || pane.clientHeight < svg.clientHeight || svg.clientWidth < svg.viewBox.baseVal.width ||
        svg.clientHeight < svg.viewBox.baseVal.height ||
        pane.tabIndex !== 0 || (pane.scrollWidth > pane.clientWidth &&
        !["auto", "scroll"].includes(getComputedStyle(pane).overflowX))) return "inaccessible diagram";
    if (!figure.dataset.flow) return "unnamed diagram";
    const nodes = [...svg.querySelectorAll("a")];
    const edges = [...svg.querySelectorAll(".flow-edge")];
    const rows = figure.querySelectorAll("details li");
    if (!nodes.length || !edges.length || edges.length !== rows.length) return "incomplete diagram";

    // All boxes, labels and arrow points use the same SVG coordinate system.
    const inside = (b, a) => b.x >= a.x && b.y >= a.y &&
        b.x + b.width <= a.x + a.width && b.y + b.height <= a.y + a.height;
    const drawn = el => visible(el) && inside(el.getBBox(), svg.viewBox.baseVal);
    const boxes = nodes.map(node => node.querySelector("rect"));
    const occupied = [];
    for (const [i, item] of [...nodes, ...edges].entries()) {
        const text = item.querySelector("text");
        const area = i < nodes.length ? boxes[i] : text;
        if (!drawn(area) || !visible(text) || !text.textContent.trim() || !inside(text.getBBox(), area.getBBox()))
            return "clipped or hidden: " + item.textContent;
        const b = area.getBBox();
        if (occupied.some(a => b.x < a.x + a.width && a.x < b.x + b.width &&
                b.y < a.y + a.height && a.y < b.y + b.height)) return "diagram overlap: " + text.textContent;
        occupied.push(b);
    }

    const touches = (p, b) => Math.max(b.x - p.x, b.y - p.y, p.x - b.x - b.width, p.y - b.y - b.height) === 0;
    const groups = nodes.map((_, i) => i);
    for (const [i, edge] of edges.entries()) {
        const {source, target} = edge.dataset;
        const line = edge.querySelector("polyline");
        const tip = edge.querySelector("polygon");
        const end = line?.points[line.points.length - 1];
        if (!nodes[source] || !nodes[target] || !drawn(line) || !drawn(tip) || !end ||
            !touches(line.points[0], boxes[source].getBBox()) ||
            !touches(end, boxes[target].getBBox()) ||
            tip.points[0].x !== end.x || tip.points[0].y !== end.y) return "broken arrow: " + edge.textContent;
        const links = rows[i].querySelectorAll("a");
        for (const [j, id] of [source, target].entries()) {
            const href = nodes[id].getAttribute("href");
            const url = new URL(href, document.baseURI);
            if (nodes[id].dataset.node !== id || url.origin !== location.origin || !url.hash ||
                href !== links[j]?.getAttribute("href")) return "broken diagram link: " + nodes[id].textContent;
        }
        const expected = [nodes[source], edge, nodes[target]].map(el => el.querySelector("text").textContent);
        if (rows[i].textContent.trim() !== expected.join(" → ")) return "inconsistent diagram: " + rows[i].textContent;
        const old = groups[source];
        groups.forEach((group, j) => { if (group === old) groups[j] = groups[target]; });
    }
    if (new Set(groups).size !== 1) return "disconnected diagram";
}"""


with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=os.environ["CHROMIUM"])
    page = browser.new_page(service_workers="block")
    page.route("**/*", serve)
    total = 0
    tables = 0
    diagrams = set()
    for path in sorted(site.rglob("index.html")):
        content = path.read_bytes()
        if not any(marker in content for marker in (b'class="bp_math', b'class="flow-chart', b'class="tabular"')):
            continue
        name = path.relative_to(site)
        page.goto(origin + str(name))
        count = page.locator("main .bp_math").count()
        charts = page.locator("main figure.flow-chart").all()
        diagrams.update(chart.get_attribute("data-flow") for chart in charts)
        table_count = page.locator("main table.tabular").count()
        if not count and not charts and not table_count:
            continue
        total += count
        tables += table_count
        for width in (320, 701, 780, 1360):
            page.set_viewport_size({"width": width, "height": 768})
            page.evaluate("document.fonts.ready")
            errors = page.evaluate("""() => {
                const errors = [];
                if (document.documentElement.scrollWidth > innerWidth) errors.push("page overflow");
                for (const table of document.querySelectorAll("main table.tabular")) {
                    const cells = [...table.rows[0].cells];
                    if (cells.length > 3) continue; // Matrices scroll horizontally.
                    // Short row labels like Exit can be narrow as long as the word stays intact.
                    const cramped = cells.some(cell => {
                        if (cell.clientWidth >= 100) return false;
                        const label = cell.querySelector("p");
                        const lines = Math.round(label.clientHeight / parseFloat(getComputedStyle(label).lineHeight));
                        return lines > label.innerText.split(" ").length;
                    });
                    if (table.scrollWidth > table.clientWidth || cramped)
                        errors.push("cramped table: " + table.rows[0].innerText);
                }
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
            for chart in charts:
                if error := chart.evaluate(check_chart):
                    errors.append(f"{chart.get_attribute('data-flow')}: {error}")
            if errors:
                sys.exit(f"{name} at {width}px: {errors}")
    browser.close()
    if not total:
        sys.exit("No math found in manual")
    required = {"HydraDocs.JobsetFlow.diagram", "HydraDocs.Shared.diagram",
                "HydraDocs.IdentityFlow.diagram", "HydraDocs.Local.diagram",
                "HydraDocs.Scheduled.diagram", "HydraDocs.Replicated.diagram"}
    if missing := required - diagrams:
        sys.exit(f"Missing diagrams: {sorted(missing)}")
    print(f"Checked layout of {tables} tables, {total} formulas and {len(diagrams)} diagrams")

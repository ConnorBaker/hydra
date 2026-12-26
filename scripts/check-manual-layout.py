"""Check the installed manual's tables, math and diagrams on mobile, at the sidebar breakpoint and on desktop."""

import os
import re
import sys
from collections import Counter
from pathlib import Path
from urllib.parse import unquote, urlsplit

from playwright.sync_api import sync_playwright

if len(sys.argv) != 3:
    sys.exit("usage: check-manual-layout.py SITE Protocols.lean")
site = Path(sys.argv[1]).resolve()

# Match the chapter's single-line directives. Keep duplicate captions in the inventory.
expected = Counter()
sentinels = {
    "HydraDocs.ChoreographyDiagramData.discovery": [
        "Evaluator to Scheduler (job)", "Scheduler to Worker (job)", "Evaluator to Scheduler (finished)",
    ],
    "HydraDocs.RangeDiagramData.orderedRanges": [
        "Reader to Journal (offset 0, limit 3)", "Journal to Reader (3 bytes at 0)",
        "Reader to Journal (offset 3, limit 3)", "Journal to Reader (2 bytes at 3)",
    ],
}
orders = {}
for line in Path(sys.argv[2]).read_text().splitlines():
    directive = re.match(r'\{(session_table|worker_control_fsm|session_sequence|choreography_sequence)\s+', line.strip())
    if directive:
        args, quote, tail = line.strip()[directive.end():].partition('"')
        if not quote or not tail.endswith('"}'):
            sys.exit(f"Unsupported protocol directive: {line}")
        caption = tail[:-2]
        kind = "session" if directive[1].endswith(("_fsm", "_table")) else "sequence"
        expected[kind, caption] += 1
        if args.strip() in sentinels:
            orders[caption] = sentinels[args.strip()]
if len(orders) != len(sentinels):
    sys.exit("Missing protocol sequence examples")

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


check_protocol = """figure => {
    const sequence = figure.classList.contains("hydra-sequence-diagram");
    const caption = figure.querySelector("figcaption");
    const summary = figure.querySelector("details summary");
    const svg = figure.querySelector("svg");
    const pane = svg?.parentElement;
    const visible = el => el?.checkVisibility({opacityProperty: true, visibilityProperty: true});
    if (!visible(caption) || !caption.id || !caption.textContent.trim() ||
        document.getElementById(caption.id) !== caption || !visible(summary) ||
        summary.textContent !== (sequence ? "Messages in order" : "Transitions") ||
        !visible(svg) || svg.getAttribute("aria-hidden") !== "true" ||
        pane.getAttribute("role") !== "region" || pane.getAttribute("aria-labelledby") !== caption.id ||
        pane.tabIndex !== 0 || !pane.clientWidth || pane.clientHeight < svg.clientHeight ||
        svg.clientWidth < svg.viewBox.baseVal.width || svg.clientHeight < svg.viewBox.baseVal.height ||
        (pane.scrollWidth > pane.clientWidth && !["auto", "scroll"].includes(getComputedStyle(pane).overflowX)))
        return "inaccessible protocol diagram";

    const bounds = svg.viewBox.baseVal;
    for (const el of svg.querySelectorAll(":scope > text, :scope > path, rect")) {
        const b = el.getBBox();
        if (!visible(el) || b.x < 0 || b.y < 0 || b.x + b.width > bounds.width || b.y + b.height > bounds.height)
            return "clipped protocol element: " + el.outerHTML;
    }
    // Messages meet vertical lifelines. Transitions meet the boundary of a state box.
    const nodes = [...svg.querySelectorAll(sequence ? ":scope > path:not([marker-end])" : "rect")];
    const endpoint = p => {
        const node = nodes.find(el => {
            const b = el.getBBox();
            return Math.max(b.x - p.x, b.y - p.y, p.x - b.x - b.width, p.y - b.y - b.height) === 0;
        });
        return (sequence ? node?.previousElementSibling : node?.nextElementSibling)?.textContent;
    };
    const details = summary.closest("details");
    const open = details.open;
    details.open = true;
    const items = [...details.querySelectorAll("li")];
    const hidden = items.some(row => !visible(row) || row.closest('[aria-hidden="true"]'));
    details.open = open;
    if (hidden) return "inaccessible protocol rows";
    const rows = items.map(row => row.textContent);
    const marker = svg.querySelector("marker");
    if (!marker?.id || document.getElementById(marker.id) !== marker) return "missing protocol arrowhead";
    const drawn = [];
    let previous = -1;
    for (const arrow of svg.querySelectorAll(":scope > path[marker-end]")) {
        const start = arrow.getPointAtLength(0);
        const end = arrow.getPointAtLength(arrow.getTotalLength());
        const from = endpoint(start), to = endpoint(end);
        const text = arrow.nextElementSibling;
        const label = text?.textContent;
        if (!from || !to || !label ||
            arrow.getAttribute("marker-end") !== "url(#" + marker.id + ")")
            return "broken protocol arrow: " + label;
        if (sequence) {
            const b = text.getBBox();
            if (start.y !== end.y || b.y <= previous || b.y + b.height > start.y ||
                b.x < Math.min(start.x, end.x) || b.x + b.width > Math.max(start.x, end.x))
                return "misplaced message: " + label;
        }
        previous = start.y;
        drawn.push(from + " to " + to + " (" + label + ")");
    }
    // Session rendering groups direct and routed arrows. Sequence rendering keeps order.
    if (!sequence) { drawn.sort(); rows.sort(); }
    if (!drawn.length || drawn.length !== rows.length || drawn.some((text, i) => text !== rows[i]))
        return "protocol arrows disagree with text: " + drawn.join(", ");
}"""


with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=os.environ["CHROMIUM"])
    page = browser.new_page(service_workers="block")
    page.route("**/*", serve)
    total = 0
    tables = 0
    diagrams = set()
    protocols = Counter()
    for path in sorted(site.rglob("index.html")):
        content = path.read_bytes()
        if not any(marker in content for marker in (
            b'class="bp_math', b'class="flow-chart', b'class="tabular"',
            b'hydra-session-diagram', b'hydra-sequence-diagram',
        )):
            continue
        name = path.relative_to(site)
        page.goto(origin + str(name))
        count = page.locator("main .bp_math").count()
        charts = page.locator("main figure.flow-chart").all()
        diagrams.update(chart.get_attribute("data-flow") for chart in charts)
        figures = page.locator("main figure.hydra-sequence-diagram, main figure.hydra-session-diagram").all()
        for figure in figures:
            if figure.locator("figcaption").count() != 1:
                sys.exit(f"{name}: missing or duplicate protocol caption")
            caption = figure.locator("figcaption").text_content()
            kind = "sequence" if "hydra-sequence-diagram" in figure.get_attribute("class").split() else "session"
            protocols[kind, caption] += 1
            if caption in orders and figure.locator("details li").all_text_contents() != orders[caption]:
                sys.exit(f"{name}: unexpected message sequence for {caption}")
        table_count = page.locator("main table.tabular").count()
        if not count and not charts and not figures and not table_count:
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
                    const parts = math.querySelectorAll(".katex-html > .base, .katex-html > .katex-base");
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
            for figure in figures:
                if error := figure.evaluate(check_protocol):
                    errors.append(f"{figure.locator('figcaption').text_content()}: {error}")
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
    if expected != protocols:
        sys.exit(f"Protocol diagrams missing {expected - protocols}, unexpected {protocols - expected}")
    print(f"Checked layout of {tables} tables, {total} formulas, {len(diagrams)} flows "
          f"and {protocols.total()} protocol diagrams")

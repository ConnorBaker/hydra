// Run after vbp check, which validates graph serialization and preview keys.
const fs = require("node:fs");
const path = require("node:path");
const { pathToFileURL } = require("node:url");

const site = pathToFileURL(path.resolve(process.argv[2]) + path.sep);
const manifest = JSON.parse(fs.readFileSync(new URL("-verso-data/blueprint-manifest.json", site)));
const previews = new Map(manifest.previews.map(p => [p.key, p]));
const primary = new Map(manifest.nodes.map(n => [n.label, n.primaryKey]));
const pages = new Map();

function checkLink({ label, href }) {
  const url = new URL(href, site);
  if (!url.href.startsWith(site.href) || !url.hash) {
    throw Error(`Expected a local Blueprint anchor for ${label}, got ${href}`);
  }
  const anchor = decodeURIComponent(url.hash.slice(1));
  url.hash = "";
  if (url.pathname.endsWith("/")) url.pathname += "index.html";
  if (!pages.has(url.href)) {
    // Verso emits double-quoted id attributes on the generated HTML elements.
    const html = fs.readFileSync(url, "utf8");
    pages.set(url.href, new Set(Array.from(html.matchAll(/\sid="([^"]+)"/g), m => m[1])));
  }
  if (!pages.get(url.href).has(anchor)) throw Error(`Missing Blueprint target for ${label} at ${href}`);
}

const dependencies = new Map(manifest.nodes.map(({ label }) => [label, new Set()]));
const rendered = new Set();
for (const graph of manifest.graphs) {
  for (const node of graph.nodes) {
    if (node.warnings.unknownRef || !dependencies.has(node.label)) {
      throw Error(`Unresolved Blueprint node ${node.label}`);
    }
    const preview = previews.get(primary.get(node.label));
    if (!preview || preview.label !== node.label || preview.key !== node.previewKey || preview.href !== node.href) {
      throw Error(`Blueprint link disagrees with the primary preview for ${node.label}`);
    }
    checkLink(node);
    rendered.add(node.label);
  }
  for (const { source, target } of graph.edges) dependencies.get(source).add(target);
}

const active = new Set();
const checked = new Set();
function visit(label) {
  if (checked.has(label)) return;
  if (!rendered.has(label)) throw Error(`Missing Blueprint graph node ${label}`);
  if (active.has(label)) throw Error(`Blueprint dependency cycle at ${label}`);
  active.add(label);
  for (const target of dependencies.get(label)) visit(target);
  active.delete(label);
  checked.add(label);
}

if (!dependencies.size) throw Error("Empty Blueprint");
for (const label of dependencies.keys()) visit(label);
console.log(`Checked Blueprint dependencies and links for ${checked.size} nodes on ${pages.size} pages`);

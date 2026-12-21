// Run after vbp check, which validates graph serialization and preview keys.
const { execFileSync } = require("node:child_process");
const fs = require("node:fs");
const path = require("node:path");

const directory = process.argv[2];
const style = fs.readFileSync("docs/manual/HydraDocs/Publishing/Manual.css", "utf8");
if (!style.trim()) throw Error("Empty manual stylesheet");

// Check the emitted renderer, so a stale local Blueprint build fails too.
const renderer = "-verso-data/Commands/graph.mjs";
const remedy = "Run hydra-prepare-lean in the current .#lean shell and rebuild the manual.";
for (const file of [renderer, "graph-libs/d3.min.js", "graph-libs/d3-graphviz.min.js", "graph-libs/LICENSES.txt"]) {
  const asset = fs.statSync(path.join(directory, file), { throwIfNoEntry: false });
  if (!asset?.isFile() || !asset.size) throw Error("Missing or empty " + file + ". " + remedy);
}
const graph = fs.readFileSync(path.join(directory, renderer), "utf8");
const defaults = graph.match(/^\s*const\s+defaultGraphRuntimeLibraryUrls\s*=\s*\{([^}]*)\}/m)?.[1] ?? "";
const fields = defaults.split(",").map(field => field.trim()).filter(Boolean).sort();
if (fields.length !== 2 || !/^d3\s*:\s*(["'])graph-libs\/d3\.min\.js\1$/.test(fields[0]) ||
    !/^graphviz\s*:\s*(["'])graph-libs\/d3-graphviz\.min\.js\1$/.test(fields[1])) {
  throw Error("Expected bundled Blueprint graph libraries. " + remedy);
}

const site = new URL("https://manual.invalid/site/");
// Code previews can push the full manifest beyond V8's single-string limit.
// Project the checked fields before decoding them in Node. VBP checks the full manifest.
const projection = `{
  nodes: [.nodes[] | {label, primaryKey, assessment: (.assessment | {requiredComplete, proofRoleComplete})}],
  previews: [.previews[] | {key, label, href, tags, authoredLabel, kind, codeData: {
    externalDecls: [.codeData.externalDecls[]? | {kind, present, canonical}],
    externalChecks: (.codeData.externalChecks // [])
  }}],
  graphs: [.graphs[] | {
    nodes: [.nodes[] | {label, href, previewKey, warnings: (.warnings | {unknownRef})}],
    edges: [.edges[] | {source, target}]
  }]
}`;
const manifest = JSON.parse(execFileSync("jq", ["-c", projection,
  path.join(directory, "-verso-data/blueprint-manifest.json")], { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 }));
const previews = new Map(manifest.previews.map(p => [p.key, p]));
const primary = new Map(manifest.nodes.map(n => [n.label, n.primaryKey]));
const pages = new Map();
const links = [];
const obligationIndexes = [];
let findBase, xref;

// Verso emits double-quoted attributes. Decode HTML once, before URL resolution.
const entities = { amp: "&", lt: "<", gt: ">", quot: '"', apos: "'" };
function attribute(text) {
  return text.replace(/&(amp|lt|gt|quot|apos|#\d+|#x[\da-fA-F]+);/g, (_, key) =>
    entities[key] ?? String.fromCodePoint(Number(key.slice(1).replace(/^x/, "0x"))));
}

function checkBuildMetadata(html, source) {
  const { projectRepository, projectRevision, blueprint, mathlib } = JSON.parse(source);
  const metadata = html.match(/<div class="bp_build_metadata"[^>]*>([\s\S]*?)<\/div>/)?.[1];
  if (!metadata) throw Error("Missing Blueprint build metadata");
  const commits = Array.from(
    metadata.matchAll(/<a class="bp_build_metadata_commit_link" href="([^"]+)"/g),
    match => attribute(match[1]),
  );
  const pins = projectRevision
    ? [{ repository: projectRepository, revision: projectRevision }, blueprint, mathlib]
    : [blueprint, mathlib];
  const expected = pins.map(({ repository, revision }) => repository.replace(/\.git$/, "") + "/commit/" + revision);
  if (!require("node:util").isDeepStrictEqual(commits, expected)) {
    throw Error("Blueprint commit links differ from the packaged source pins");
  }
  if (!projectRevision && !metadata.includes('<code class="bp_build_metadata_commit">unversioned</code>')) {
    throw Error("Expected an unversioned project label for a build without a revision");
  }
}

// Index emitted files, never read a filesystem path supplied by an href.
// Source listings provide line targets. Walk links only on manual reader pages.
for (const file of fs.readdirSync(directory, { recursive: true })) {
  if (!file.endsWith(".html")) continue;
  const source = fs.readFileSync(path.join(directory, file), "utf8");
  const reader = path.basename(file) === "index.html";
  if (reader && !source.includes(`<style>${style}</style>`)) {
    throw Error("Missing or stale manual stylesheet in " + file);
  }
  const html = source
    .replace(/<!--[\s\S]*?-->|<(script|style)\b[^>]*>[\s\S]*?<\/\1>/gi, "");
  const name = file.split(path.sep).join("/");
  if (name === "index.html" && process.env.HYDRA_MANUAL_PROVENANCE) {
    checkBuildMetadata(html, process.env.HYDRA_MANUAL_PROVENANCE);
  }
  const ids = new Map();
  for (const match of html.matchAll(/<[a-z][^>]*?\sid="([^"]+)"/gi)) {
    const id = attribute(match[1]);
    ids.set(id, !ids.has(id));
  }
  pages.set(name, ids);
  if (!reader) continue;
  const page = new URL(name.split("/").map(encodeURIComponent).join("/"), site);
  const base = new URL(attribute(html.match(/<base\b[^>]*?\shref="([^"]*)"/)?.[1] ?? ""), page);
  if (!base.href.startsWith(site.href)) throw Error("Expected local base in " + name);
  for (const [, tag, body] of html.matchAll(/<(ul|p) class="hydra-open-obligations">([\s\S]*?)<\/\1>/g)) {
    obligationIndexes.push({ tag, body, base });
  }
  if (name === "find/index.html") {
    findBase = base;
    // Check the redirect page's actual index, including names not used by this manual.
    // Verso v4.37+ fetches external xref.json instead of embedding window.xref inline.
    const expected = JSON.parse(fs.readFileSync(path.join(directory, "xref.json"), "utf8"));
    for (const targets of Object.values(expected["«Informal.Block.informal»"].contents)) {
      for (const target of targets) {
        if (!Object.hasOwn(target.data, "assessment")) throw Error("Missing public assessment");
      }
    }
    const embedded = source.match(/<script>window\.xref = ([^\n]+);\n/)?.[1];
    if (embedded !== undefined) {
      xref = JSON.parse(embedded);
      const stripped = structuredClone(expected);
      for (const targets of Object.values(stripped["«Informal.Block.informal»"].contents)) {
        for (const target of targets) delete target.data.assessment;
      }
      if (!require("node:util").isDeepStrictEqual(xref, stripped)) throw Error("Unexpected redirect index");
    } else {
      if (!source.includes('new URL("xref.json", document.baseURI)')) {
        throw Error("Expected external xref.json loader in find/index.html");
      }
      xref = expected;
    }
  }
  for (const match of html.matchAll(/<a\b[^>]*?\shref="([^"]*)"/g)) {
    const url = new URL(attribute(match[1]), base);
    if (url.origin === site.origin) links.push({ label: name, href: url.href });
  }
}

function checkLink({ label, href }, requireAnchor = true) {
  const url = new URL(href, site);
  if (!url.href.startsWith(site.href) || (requireAnchor && !url.hash)) {
    throw Error("Expected a local Blueprint target for " + label + " at " + href);
  }
  if (url.pathname.endsWith("/")) url.pathname += "index.html";
  const page = decodeURIComponent(url.pathname.slice(site.pathname.length));
  const anchor = decodeURIComponent(url.hash.slice(1));
  const ids = pages.get(page);
  if (!ids || (anchor && !ids.get(anchor))) throw Error("Missing or ambiguous target for " + label + " at " + href);

  // Demand an exact section lookup, even when Verso could suggest a similar slug.
  if (!requireAnchor && page === "find/index.html" && url.search) {
    const domains = url.searchParams.getAll("domain");
    const names = url.searchParams.getAll("name");
    const matches = xref[domains[0]]?.contents?.[names[0]];
    if (domains.length !== 1 || names.length !== 1 || !Array.isArray(matches) || matches.length !== 1) {
      throw Error("Missing or ambiguous lookup for " + label + " at " + href);
    }
    const { address, id } = matches[0];
    if (!address || !id) throw Error("Incomplete destination for " + href);
    const target = new URL(address.replace(/^\//, ""), findBase);
    target.hash = id;
    checkLink({ label: href, href: target.href });
  }
}

for (const link of links) checkLink(link, false);

function checkObligationIndex() {
  if (obligationIndexes.length !== 1) throw Error("Expected one rendered open obligation index");
  const [{ tag, body, base }] = obligationIndexes;
  const expected = new Map();
  for (const { primaryKey, assessment } of manifest.nodes) {
    const preview = previews.get(primaryKey);
    const decls = preview?.codeData?.externalDecls ?? [];
    if (preview?.kind === "theorem") {
      const nonTheorems = decls.filter(declaration => declaration.kind !== "theorem");
      if (nonTheorems.length > 0) {
        const names = nonTheorems.map(declaration => declaration.canonical).join(", ");
        throw Error(`Theorem ${preview.authoredLabel} pins non-theorem declaration(s): ${names}`);
      }
    } else if (preview?.kind === "definition") {
      const theorems = decls.filter(declaration => declaration.kind === "theorem");
      if (theorems.length > 0) {
        const names = theorems.map(declaration => declaration.canonical).join(", ");
        throw Error(`Definition ${preview.authoredLabel} must not pin theorem declaration(s): ${names}`);
      }
    }
    if (preview?.tags.includes("open-obligation")) {
      expected.set(preview.authoredLabel, new URL(preview.href, site).href);
    } else if (preview?.kind === "theorem") {
      const checks = new Map(preview.codeData?.externalChecks);
      const proved = decls.length > 0 && decls.every(declaration =>
        declaration.present === true && checks.get(declaration.canonical) === "proved");
      if (assessment?.requiredComplete !== true || assessment.proofRoleComplete !== true || !proved) {
        throw Error(`Theorem ${preview.authoredLabel} needs checked Lean evidence or an open-obligation tag`);
      }
      if (decls.length > 4) {
        throw Error(`Theorem ${preview.authoredLabel} pins ${decls.length} declarations (maximum 4 allowed)`);
      }
    }
  }
  if (expected.size === 0) {
    if (tag !== "p" || !body.trim() || body.includes("<")) throw Error("Expected the empty obligation notice");
    return 0;
  }
  if (tag !== "ul") throw Error("Expected a list of open obligations");
  const row = /<li>\s*<a href="([^"]+)">([^<]+)<\/a>\s*<\/li>/g;
  if (body.replace(row, "").trim()) throw Error("Malformed open obligation row");
  let count = 0;
  for (const [, href, text] of body.matchAll(row)) {
    const label = attribute(text);
    if (!expected.has(label)) throw Error(`Unexpected or duplicate open obligation ${label}`);
    if (new URL(attribute(href), base).href !== expected.get(label)) {
      throw Error(`Open obligation link disagrees with the primary preview for ${label}`);
    }
    expected.delete(label);
    count++;
  }
  if (expected.size) throw Error(`Missing open obligations: ${[...expected.keys()].join(", ")}`);
  return count;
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
const open = checkObligationIndex();
console.log(`Checked Blueprint dependencies and links for ${checked.size} nodes, ${links.length} local reader links and ${open} open obligations`);

// Verso search maps only these domains to results. Keep the full xref.json
// available to clients that also read Blueprint assessments.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { domainMappers } from "./domain-mappers.js";

const xref = JSON.parse(readFileSync("../xref.json", "utf8"));
const domains = Object.entries(xref).filter(([key]) => Object.hasOwn(domainMappers, key));
assert(domains.length, "No Verso search domains");
writeFileSync("search-domains.json", JSON.stringify(Object.fromEntries(domains)));

function replaceOnce(path, before, after) {
  const source = readFileSync(path, "utf8");
  assert.equal(source.split(before).length, 2, "Review Verso search in " + path);
  writeFileSync(path, source.replace(before, after));
}
for (const path of ["search-init.js", "search-page.js"]) {
  replaceOnce(path, 'fetch("xref.json")', 'fetch("-verso-search/search-domains.json")');
}
replaceOnce("../search/index.html", '<link rel="preload" href="xref.json" as="fetch"/>',
  '<link rel="preload" href="-verso-search/search-domains.json" as="fetch" crossorigin="anonymous"/>');

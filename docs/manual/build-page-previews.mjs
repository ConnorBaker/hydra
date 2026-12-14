import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { gzipSync } from "node:zlib";
import { bucket } from "./page-previews.mjs";
import { decodeBlueprintManifestFile, decodeBlueprintHtmlCache } from "./Commands/preview-runtime-data.mjs";

const read = name => JSON.parse(readFileSync(name, "utf8"));
const manifest = read("blueprint-manifest.json");
assert.equal(manifest.vbpInternalSchemaVersion, 17);
const { previews } = decodeBlueprintManifestFile(manifest);
const entries = decodeBlueprintHtmlCache(read("blueprint-html-cache.json"));
assert.equal(entries.size, previews.size);

// Pair each semantic record with its exact opaque HTML, including keys
// referenced by code-only previews. Leave the native files untouched.
const groups = Map.groupBy(previews.keys(), bucket);
const hash = createHash("sha256");
mkdirSync("previews");
for (const [id, keys] of groups) {
  const data = {
    previews: keys.map(key => previews.get(key)),
    entries: keys.map(key => {
      assert(entries.has(key), "No rendered fragment for " + key);
      return entries.get(key);
    }),
  };
  const bytes = gzipSync(JSON.stringify(data));
  hash.update(String(id)).update(bytes);
  writeFileSync("previews/" + id + ".bin", bytes);
}
const folder = "previews-" + hash.digest("hex").slice(0, 24);
renameSync("previews", folder);

const runtime = "blueprint-page-runtime.mjs";
const source = readFileSync(runtime, "utf8");
const hook = "const preview = createPreview(options);";
assert.equal(source.split(hook).length, 2, "Review Blueprint page initialization");
writeFileSync(runtime, 'import { pagePreview } from "./page-previews.mjs";\n' +
  source.replace(hook, 'const preview = pagePreview(createPreview(options), options, new URL("./' +
    folder + '/", import.meta.url));'));

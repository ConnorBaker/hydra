import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createReadStream, mkdirSync, readFileSync, renameSync, writeFileSync } from "node:fs";
import { createInterface } from "node:readline";
import { gzipSync } from "node:zlib";
import { bucket } from "./page-previews.mjs";
import {
  decodeBlueprintManifest, decodeBlueprintManifestFile, decodeBlueprintHtmlCache
} from "./Commands/preview-runtime-data.mjs";

// Each file starts with metadata followed by one keyed record per line.
// Keep the pinned decoder's key normalization and check duplicates across lines.
async function readRecords(path, field, decode) {
  const lines = createInterface({ input: createReadStream(path), crlfDelay: Infinity });
  const records = new Map();
  let metadata;
  for await (const line of lines) {
    const value = JSON.parse(line);
    if (metadata === undefined) {
      metadata = value;
      continue;
    }
    for (const [key, record] of decode({ [field]: [value] })) {
      assert(!records.has(key), field + " contains duplicate key " + key);
      records.set(key, record);
    }
  }
  assert(metadata, "Missing metadata in " + path);
  return { metadata, records };
}

const { metadata: manifest, records: previews } =
  await readRecords(process.argv[2], "previews", decodeBlueprintManifest);
assert.equal(manifest.vbpInternalSchemaVersion, 17);
decodeBlueprintManifestFile(manifest, previews);
const { records: entries } = await readRecords(process.argv[3], "entries", decodeBlueprintHtmlCache);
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
// The public preview module binds a default renderer at import time. The page
// must bind its own keyed renderer first, including the summary templates.
const api = 'import { createPreview } from "./api/preview.mjs";';
assert.equal(source.split(api).length, 2, "Review Blueprint preview import");
const hook = "const preview = createPreview(options);";
assert.equal(source.split(hook).length, 2, "Review Blueprint page initialization");
writeFileSync(runtime, 'import { pagePreview } from "./page-previews.mjs";\n' +
  source.replace(api, "").replace(hook, 'const preview = pagePreview(options, new URL("./' +
    folder + '/", import.meta.url));'));

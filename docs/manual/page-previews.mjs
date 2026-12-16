// The site build and the page use this same partition of exact Blueprint keys.
import {
  createBlueprintDataApi, decodeBlueprintHtmlCache, decodeBlueprintManifest
} from "./Commands/preview-runtime-data.mjs";
import { createPreviewRuntimeApi } from "./Commands/preview-runtime-api.mjs";
import { optionsWithDefaultDataBaseUrl } from "./blueprint-api-common.mjs";
import { bindTemplatePreviewDescriptors } from "./Commands/preview-runtime-template.mjs";

export function bucket(key) {
  let hash = 0;
  for (let i = 0; i < key.length; i++) hash = Math.imul(hash ^ key.charCodeAt(i), 16777619);
  return hash & 255;
}

// Only the default HTML page uses these lookups. The public data and graph
// APIs, explicit render options and native CLI still use their original files.
export function pagePreview(options, directory) {
  const createPreview = opts => createPreviewRuntimeApi(optionsWithDefaultDataBaseUrl(opts, import.meta.url));
  if (Object.keys(options).length || typeof DecompressionStream !== "function") return createPreview(options);
  const cache = new Map();
  async function load(id) {
    const response = await fetch(new URL(id + ".bin", directory));
    if (!response.ok) throw new Error("Missing preview data");
    const stream = response.body.pipeThrough(new DecompressionStream("gzip"));
    const data = await new Response(stream).json();
    return { previews: decodeBlueprintManifest(data), entries: decodeBlueprintHtmlCache(data) };
  }

  function lookup(field, fallback) {
    return async (key, opts) => {
      const id = bucket(key);
      if (!cache.has(id)) cache.set(id, load(id));
      const request = cache.get(id);
      try {
        const rows = (await request)[field];
        if (rows.has(key)) return rows.get(key);
      } catch {
        // A page may outlive its deployment. Fall back to the bulk API.
        if (cache.get(id) === request) cache.delete(id);
      }
      return fallback(key, opts);
    };
  }
  const dataApi = createBlueprintDataApi({ dataBaseUrl: import.meta.url });
  dataApi.loadManifestEntry = lookup("previews", dataApi.loadManifestEntry);
  dataApi.loadHtmlCacheEntry = lookup("entries", dataApi.loadHtmlCacheEntry);
  // The summary binds its hover handlers inside createPreview, before the
  // page gets the rendering methods used by inline, relation and graph previews.
  const preview = createPreview({
    templateBinder(root, opts) {
      return bindTemplatePreviewDescriptors(root, { ...opts, dataApi });
    },
  });
  const renderOptions = opts => opts?.fetchJson || opts?.dataApi ? opts : { ...opts, dataApi };
  return {
    ...preview,
    resolvePreviewHtml: (key, opts) => preview.resolvePreviewHtml(key, renderOptions(opts)),
    renderPreviewIntoSurface: (surface, key, opts) =>
      preview.renderPreviewIntoSurface(surface, key, renderOptions(opts)),
  };
}

{ pkgs, manual }:

# Keep the checked manual usable by native tools and bulk API clients.
# Only the default browser page renderer reads the extra preview files.
pkgs.runCommand "hydra-design-manual-pages" { nativeBuildInputs = [ pkgs.nodejs ]; } ''
  mkdir -p "$out"
  cp -R ${manual}/. "$out/"
  cd "$out/-verso-data"
  chmod u+w . blueprint-page-runtime.mjs
  cp ${./page-previews.mjs} page-previews.mjs
  cp ${./build-page-previews.mjs} build-page-previews.mjs
  node build-page-previews.mjs
  rm build-page-previews.mjs

  cd "$out/-verso-search"
  chmod u+w . search-init.js search-page.js ../search/index.html
  cp ${./build-search-index.mjs} build-search-index.mjs
  node build-search-index.mjs
  rm build-search-index.mjs
''

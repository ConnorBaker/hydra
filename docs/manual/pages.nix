{ pkgs, manual }:

# Keep the checked manual usable by native tools and bulk API clients.
# Only the default browser page renderer reads the extra preview files.
let
  tests = pkgs.lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
    previews = manual.tests.layout.overrideAttrs {
      name = "hydra-manual-page-previews";
      buildCommand = ''
        export HOME="$TMPDIR"
        python3 ${./check-page-previews.py} ${pages}
        touch "$out"
      '';
    };
  };
  pages = pkgs.runCommand "hydra-design-manual-pages" {
    nativeBuildInputs = [ pkgs.jq pkgs.nodejs ];
    passthru = { inherit tests; };
  } ''
    mkdir -p "$out"
    cp -R ${manual}/. "$out/"
    cd "$out/-verso-data"
    chmod u+w . blueprint-page-runtime.mjs
    cp ${./page-previews.mjs} page-previews.mjs
    cp ${./build-page-previews.mjs} build-page-previews.mjs
    # Keep each Node input string below V8's limit, even for large manuals.
    jq -ce 'if (.previews | type) == "array" then del(.graphs, .previews), .previews[]
            else error("Expected Blueprint previews array") end' \
      blueprint-manifest.json > "$TMPDIR/manifest.jsonl"
    jq -ce 'if (.entries | type) == "array" then del(.entries), .entries[]
            else error("Expected Blueprint HTML entries array") end' \
      blueprint-html-cache.json > "$TMPDIR/cache.jsonl"
    node build-page-previews.mjs "$TMPDIR/manifest.jsonl" "$TMPDIR/cache.jsonl"
    rm build-page-previews.mjs

    cd "$out/-verso-search"
    chmod u+w . search-init.js search-page.js ../search/index.html
    cp ${./build-search-index.mjs} build-search-index.mjs
    node build-search-index.mjs
    rm build-search-index.mjs
  '';
in
pages

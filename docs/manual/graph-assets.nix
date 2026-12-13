{ pkgs }:
let
  # These UMD builds match the default versions in VersoBlueprint's graph.mjs.
  # Read only the published artifacts. No package installation or build scripts.
  d3 = pkgs.fetchurl {
    url = "https://registry.npmjs.org/d3/-/d3-7.9.0.tgz";
    hash = "sha256-fjZgVxCiulSEZ5fIxtiIkRNBshWuUyV9wypJoLgkNV4=";
  };
  graph = pkgs.fetchurl {
    url = "https://registry.npmjs.org/d3-graphviz/-/d3-graphviz-5.6.0.tgz";
    hash = "sha256-sfRAFcN+XvGMsK7Y02H8V1aoH2aSbH9pHvK0cOS+Zl4=";
  };
  # d3-graphviz embeds the main-thread Graphviz WebAssembly runtime.
  wasmLicense = pkgs.fetchurl {
    url = "https://cdn.jsdelivr.net/npm/@hpcc-js/wasm@2.20.0/LICENSE";
    hash = "sha256-HrhfyXIkWY2tGFK11kg7vPCqhgh5DcxleloqdhrpyMY=";
  };
  graphvizLicense = pkgs.fetchurl {
    url = "https://gitlab.com/graphviz/graphviz/-/raw/12.1.0/LICENSE";
    hash = "sha256-zAe9K9a6hDqaKGXtiR1aO1g1pkurb6kJRUA+5Tll1G8=";
  };
in
pkgs.runCommand "hydra-lean-graph-assets" { } ''
  mkdir -p "$out"
  tar -xOzf ${d3} package/dist/d3.min.js > "$out/d3.min.js"
  tar -xOzf ${graph} package/build/d3-graphviz.min.js > "$out/d3-graphviz.min.js"
  tar -xOzf ${d3} package/package.json > "$out/d3.package.json"
  tar -xOzf ${graph} package/package.json > "$out/d3-graphviz.package.json"
  {
    echo "D3 7.9.0 — https://github.com/d3/d3/tree/v7.9.0"
    tar -xOzf ${d3} package/LICENSE
    echo
    echo "d3-graphviz 5.6.0 — https://github.com/magjac/d3-graphviz/tree/v5.6.0"
    tar -xOzf ${graph} package/LICENSE
    echo
    echo "@hpcc-js/wasm 2.20.0 — https://registry.npmjs.org/@hpcc-js/wasm/-/wasm-2.20.0.tgz"
    cat ${wasmLicense}
    echo
    echo "Graphviz 12.1.0 source — https://gitlab.com/graphviz/graphviz/-/tree/12.1.0"
    cat ${graphvizLicense}
  } > "$out/LICENSES.txt"
''

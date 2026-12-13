{
  pkgs,
  leanToolchain,
  leanRuntime ? import ./lean-runtime.nix { inherit pkgs leanToolchain; },
}:

let
  inherit (pkgs) lib;
  root = ../.;
  source = lib.fileset.toSource {
    inherit root;
    fileset = lib.fileset.unions [
      ../docs/manual
      ../lean
      ../HydraDocsMain.lean
      ../lakefile.toml
      ../lake-manifest.json
      ../lean-toolchain
    ];
  };
  setupLake = import ./lean-dependencies.nix { inherit pkgs; };
in
pkgs.stdenv.mkDerivation {
  pname = "hydra-design-manual";
  version = leanToolchain.version;
  src = source;
  nativeBuildInputs = [
    leanToolchain
    pkgs.git
    pkgs.nodejs
    pkgs.pkg-config
  ];
  buildInputs = [
    leanToolchain
    pkgs.openssl
  ];
  LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
  HYDRA_GRAPH_ASSETS = import ./lean-graph-assets.nix { inherit pkgs; };
  strictDeps = true;
  dontConfigure = true;
  passthru.lean = leanRuntime.lean;

  buildPhase = ''
    runHook preBuild
    ${setupLake}
    ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d .lake/packages/VersoBlueprint -p1 \
      < ${./patches/verso-blueprint-local-graph.patch}
    lake exe vbp build
    lake exe vbp check --site _out/site/html-multi
    node ${../scripts/check-blueprint-graph.cjs} _out/site/html-multi
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -R _out/site/html-multi/. "$out/"
    runHook postInstall
  '';
}

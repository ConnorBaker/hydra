{
  pkgs,
  leanToolchain,
  leanRuntime ? import ./lean-runtime.nix { inherit pkgs leanToolchain; },
}:

let
  inherit (pkgs) lib;
  root = ../.;
  # Blueprint reads the imported modules again to publish their source pages.
  graph = builtins.fromJSON (builtins.readFile ./lean-imports.json);
  modules = builtins.genericClosure {
    startSet = [ { key = "HydraDocsMain.lean"; } ];
    operator = node: map (key: { inherit key; }) graph.${node.key}.local;
  };
  source = lib.fileset.toSource {
    inherit root;
    fileset = lib.fileset.unions (
      [
        ../docs/manual/HydraDocs/Publishing/Manual.css
        ../lean-toolchain
      ]
      ++ map (node: root + "/${node.key}") modules
    );
  };
  # setupLake writes both local Lake files. Keep the two libraries used by
  # the manual without registering application, example or test targets.
  lake = builtins.fromTOML (builtins.readFile ../lakefile.toml);
  setupLake = import ./lean-dependencies.nix {
    inherit pkgs;
    config = builtins.removeAttrs lake [ "lean_exe" ] // {
      defaultTargets = [ "HydraDocs" ];
      lean_lib = builtins.filter (
        target:
        builtins.elem target.name [
          "Hydra"
          "HydraDocs"
        ]
      ) lake.lean_lib;
    };
  };
in
pkgs.stdenv.mkDerivation (finalAttrs: {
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

  passthru.tests = lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
    layout =
      pkgs.runCommand "hydra-manual-layout"
        {
          nativeBuildInputs = [ (pkgs.python3.withPackages (p: [ p.playwright ])) ];
          CHROMIUM = lib.getExe pkgs.chromium;
          FONTCONFIG_FILE = pkgs.makeFontsConf {
            fontDirectories = [
              pkgs.dejavu_fonts
              pkgs.liberation_ttf
            ];
          };
        }
        ''
          export HOME="$TMPDIR"
          python3 ${../scripts/check-manual-layout.py} ${finalAttrs.finalPackage}
          touch "$out"
        '';
  };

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
})

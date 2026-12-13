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
  workspace = import ./lean/workspace.nix { inherit lib; };
  libraries = builtins.filter (pkg: lib.hasPrefix "packages/" pkg.path) workspace.packages;
  # Lake needs the declared package graph to resolve imports, even when
  # the manual reads only some of a library's modules.
  source = lib.fileset.toSource {
    inherit root;
    fileset = lib.fileset.unions (
      [
        ../docs/manual/HydraDocs/Publishing/Manual.css
        ../lean-toolchain
      ]
      ++ map (pkg: root + "/${pkg.path}/lakefile.toml") libraries
      ++ map (node: root + "/${node.key}") modules
    );
  };
  lake = workspace.root;
  setupLake =
    args:
    import ./lean-dependencies.nix (
      {
        inherit pkgs;
        directPackages = [
          "cslib"
          "lean-grpc"
          "mathlib"
          "verso"
          "VersoBlueprint"
        ];
      }
      // args
    );
  # The tools need no local targets or path dependencies.
  setupTools = setupLake {
    config = {
      inherit (lake) name;
      require = builtins.filter (dep: !(dep ? path)) lake.require;
    };
  };
  setupManual = setupLake {
    metadataOnly = true;
    config = builtins.removeAttrs lake [ "lean_exe" ] // {
      defaultTargets = [ "HydraDocs" ];
      lean_lib = builtins.filter (target: target.name == "HydraDocs") lake.lean_lib;
      require = builtins.filter (dep: !(dep ? path) || lib.hasPrefix "packages/" dep.path) lake.require;
    };
  };
  compiler = {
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
    strictDeps = true;
  };
  # Local module bodies and CSS belong to the renderer. Only the set of
  # external imports from the manual is needed to select Lake targets.
  external = lib.sort builtins.lessThan (
    lib.unique (lib.concatMap (node: graph.${node.key}.external) modules)
  );
  targets = map (name: "+${name}:irArts") (
    builtins.filter (
      name:
      !(builtins.elem (builtins.head (lib.splitString "." name)) [
        "Init"
        "Lean"
        "Lake"
        "Std"
      ])
    ) external
  );
  tools =
    pkgs.runCommandCC "hydra-manual-tools"
      (
        compiler
        // {
          # Keep Lake traces, native libraries and the executable together.
          dontFixup = true;
        }
      )
      ''
        mkdir source
        cd source
        ${setupTools}
        ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d .lake/packages/VersoBlueprint -p1 \
          < ${./patches/verso-blueprint-local-graph.patch}
        lake build vbp ${lib.escapeShellArgs targets}
        mkdir -p "$out/.lake"
        mv .lake/packages "$out/.lake/"
      '';
in
pkgs.stdenv.mkDerivation (finalAttrs: {
  inherit (compiler)
    nativeBuildInputs
    buildInputs
    LEAN_CC
    strictDeps
    ;
  pname = "hydra-design-manual";
  version = leanToolchain.version;
  src = source;
  HYDRA_GRAPH_ASSETS = import ./lean-graph-assets.nix { inherit pkgs; };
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
    # Source pages resolve real paths beneath .lake/packages. Lake may
    # update shared-library traces when the build directory changes.
    cp -R ${tools}/.lake .
    chmod -R u+w .lake
    ${setupManual}
    export LEAN_SRC_PATH=${lib.escapeShellArg (lib.concatMapStringsSep ":" (pkg: pkg.path) libraries)}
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

{
  pkgs,
  leanToolchain,
  leanRuntime,
  workspace,
  prepareDependencies,
  projectRepository,
  projectRevision ? null,
}:

let
  inherit (pkgs) lib;
  root = ../../.;
  manifest = builtins.fromJSON (builtins.readFile ../../lake-manifest.json);
  pin =
    name:
    let
      package = lib.findFirst (pkg: pkg.name == name && pkg.type == "git") (
        throw "Hydra manual requires a Git pin for ${name}"
      ) manifest.packages;
    in
    {
      repository = package.url;
      revision = package.rev;
      requested = package.inputRev;
    };
  # Blueprint reads the imported modules again to publish their source pages.
  imports = workspace.selectImports workspace.graph [ "HydraDocsMain.lean" ];
  inherit (workspace) libraries;
  # Lake needs the declared package graph to resolve imports, even when
  # the manual reads only some of a library's modules.
  source = lib.fileset.toSource {
    inherit root;
    fileset = lib.fileset.unions (
      [
        ./HydraDocs/Publishing/Manual.css
        ../../lean-toolchain
      ]
      ++ map (pkg: root + "/${pkg.path}/lakefile.toml") libraries
      ++ map (file: root + "/${file}") imports.files
    );
  };
  lake = workspace.root;
  setupLake =
    args:
    prepareDependencies (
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
      require = workspace.libraryRequirements;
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
  external = lib.sort builtins.lessThan imports.external;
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
          < ${../../packaging/patches/verso-blueprint-local-graph.patch}
        ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d .lake/packages/VersoBlueprint -p1 \
          < ${../../packaging/patches/verso-blueprint-v437-html.patch}
        lake build vbp ${lib.escapeShellArgs targets}
        mkdir -p "$out/.lake"
        mv .lake/packages "$out/.lake/"
      '';
in
pkgs.stdenv.mkDerivation (finalAttrs: {
  nativeBuildInputs = compiler.nativeBuildInputs ++ [ pkgs.jq ];
  inherit (compiler)
    buildInputs
    LEAN_CC
    strictDeps
    ;
  pname = "hydra-design-manual";
  version = leanToolchain.version;
  src = source;
  HYDRA_MANUAL_PROVENANCE = builtins.toJSON {
    inherit projectRepository projectRevision;
    blueprint = pin "VersoBlueprint";
    mathlib = pin "mathlib";
  };
  HYDRA_GRAPH_ASSETS = import ./graph-assets.nix { inherit pkgs; };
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
          python3 ${../../scripts/check-manual-layout.py} ${finalAttrs.finalPackage} ${./HydraDocs/Protocols.lean}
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
    ${pkgs.patch}/bin/patch --batch --forward --fuzz=0 -d .lake/packages/VersoBlueprint -p1 \
      < ${../../packaging/patches/verso-blueprint-build-metadata.patch}
    export LEAN_SRC_PATH=${lib.escapeShellArg (lib.concatMapStringsSep ":" (pkg: pkg.path) libraries)}
    lake exe vbp build
    lake exe vbp check --site _out/site/html-multi
    node ${../../scripts/check-blueprint-graph.cjs} _out/site/html-multi
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out"
    cp -R _out/site/html-multi/. "$out/"
    runHook postInstall
  '';
})

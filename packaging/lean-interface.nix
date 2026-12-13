# A LEAN_PATH entry for clients of the checked library modules. Build the
# selected imports from source so the output contains no executable, manual,
# test library or larger role's prebuilt package tree.
{ pkgs, leanToolchain }:
let
  inherit (pkgs) lib;
  lake = (import ./lean-workspace.nix { inherit lib; }).config;
  graph = builtins.fromJSON (builtins.readFile ./lean-imports.json);
  owns =
    target: file:
    lib.hasPrefix "${target.srcDir}/" file
    && lib.any (root: lib.hasPrefix "${root}." graph.${file}.module || root == graph.${file}.module) (
      target.roots or [ target.name ]
    );
  library = lib.filterAttrs (
    file: row: lib.hasPrefix "Hydra." row.module && lib.any (target: owns target file) lake.lean_lib
  ) graph;
  paths = lib.mapAttrs' (file: row: lib.nameValuePair row.module file) library;
  select =
    modules:
    let
      roots = lib.sort builtins.lessThan (lib.unique modules);
      files = map (n: n.key) (
        builtins.genericClosure {
          startSet = map (module: {
            key = paths.${module} or (throw "Unknown Hydra interface module: ${module}");
          }) roots;
          operator = n: map (key: { inherit key; }) library.${n.key}.local;
        }
      );
      external = lib.unique (lib.concatMap (file: library.${file}.external) files);
    in
    {
      inherit roots files external;
    };
  build =
    name: modules:
    let
      inherit (select modules) roots files external;
      # A seed may depend only on profiles requested in full. Unrelated
      # profile imports must not invalidate this build.
      included = lib.filter (ms: lib.all (m: builtins.elem m roots) ms) (builtins.attrValues interfaces);
      setup = import ./lean-prebuilt.nix {
        inherit pkgs leanToolchain;
        modules = [ ];
        interfaceSets = map (ms: (select ms).external) included;
      };
      grpc = setup.hasGrpc external;
      selected = lib.filter (target: lib.any (owns target) files) lake.lean_lib;
      config = {
        inherit (lake) name leanOptions;
        lean_lib = selected;
      };
    in
    assert lib.assertMsg (roots != [ ]) "Select at least one Hydra interface module.";
    pkgs.stdenv.mkDerivation {
      pname = name;
      version = leanToolchain.version;
      src = lib.fileset.toSource {
        root = ../.;
        fileset = lib.fileset.unions (map (file: ../. + "/${file}") files);
      };
      nativeBuildInputs = [ leanToolchain ] ++ lib.optional grpc pkgs.pkg-config;
      buildInputs = lib.optional grpc pkgs.openssl;
      strictDeps = true;
      dontConfigure = true;
      env.LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
      buildPhase = ''
        runHook preBuild
        ${setup.prepare {
          inherit config;
          modules = external;
        }}
        lake build ${lib.escapeShellArgs (map (module: "+${module}:irArts") roots)}
        runHook postBuild
      '';
      installPhase = ''
        runHook preInstall
        mkdir -p "$out/lib/lean"
        for modules in .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean; do
          if [ -d "$modules" ]; then
            (
              cd "$modules"
              find -L . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) \
                ! -name '*.hash' -exec cp -L --no-preserve=mode --parents -t "$out/lib/lean" -- {} +
            )
          fi
        done
        runHook postInstall
      '';
      doInstallCheck = true;
      installCheckPhase = ''
        runHook preInstallCheck
        cd "$TMPDIR"
        LEAN_PATH="$out/lib/lean" lean -DwarningAsError=true --stdin <<'LEAN'
        ${lib.concatMapStringsSep "\n" (module: "import ${module}") roots}
        LEAN
        runHook postInstallCheck
      '';
      passthru = { inherit leanToolchain roots; };
    };
  interfaces = {
    jobset = [
      "Hydra.Jobset.Service"
      "Hydra.Jobset.ActivityObservation"
    ];
    evaluation = [
      "Hydra.Evaluator.Backend"
      "Hydra.Evaluator.Journal"
    ];
    placement = [ "Hydra.Scheduler.Snapshot.Basic" ];
    completion = [ "Hydra.Completion.Reserved" ];
    store = [ "Hydra.Store.Capabilities" ];
  };
in
{
  fromModules = build "hydra-lean-interface";
  packages =
    lib.mapAttrs' (
      domain: modules:
      let
        name = "hydra-lean-${domain}-interface";
      in
      lib.nameValuePair name (build name modules)
    ) interfaces
    // {
      # Lean resolves a top-level namespace in the first matching directory.
      # Install these together for clients spanning more than one interface.
      hydra-lean-interfaces = build "hydra-lean-interfaces" (
        lib.concatLists (builtins.attrValues interfaces)
      );
    };
}

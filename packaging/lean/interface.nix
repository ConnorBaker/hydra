# A LEAN_PATH entry for clients of the checked library modules. Build the
# selected imports from source so the output contains no executable, manual,
# test library or larger role's prebuilt package tree.
{ pkgs, leanToolchain }:
let
  inherit (pkgs) lib;
  workspace = import ./workspace.nix { inherit lib; };
  graph = builtins.fromJSON (builtins.readFile ../lean-imports.json);
  # Only library packages contribute client modules. Lake sees the selected
  # targets together in one projected project, each at its own source root.
  libraries = lib.listToAttrs (
    map (p: lib.nameValuePair p.path (map (target: target // { srcDir = p.path; }) p.config.lean_lib)) (
      lib.filter (p: lib.hasPrefix "packages/" p.path) workspace.packages
    )
  );
  owner = file: lib.concatStringsSep "/" (lib.take 2 (lib.splitString "/" file));
  library = lib.filterAttrs (file: _: builtins.hasAttr (owner file) libraries) graph;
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
    {
      name,
      modules,
      allowGrpc ? false,
    }:
    let
      inherit (select modules) roots files external;
      # A seed may depend only on profiles requested in full. Unrelated
      # profile imports must not invalidate this build.
      owners = lib.unique (map owner files);
      profiles = lib.filterAttrs (domain: _: builtins.elem "packages/${domain}-api" owners) interfaces;
      included = lib.filter (ms: lib.all (m: builtins.elem m roots) ms) (builtins.attrValues profiles);
      setup = import ../lean-prebuilt.nix {
        inherit pkgs leanToolchain;
        interfaceSets = map (ms: (select ms).external) included;
      };
      grpc = setup.hasGrpc external;
      selected = lib.concatMap (path: libraries.${path}) owners;
      config = {
        inherit (workspace.root) name leanOptions;
        lean_lib = selected;
      };
    in
    assert lib.assertMsg (roots != [ ]) "Select at least one Hydra interface module.";
    assert lib.assertMsg (allowGrpc || !grpc) "Unexpected gRPC dependency in ${name}";
    pkgs.stdenv.mkDerivation {
      pname = name;
      version = leanToolchain.version;
      src = lib.fileset.toSource {
        root = ../../.;
        fileset = lib.fileset.unions (map (file: ../../. + "/${file}") files);
      };
      nativeBuildInputs = [ leanToolchain ] ++ lib.optional grpc pkgs.pkg-config;
      buildInputs = lib.optional grpc pkgs.openssl;
      strictDeps = true;
      allowedReferences = [ ];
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
        # A client should see precisely the reachable local modules.
        (cd "$out/lib/lean"; find . -path './Hydra*.olean' -type f -print | LC_ALL=C sort) > installed
        LC_ALL=C sort > expected <<'MODULES'
        ${lib.concatMapStringsSep "\n" (
          file: "./" + lib.replaceStrings [ "." ] [ "/" ] library.${file}.module + ".olean"
        ) files}
        MODULES
        diff -u expected installed
        LEAN_PATH="$out/lib/lean" lean -DwarningAsError=true --stdin <<'LEAN'
        ${lib.concatMapStringsSep "\n" (module: "import ${module}") roots}
        LEAN
        runHook postInstallCheck
      '';
      passthru = { inherit leanToolchain roots; };
    };
  # Name the public entry points relative to the actual API libraries.
  # A profile cannot silently grow a dependency on another local package.
  interfaces =
    lib.mapAttrs
      (
        domain: entries:
        let
          path = "packages/${domain}-api";
          targets = libraries.${path};
          root = (builtins.head targets).name;
          modules = map (entry: "${root}.${entry}") entries;
        in
        assert lib.assertMsg (
          builtins.length targets == 1 && lib.all (file: owner file == path) (select modules).files
        ) "Expected a self-contained interface library in ${path}";
        modules
      )
      {
        jobset = [
          "Service"
          "ActivityObservation"
        ];
        evaluation = [
          "Backend"
          "Journal"
        ];
        placement = [ "Snapshot.Basic" ];
        completion = [ "Reserved" ];
        store = [ "Capabilities" ];
      };
in
{
  fromModules =
    modules:
    build {
      name = "hydra-lean-interface";
      inherit modules;
      allowGrpc = true;
    };
  packages =
    lib.mapAttrs' (
      domain: modules:
      let
        name = "hydra-lean-${domain}-interface";
      in
      lib.nameValuePair name (build {
        inherit name modules;
      })
    ) interfaces
    // {
      # Install these together for clients spanning more than one interface.
      hydra-lean-interfaces = build {
        name = "hydra-lean-interfaces";
        modules = lib.concatLists (builtins.attrValues interfaces);
      };
    };
}

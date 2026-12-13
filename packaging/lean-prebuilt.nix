{
  pkgs,
  leanToolchain,
  # Interface clients need interpreter artifacts but no native executable.
  interfaceSets ? null,
}:
let
  inherit (pkgs) lib;
  roots = import ./lean/prebuilt-roots.nix;
  setupLake = args: import ./lean-dependencies.nix ({ inherit pkgs; } // args);
  # Package dependencies follow the pinned Lake manifest. Vir.Hash is normally
  # inherited via VersoBlueprint. Require it directly for native builds.
  grpc = {
    name = "grpc";
    roots = [
      "Bytes"
      "Grpc"
      "H2"
      "Hpack"
      "Proto"
    ];
    require = [ "lean-grpc" ];
    inherited = [ ];
  };
  groups = [
    grpc
    {
      name = "vir";
      roots = [ "Vir" ];
      require = [ "lean_vir" ];
      inherited = [ ];
    }
    {
      name = "mathlib";
      roots = [
        "Batteries"
        "Cslib"
        "Mathlib"
      ];
      require = [
        "mathlib"
        "cslib"
      ];
      inherited = [
        "plausible"
        "LeanSearchClient"
        "importGraph"
        "proofwidgets"
        "aesop"
        "Qq"
        "batteries"
        "Cli"
      ];
    }
  ];
  root = module: builtins.head (lib.splitString "." module);
  imports =
    group: names:
    lib.sort builtins.lessThan (
      lib.unique (builtins.filter (module: builtins.elem (root module) group.roots) names)
    );
  settings = selected: config: {
    packages = lib.concatMap (group: group.require ++ group.inherited) selected;
    config = config // {
      require = map (name: { inherit name; }) (lib.concatMap (group: group.require) selected);
    };
  };
  # A module's :o facet compiles only its own object. An executable also asks
  # Lake for transitive native objects and package link inputs such as tls_ffi.
  build =
    group: names: previous:
    let
      config = {
        name = "hydra";
        lean_exe = [
          {
            name = "dependencies";
            root = "Dependencies";
          }
        ];
      };
    in
    pkgs.runCommandCC "hydra-lean-${group.name}-dependencies"
      {
        nativeBuildInputs = [ leanToolchain ] ++ lib.optional (group.name == "grpc") pkgs.pkg-config;
        buildInputs = [ leanToolchain ] ++ lib.optional (group.name == "grpc") pkgs.openssl;
        env.LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
        strictDeps = true;
        # Lake's hashes refer to the unmodified native objects.
        dontFixup = true;
      }
      ''
        # Lake tracks absolute object paths for precompiled libraries. Build
        # them at their final path so importing components can reuse the link.
        mkdir -p .lake "$out"
        ln -s "$out" .lake/packages
        ${setupLake (
          (settings [ group ] config)
          // {
            prebuilt = lib.optional (previous != null) previous;
            extend = previous != null;
          }
        )}
        cat > Dependencies.lean <<'LEAN'
        ${lib.concatMapStringsSep "\n" (name: "import ${name}") names}
        def main : IO Unit := pure ()
        LEAN
        lake build ${if interfaceSets == null then "dependencies" else "+Dependencies:irArts"}
      '';
  prebuild =
    group:
    let
      # The combined interface can extend the largest set of direct imports
      # from a selected profile in this family, without building any Hydra code.
      shared =
        if interfaceSets == null then
          common ++ imports group roots.shared
        else
          lib.foldl' (
            best: candidate: if builtins.length candidate > builtins.length best then candidate else best
          ) [ ] (map (imports group) interfaceSets);
      common = if interfaceSets == null then imports group roots.base else [ ];
      remaining = lib.subtractLists common shared;
      extend =
        layers: extra:
        layers ++ lib.optional (extra != [ ]) (build group extra (lib.last ([ null ] ++ layers)));
      base = extend [ ] common;
      full = extend base remaining;
    in
    group
    // {
      # Add only the requested imports absent from this family's common set.
      # Lake resolves their transitive imports against the cached artifacts.
      layersForModules =
        names:
        let
          requested = imports group names;
          needsFull = common == [ ] || lib.intersectLists remaining requested != [ ];
        in
        extend (if needsFull then full else base) (lib.subtractLists shared requested);
    };
  built = map prebuild groups;
  select = modules: builtins.filter (group: imports group modules != [ ]) built;
in
{
  hasGrpc = modules: imports grpc modules != [ ];
  # Resolve once per consumer closure. The same package tree supplies the
  # Lean imports and the corresponding native objects.
  providers =
    modules:
    map (
      group:
      let
        layers = group.layersForModules modules;
      in
      {
        inherit (group) name roots;
        inherit layers;
        packages = group.require ++ group.inherited;
        root = lib.last layers;
      }
    ) (select modules);
  prepare =
    {
      modules,
      config,
    }:
    let
      selected = select modules;
      prebuilt = map (group: lib.last (group.layersForModules modules)) selected;
    in
    setupLake ((settings selected config) // { inherit prebuilt; });
}

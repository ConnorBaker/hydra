{
  pkgs,
  leanToolchain,
  # Interface clients need interpreter artifacts but no native executable.
  interfaceSets ? null,
}:
let
  inherit (pkgs) lib;
  # Explicit external build-cache roots. Deriving them from the number of
  # Hydra services importing a module would let an edit to one service
  # rebuild other services. Choose cache roots independently of that graph.
  # The isolation check rejects unused roots in the direct gateway's Mathlib
  # cache. Review the base if that import set shrinks.
  roots = {
    base = [
      "Batteries.Data.Except"
      "Mathlib.Data.Set.Operations"
      "Mathlib.Logic.Function.Basic"
    ];
    shared = [
      "Cli"
      "Mathlib.Algebra.BigOperators.Group.Finset.Basic"
      "Mathlib.Algebra.Group.Support"
      "Mathlib.Algebra.Order.Group.Unbundled.Basic"
      "Mathlib.Algebra.Order.Monoid.Canonical.Defs"
      "Mathlib.Algebra.Order.Ring.Int"
      "Mathlib.Basic.Rel"
      "Mathlib.Data.Finset.Card"
      "Mathlib.Data.Fintype.Basic"
      "Mathlib.Data.Set.Basic"
      "Mathlib.Data.Set.Finite.Basic"
      "Mathlib.Data.Set.Functor"
      "Mathlib.Data.Set.Insert"
      "Mathlib.Data.Set.Lattice.Disjoint"
      "Mathlib.Data.Set.Lattice.Indexed"
      "Mathlib.Data.Set.Pairwise.Lattice"
      "Mathlib.Logic.Relation"
      "Mathlib.Order.Fin.Basic"
      "Mathlib.Order.Interval.Set.Defs"
      "Mathlib.Tactic.Tauto"
      "Grpc"
      "Grpc.Client"
      "Grpc.Health"
      "Grpc.Server"
      "Proto"
      "Vir.Hash"
    ];
  };
  setupLake = args: import ./dependencies.nix ({ inherit pkgs; } // args);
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
  batteries = {
    name = "batteries";
    roots = [ "Batteries" ];
    require = [ "batteries" ];
    inherited = [ ];
  };
  cli = {
    name = "cli";
    roots = [ "Cli" ];
    require = [ "Cli" ];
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
        "Aesop"
        "Batteries"
        "Cli"
        "Cslib"
        "Mathlib"
        "Plausible"
        "Qq"
      ];
      require = [
        "mathlib"
        "cslib"
        "Cli"
        "Qq"
        "aesop"
      ];
      inherited = [
        "plausible"
        "LeanSearchClient"
        "importGraph"
        "proofwidgets"
        "batteries"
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
      # The pinned Grpc and Proto roots already import these modules. Reuse
      # their native objects without building another layer and relinking the
      # same gRPC library. Interface profiles can omit both umbrella imports.
      covered =
        shared
        ++ lib.optionals (interfaceSets == null && group.name == "grpc") [
          "Grpc.Status"
          "Proto.Wire"
        ];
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
          # The pinned shared Mathlib imports already build these modules.
          # Base-only and interface consumers may still need an extension.
          inherited = lib.optionals (interfaceSets == null && group.name == "mathlib" && needsFull) [
            "Batteries.Data.List.Basic"
            "Mathlib.Data.Finset.Basic"
            "Mathlib.Data.Finset.Image"
          ];
        in
        extend (if needsFull then full else base) (lib.subtractLists (covered ++ inherited) requested);
    };
  built = map prebuild groups;
  # Choose once for the whole consumer. Mathlib and CSLib already provide
  # Batteries and Cli, so a mixed graph must use their copy on every dependency path.
  select =
    modules:
    map (
      group:
      if group.name == "mathlib" && imports group modules == imports batteries modules then
        prebuild batteries
      else if group.name == "mathlib" && imports group modules == imports cli modules then
        prebuild cli
      else
        group
    ) (builtins.filter (group: imports group modules != [ ]) built);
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

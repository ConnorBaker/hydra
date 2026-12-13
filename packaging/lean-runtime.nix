{
  pkgs,
  leanToolchain,
  withFixtures ? true,
}:

let
  inherit (pkgs) lib;
  workspace = import ./lean/workspace.nix { inherit lib; };
  # Documentation has a separate Lake environment. Only the interpreter
  # requests the entire remaining graph, including the standalone test scripts.
  graph = lib.filterAttrs (
    file: _:
    builtins.match "(packages|services|lean-tests|nixos-tests|examples/headless)/.*" file != null
  ) (builtins.fromJSON (builtins.readFile ./lean-imports.json));
  leanShared = import ./lean-shared.nix { inherit pkgs leanToolchain; };
  prebuilt = import ./lean-prebuilt.nix { inherit pkgs leanToolchain; };
  scope = import ./lean/scope.nix {
    inherit
      pkgs
      leanToolchain
      leanShared
      graph
      workspace
      ;
    external = import ./lean-external.nix {
      inherit
        pkgs
        leanToolchain
        leanShared
        prebuilt
        ;
    };
    managedBuild = programs.hydra-managed-build;
  };
  # A standalone library exports its whole package, while its dependencies
  # are selected from the imports of that package alone.
  libraries = lib.listToAttrs (
    map (
      pkg:
      let
        files = builtins.filter (lib.hasPrefix "${pkg.path}/") (builtins.attrNames graph);
      in
      lib.nameValuePair pkg.name (scope.select files).libraries.${pkg.name}
    ) (builtins.filter (pkg: lib.hasPrefix "packages/" pkg.path) workspace.packages)
  );
  programs = lib.mapAttrs (_: scope.program) workspace.services;
  fromDirectory =
    dir:
    lib.listToAttrs (
      map (target: lib.nameValuePair target.name (scope.program target)) (
        builtins.filter (target: target.srcDir == dir) workspace.root.lean_exe
      )
    );
  verifiers = fromDirectory "nixos-tests";
  components = programs // verifiers // fromDirectory "examples/headless";
  farm =
    name: executables:
    pkgs.linkFarm name (
      lib.mapAttrsToList (program: drv: {
        name = "bin/${program}";
        path = lib.getExe drv;
      }) executables
    );
  production = farm "hydra-lean-production" programs;
  fixtures = farm "hydra-lean-fixtures" (programs // verifiers);
  clients = import ./lean/interpreter.nix {
    inherit pkgs leanToolchain;
    scope = scope.select (builtins.attrNames graph);
  };
in
production
// {
  inherit
    components
    programs
    production
    libraries
    ;
}
// lib.optionalAttrs withFixtures {
  inherit fixtures verifiers;
  inherit (clients) interpreter;
  # GrpcRegistrations imports each production executable root dynamically.
  productionLibrary = clients.library "hydra-lean-production-library" production programs;
  lean = clients.library "hydra-lean-library" fixtures (programs // verifiers);
}

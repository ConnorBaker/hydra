{ pkgs }:

let
  inherit (pkgs) lib;
  workspace = import ./workspace.nix { inherit lib; };
  inherit (import ./toolchain.nix { inherit pkgs; }) leanToolchain leanShared;
  prepareDependencies = import ./dependencies.nix;
  # Documentation has a separate Lake environment. Only the full interpreter
  # requests the entire remaining graph, including the standalone test scripts.
  graph = lib.filterAttrs (
    file: _:
    builtins.match "(packages|services|lean-tests|nixos-tests|examples/headless)/.*" file != null
  ) workspace.graph;
  prebuilt = import ./prebuilt.nix { inherit pkgs leanToolchain; };
  scope = import ./scope.nix {
    inherit
      pkgs
      leanToolchain
      leanShared
      graph
      workspace
      ;
    external = import ./external.nix {
      inherit
        pkgs
        leanToolchain
        leanShared
        prebuilt
        ;
    };
    managedBuild = allPrograms.hydra-managed-build;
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
    ) workspace.libraries
  );
  allPrograms = lib.mapAttrs (_: scope.program) workspace.services;
  # Publish the same host programs individually and in the production bundle.
  programs = removeAttrs allPrograms (
    lib.optionals (!pkgs.stdenv.hostPlatform.isLinux) [
      "hydra-managed-build"
      "hydra-phase-collect"
      "hydra-managed-warm-executor"
    ]
  );
  fromDirectory =
    dir:
    lib.listToAttrs (
      map (target: lib.nameValuePair target.name (scope.program target)) (
        builtins.filter (target: target.srcDir == dir) workspace.root.lean_exe
      )
    );
  verifiers = fromDirectory "nixos-tests";
  components = allPrograms // verifiers // fromDirectory "examples/headless";
  farm =
    name: executables:
    pkgs.linkFarm name (
      lib.mapAttrsToList (program: drv: {
        name = "bin/${program}";
        path = lib.getExe drv;
      }) executables
    );
  production = farm "hydra-lean-production" programs;
  fixtures = farm "hydra-lean-fixtures" (allPrograms // verifiers);
  clientsFor =
    roots:
    import ./interpreter.nix {
      inherit pkgs leanToolchain;
      scope = scope.select roots;
    };
  clients = clientsFor (builtins.attrNames graph);
  # This farm also exposes the separately built programs and test entry points.
  runtime = production // {
    inherit
      components
      programs
      production
      libraries
      fixtures
      verifiers
      ;
    inherit (clients) interpreter;
    interpreterFor = roots: (clientsFor roots).interpreter;
    # Fixtures import every service root and exercise the collector with a fake systemctl.
    productionLibrary =
      clients.library "hydra-lean-production-library" (farm "hydra-lean-production" allPrograms)
        allPrograms;
    lean = clients.library "hydra-lean-library" fixtures (allPrograms // verifiers);
  };
in
{
  inherit
    leanToolchain
    leanShared
    runtime
    workspace
    prepareDependencies
    ;
  interface = import ./interface.nix { inherit pkgs leanToolchain workspace; };
}

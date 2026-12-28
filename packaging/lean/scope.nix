{
  pkgs,
  leanToolchain,
  leanShared,
  graph,
  workspace,
  external,
  managedBuild,
}:

let
  inherit (pkgs) lib;
  root = ../..;
  build = import ./build.nix {
    inherit
      pkgs
      leanToolchain
      leanShared
      graph
      ;
  };
  packages = lib.listToAttrs (map (pkg: lib.nameValuePair pkg.path pkg) workspace.packages);
  # The root Lake file also exports test support libraries alongside fixtures.
  support = map (target: {
    name = target.name;
    path = target.srcDir;
    config = {
      inherit (target) name;
      inherit (workspace.root) leanOptions;
      lean_lib = [ (removeAttrs target [ "srcDir" ]) ];
    };
  }) (builtins.filter (lib: lib.srcDir == "nixos-tests") workspace.root.lean_lib);
  libraries = workspace.libraries ++ support;
  owns =
    pkg: file:
    lib.hasPrefix "${pkg.path}/" file
    && lib.any (
      target:
      lib.any (root: graph.${file}.module == root || lib.hasPrefix "${root}." graph.${file}.module) (
        target.roots or [ target.name ]
      )
    ) pkg.config.lean_lib;
  # Share lookups across applications while keeping unrelated package configs lazy.
  owners = lib.mapAttrs (file: _: lib.findFirst (pkg: owns pkg file) null libraries) graph;
  # Choose one version of every library for a process, including diamond
  # dependencies. Two programs with identical slices reuse Nix outputs.
  plan =
    roots:
    let
      selected = workspace.selectImports graph roots;
      providers = external selected.external;
      owned = lib.groupBy (file: owners.${file}.name) (
        builtins.filter (file: owners.${file} != null) selected.files
      );
      selectedLibraries = builtins.filter (pkg: owned ? ${pkg.name}) libraries;
      libs = lib.listToAttrs (
        map (pkg: lib.nameValuePair pkg.name (recipe pkg null owned.${pkg.name})) selectedLibraries
      );
      recipe =
        pkg: target: sources:
        let
          isLibrary = target == null;
          names = lib.unique (
            lib.concatMap (
              file:
              let
                dep = owners.${file};
              in
              lib.optional (dep != null && dep.name != pkg.name) dep.name
            ) (lib.concatMap (file: graph.${file}.local) sources)
          );
          declared = map (req: req.name) (pkg.config.require or [ ]);
          undeclared = lib.subtractLists declared names;
          make =
            args:
            assert lib.assertMsg (
              !(packages ? ${pkg.path}) || undeclared == [ ]
            ) "Undeclared imports of ${toString undeclared} in ${pkg.path}/lakefile.toml";
            assert args.src == root + "/${pkg.path}";
            build {
              inherit pkg isLibrary;
              files = lib.sort builtins.lessThan sources;
              deps = map (name: libs.${name}) (lib.sort builtins.lessThan names);
              families = providers.forModules (workspace.externalImports graph sources);
            } args;
        in
        if packages ? ${pkg.path} then
          pkgs.newScope (
            {
              inherit managedBuild;
            }
            // (if isLibrary then { mkLeanLibrary = make; } else { mkLeanProgram = make; })
          ) (root + "/${pkg.path}/package.nix") { }
        else
          make { src = root + "/${pkg.path}"; };
    in
    {
      libraries = libs;
      external = providers;
      program =
        target:
        let
          pkg =
            packages.${target.srcDir} or {
              inherit (target) name;
              path = target.srcDir;
              config = {
                inherit (target) name;
                inherit (workspace.root) leanOptions;
                lean_exe = [ (removeAttrs target [ "srcDir" ]) ];
              };
            };
        in
        recipe pkg target (builtins.filter (file: owners.${file} == null) selected.files);
    };
  targetFile = target: "${target.srcDir}/${lib.replaceStrings [ "." ] [ "/" ] target.root}.lean";
  select = roots: removeAttrs (plan roots) [ "program" ];
in
{
  inherit select;
  program =
    target:
    let
      file = targetFile target;
      chosen = plan [ file ];
    in
    (chosen.program target) // { inherit (chosen) libraries external; };
}

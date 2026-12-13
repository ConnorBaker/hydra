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
  libraries = builtins.filter (pkg: lib.hasPrefix "packages/" pkg.path) workspace.packages ++ support;
  owns =
    pkg: file:
    lib.hasPrefix "${pkg.path}/" file
    && lib.any (
      target: graph.${file}.module == target.name || lib.hasPrefix "${target.name}." graph.${file}.module
    ) pkg.config.lean_lib;
  owner = file: lib.findFirst (pkg: owns pkg file) null libraries;
  files = map (item: item.key);
  closure =
    roots:
    files (
      builtins.genericClosure {
        startSet = map (key: { inherit key; }) roots;
        operator = item: map (key: { inherit key; }) graph.${item.key}.local;
      }
    );
  imports = sources: lib.unique (lib.concatMap (file: graph.${file}.external) sources);

  # Choose one version of every library for a process, including diamond
  # dependencies. Two programs with identical slices reuse Nix outputs.
  plan =
    roots:
    let
      selected = closure roots;
      providers = external (imports selected);
      owned = lib.groupBy (file: (owner file).name) (builtins.filter (file: owner file != null) selected);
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
                dep = owner file;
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
              families = providers.forModules (imports sources);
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
        recipe pkg target (builtins.filter (file: owner file == null) selected);
    };
  targetFile = target: "${target.srcDir}/${lib.replaceStrings [ "." ] [ "/" ] target.root}.lean";
  select = roots: removeAttrs (plan roots) [ "program" ];
in
select (builtins.filter (file: owner file != null) (builtins.attrNames graph))
// {
  inherit select;
  program =
    target:
    let
      file = targetFile target;
      chosen = plan [ file ];
    in
    (chosen.program target) // { inherit (chosen) libraries external; };
}

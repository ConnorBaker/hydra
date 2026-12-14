# Use Lake's path requirements as the package index. Keep the child
# configurations lazy so one service need not read its siblings' files.
{ lib }:

let
  root = builtins.fromTOML (builtins.readFile ../../lakefile.toml);
  manifest = builtins.fromJSON (builtins.readFile ../../lake-manifest.json);
  local = builtins.filter (req: req ? path) root.require;
  library = req: lib.hasPrefix "packages/" req.path;
  byName = lib.listToAttrs (map (req: lib.nameValuePair req.name req) local);
  dependencyPath =
    consumer: provider:
    let
      src = lib.splitString "/" consumer.path;
      dst = lib.splitString "/" provider.path;
      common = lib.lists.commonPrefixLength src dst;
    in
    lib.concatStringsSep "/" (map (_: "..") (lib.drop common src) ++ lib.drop common dst);
  pinned =
    dep:
    builtins.attrNames dep == [
      "git"
      "name"
      "rev"
    ]
    && builtins.any (
      pin:
      pin.type == "git"
      && (pin.name == dep.name || pin.name == "«${dep.name}»")
      && dep.git == pin.url
      && dep.rev == pin.rev
    ) manifest.packages;

  # The Linux execution boundary embeds this executable. A dependency
  # back to the boundary would make the helper depend on itself.
  helperDeps = builtins.genericClosure {
    startSet = [ { key = "hydra-managed-build"; } ];
    operator =
      node:
      map (dep: { key = dep.name; }) (
        builtins.filter (dep: dep ? path) ((read byName.${node.key}).require or [ ])
      );
  };
  read = req: builtins.fromTOML (builtins.readFile (../../. + "/${req.path}/lakefile.toml"));
  load =
    req:
    let
      child = read req;
      file = "${req.path}/lakefile.toml";
      target = if library req then "lean_lib" else "lean_exe";
      targets = child.${target};
      deps = child.require or [ ];
      valid =
        dep:
        if dep ? path then
          let
            other = byName.${dep.name};
          in
          library other
          &&
            dep == {
              inherit (other) name;
              path = dependencyPath req other;
            }
        else
          pinned dep;
    in
    req
    // {
      config =
        assert lib.assertMsg (
          removeAttrs child [
            "defaultTargets"
            "require"
            target
          ] == {
            inherit (req) name;
            inherit (root) leanOptions;
          }
          && child.defaultTargets == map (t: t.name) targets
          && (library req || child.defaultTargets == [ req.name ])
          && builtins.all (t: (t.srcDir or ".") == ".") targets
        ) "Unsupported package settings in ${file}";
        assert lib.assertMsg (
          lib.allUnique (map (dep: dep.name) deps) && builtins.all valid deps
        ) "Dependency mismatch in ${file}";
        assert lib.assertMsg (
          req.name != "hydra-managed-build"
          || builtins.all (dep: dep.key != "hydra-lib-nix-execution") helperDeps
        ) "The managed build helper cannot import its execution boundary.";
        child;
    };
  # Traverse only the caller's graph. An import outside its domain must fail.
  externalImports = graph: files: lib.unique (lib.concatMap (file: graph.${file}.external) files);
  selectImports =
    graph: roots:
    let
      nodes = map (key: {
        inherit key;
      });
      closure = builtins.genericClosure {
        startSet = nodes roots;
        operator = item: nodes graph.${item.key}.local;
      };
      files = map (item: item.key) closure;
    in
    {
      inherit files;
      external = externalImports graph files;
    };
  packages = map load local;
  services = lib.listToAttrs (
    map (
      pkg: lib.nameValuePair pkg.name ((builtins.head pkg.config.lean_exe) // { srcDir = pkg.path; })
    ) (builtins.filter (pkg: !library pkg) packages)
  );
in
assert lib.assertMsg (
  lib.allUnique (map (dep: dep.name) root.require)
  && lib.allUnique (map (dep: dep.path) local)
  && builtins.all (
    req:
    builtins.attrNames req == [
      "name"
      "path"
    ]
    && (
      if library req then
        builtins.match "packages(/[a-z0-9-]+)+" req.path != null
        && builtins.match "hydra-lib-[a-z0-9-]+" req.name != null
      else
        builtins.match "services/[a-z0-9-]+" req.path != null && req.name == "hydra-${baseNameOf req.path}"
    )
    && !lib.any (other: lib.hasPrefix "${req.path}/" other.path) local
  ) local
) "Expected a unique Lake package name and path for each library and service";
{
  inherit
    root
    byName
    packages
    services
    externalImports
    selectImports
    ;
  libraries = builtins.filter library packages;
  libraryRequirements = builtins.filter (dep: !(dep ? path) || library dep) root.require;
  graph = builtins.fromJSON (builtins.readFile ../lean-imports.json);
  programs = builtins.attrValues services;
}

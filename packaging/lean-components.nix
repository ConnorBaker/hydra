# Import closures for a set of Lake executables. Grouping by identical consumers
# ensures that every executable needs every module in each of its groups.
{
  lib,
  graph,
  base ? { },
  roles ? null,
}:
targets:
let
  root =
    target: "${target.srcDir}/${lib.replaceStrings [ "." ] [ "/" ] (target.root or target.name)}.lean";
  node = key: { inherit key; };
  closure =
    paths: edges:
    map (n: n.key) (
      builtins.genericClosure {
        startSet = map node paths;
        operator = n: map node (edges n.key);
      }
    );
  byName = lib.listToAttrs (map (target: lib.nameValuePair target.name target) targets);
  sources =
    if roles == null then
      lib.mapAttrs (_: target: graph.${root target}.local) byName
    else
      lib.mapAttrs (
        _: modules:
        builtins.filter (file: graph ? ${file}) (
          map (name: "lean/${lib.replaceStrings [ "." ] [ "/" ] name}.lean") modules
        )
      ) roles;
  libraries = lib.mapAttrs (_: paths: closure paths (path: graph.${path}.local)) sources;
  consumers = builtins.groupBy (edge: edge.path) (
    lib.concatLists (
      lib.mapAttrsToList (name: paths: map (path: { inherit path name; }) paths) libraries
    )
  );
  # Sharing across profiles must not add an unrelated source to a test.
  # A production slice is eligible only when every reader of any of its
  # modules already imports that entire slice and its prerequisite slices.
  complete =
    unit:
    lib.all (
      paths:
      !(lib.any (file: builtins.elem file paths) unit.files)
      || lib.all (file: builtins.elem file paths) (unit.files ++ unit.inputs)
    ) (builtins.attrValues libraries);
  reusable = lib.filterAttrs (_: complete) base;
  retained = builtins.listToAttrs (
    lib.concatLists (
      lib.mapAttrsToList (id: unit: map (file: lib.nameValuePair file id) unit.files) reusable
    )
  );
  owner =
    path:
    if retained ? ${path} then
      "reuse:${retained.${path}}"
    else
      builtins.toJSON (map (edge: edge.name) consumers.${path});
  groups = builtins.groupBy owner (builtins.attrNames consumers);
  imports =
    id: lib.remove id (lib.unique (map owner (lib.concatMap (path: graph.${path}.local) groups.${id})));
  describe = files: deps: {
    inherit files deps;
    inputs = lib.sort builtins.lessThan (lib.concatMap (id: groups.${id}) deps);
  };
in
{
  inherit libraries;

  groups = lib.mapAttrs (
    id: files:
    describe files (lib.tail (closure [ id ] imports))
    // {
      shared = builtins.length consumers.${builtins.head files} > 1;
      reuse = retained.${builtins.head files} or null;
    }
  ) groups;
  programs = lib.mapAttrs (
    name: target:
    describe [ (root target) ] (lib.unique (map owner libraries.${name})) // { inherit target; }
  ) byName;
}

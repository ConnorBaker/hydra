# Project the path packages into the single Lake build tree used for staging
# modules between derivations. Keep the root lock and rebase each target once.
{ lib }:

let
  root = builtins.fromTOML (builtins.readFile ../lakefile.toml);
  manifest = builtins.fromJSON (builtins.readFile ../lake-manifest.json);
  pinned =
    dep:
    builtins.any (
      pin:
      pin.type == "git"
      && (pin.name == dep.name || pin.name == "«${dep.name}»")
      && dep.git == pin.url
      && dep.rev == pin.rev
      &&
        builtins.attrNames dep == [
          "git"
          "name"
          "rev"
        ]
    ) manifest.packages;
  load =
    req:
    let
      file = "${req.path}/lakefile.toml";
      child = builtins.fromTOML (builtins.readFile (../. + "/${file}"));
      core = req.path == "lean";
      local = builtins.filter (dep: dep ? path) (child.require or [ ]);
      target = if core then "lean_lib" else "lean_exe";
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
        ) "Unsupported package settings in ${file}";
        assert lib.assertMsg (
          local == lib.optional (!core) {
            name = "hydra-core";
            path = "../../lean";
          }
          && builtins.all (dep: dep ? path || pinned dep) (child.require or [ ])
        ) "Dependency mismatch in ${file}";
        child;
    };
  packages = map load (builtins.filter (req: req ? path) root.require);
  core = lib.findSingle (
    p: p.path == "lean"
  ) (throw "Missing hydra-core") (throw "Duplicate hydra-core") packages;
  rebase =
    pkg: target:
    assert lib.assertMsg (
      (target.srcDir or ".") == "."
    ) "Expected targets in the package root of ${pkg.path}";
    target // { srcDir = pkg.path; };
  # Key by the root requirement, so selecting one program need not read its siblings.
  services = lib.listToAttrs (
    map (
      pkg:
      lib.nameValuePair pkg.name (
        assert lib.assertMsg (
          lib.hasPrefix "services/" pkg.path && map (exe: exe.name) pkg.config.lean_exe == [ pkg.name ]
        ) "Expected one executable named ${pkg.name} in ${pkg.path}";
        rebase pkg (builtins.head pkg.config.lean_exe)
      )
    ) (builtins.filter (pkg: pkg.path != "lean") packages)
  );
  programs = builtins.attrValues services;
in
{
  inherit
    root
    packages
    services
    programs
    ;
  config = root // {
    inherit (core.config) defaultTargets;
    require = builtins.filter (req: !(req ? path)) root.require;
    lean_lib = map (rebase core) core.config.lean_lib ++ root.lean_lib;
    lean_exe = root.lean_exe ++ programs;
  };
}

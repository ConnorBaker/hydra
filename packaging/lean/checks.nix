{
  pkgs,
  leanToolchain,
  workspace,
  interface,
}:

let
  inherit (pkgs.lib) fileset;
  leanSources = fileset.fileFilter (file: file.hasExt "lean");
  packageSources = fileset.fileFilter (file: file.name == "lakefile.toml" || file.hasExt "lean");
  sources = fileset.toSource {
    root = ../../.;
    fileset = fileset.unions [
      ../../lakefile.toml
      (packageSources ../../packages)
      (packageSources ../../services)
      (leanSources ../../lean-tests)
      (leanSources ../../nixos-tests)
      (leanSources ../../examples/headless)
      (leanSources ../../docs/manual)
      ../../HydraDocsMain.lean
    ];
  };
in
{
  lean-imports =
    # Normal builds check only packages they use. Check every package's pins here.
    assert builtins.deepSeq workspace.packages true;
    pkgs.runCommand "check-hydra-lean-imports" { } ''
      ${leanToolchain}/bin/lean -DwarningAsError=true --run ${../LeanImports.lean} ${sources} > "$out"
      if ! ${pkgs.diffutils}/bin/diff -u ${../lean-imports.json} "$out"; then
        echo 'Regenerate the Lean import graph from the repository root:' >&2
        echo 'lean --run packaging/LeanImports.lean --update-imports' >&2
        exit 1
      fi
    '';

  hydra-lean-interface-client =
    pkgs.runCommand "check-hydra-lean-interface-client" { allowedReferences = [ ]; }
      ''
        cd "$TMPDIR"
        unset LEAN_SRC_PATH
        export LEAN_PATH="${interface}/lib/lean"
        cp ${../InterfaceClient.lean} InterfaceClient.lean
        ${interface.leanToolchain}/bin/lean -DwarningAsError=true -o InterfaceClient.olean --run InterfaceClient.lean
        test -s InterfaceClient.olean
        touch "$out"
      '';
}

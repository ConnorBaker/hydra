{
  greeting = derivation {
    name = "hydra-local-greeting";
    system = "builtin";
    builder = "builtin:buildenv";
    # One active entry with priority 5 and a single output directory.
    derivations = [
      "true"
      5
      1
      ./files
    ];
    manifest = builtins.toFile "manifest.nix" "[]";
    allowSubstitutes = false;
  };
}

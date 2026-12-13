let
  package =
    name: input:
    derivation {
      inherit name;
      system = "builtin";
      builder = "builtin:buildenv";
      # One active entry with priority 5 and a single output directory.
      derivations = [
        "true"
        5
        1
        input
      ];
      manifest = builtins.toFile "manifest.nix" "[]";
      allowSubstitutes = false;
    };
  contents = package "hydra-local-greeting-files" ./files;
in
{
  greeting = package "hydra-local-greeting" contents;
}

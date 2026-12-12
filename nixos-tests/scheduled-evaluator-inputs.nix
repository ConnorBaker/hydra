# These buildable snapshots are separate from the evaluation timing inputs.
# The two guests share the source files and Bash, then instantiate locally.
{ pkgs }:

let
  snapshot =
    revision:
    pkgs.writeText "scheduled-evaluator-${revision}.nix" ''
      let
        make = name: outputs: script: derivation {
          inherit name outputs;
          system = "${pkgs.stdenv.hostPlatform.system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          allowSubstitutes = false;
          args = [ "-e" "-c" script ];
        };
      in {
        "early.job" = make "scheduled-early-${revision}" [ "out" "dev" ]
          "echo out > \"$out\"; echo ${revision} > \"$dev\"";
        early = {
          recurseForDerivations = true;
          job = make "scheduled-sibling" [ "out" ] "echo stable > \"$out\"";
        };
      }
    '';
in
{
  one = snapshot "one";
  two = snapshot "two";
}

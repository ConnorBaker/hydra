# These buildable snapshots are separate from the evaluation timing inputs.
# The two guests share the source files and Bash, then instantiate locally.
{
  pkgs,
  gateDirectory ? null,
}:

let
  snapshot =
    revision:
    let
      # Each import waits independently. Either job may be reported first.
      gate =
        label:
        pkgs.lib.optionalString (
          gateDirectory != null
        ) ''assert import ${gateDirectory}/${revision}/${label}.nix == "release"; '';
      sibling =
        if gateDirectory == null then
          ''make "scheduled-sibling" [ "out" ] "echo stable > \"$out\""''
        else
          ''make "scheduled-sibling-${revision}" [ "out" "dev" ] "echo out > \"$out\"; echo sibling-${revision} > \"$dev\""'';
    in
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
        "early.job" = ${gate "one"}make "scheduled-early-${revision}" [ "out" "dev" ]
          "echo out > \"$out\"; echo ${revision} > \"$dev\"";
        early = {
          recurseForDerivations = true;
          job = ${gate "two"}${sibling};
        };
      }
    '';
in
{
  one = snapshot "one";
  two = snapshot "two";
}

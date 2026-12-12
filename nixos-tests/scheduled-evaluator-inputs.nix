# These buildable snapshots are separate from the evaluation timing inputs.
# The two guests share the source files and Bash, then instantiate locally.
{
  pkgs,
  gateDirectory ? null,
  # The paired remote worker must import a fresh file for each derivation.
  coldInput ? false,
}:

assert !coldInput || gateDirectory != null;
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
      prerequisite = pkgs.lib.optionalString coldInput ''
        shared = derivation {
          name = "scheduled-common-${revision}";
          system = "${pkgs.stdenv.hostPlatform.system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          allowSubstitutes = false;
          args = [ "-e" "-c" "echo built \"$name\" >&2; echo \"$name\" > \"$out\"" ];
        };
      '';
      # Exercise both structured names as floating jobs, without relying
      # on evaluation order to select the first report.
      floating = if revision == "one" then "scheduled-sibling-one" else "scheduled-early-two";
      command =
        if coldInput then
          ''
            inherit shared;
            __contentAddressed = name == "${floating}";
            input = builtins.toFile "hydra-scheduled-input" (name + "\n");
            args = [ "-e" "-c" (
              "IFS= read -r common < \"$shared\"; test \"$common\" = scheduled-common-${revision}; "
              + "IFS= read -r value < \"$input\"; test \"$value\" = \"$name\"; echo built \"$value\" >&2; "
              + script + "; echo \"$input\" >> \"$dev\"; echo \"$shared\" >> \"$dev\""
            ) ];
          ''
        else
          ''args = [ "-e" "-c" script ];'';
      sibling =
        if gateDirectory == null then
          ''make "scheduled-sibling" [ "out" ] "echo stable > \"$out\""''
        else
          ''make "scheduled-sibling-${revision}" [ "out" "dev" ] "echo out > \"$out\"; echo sibling-${revision} > \"$dev\""'';
    in
    pkgs.writeText "scheduled-evaluator-${revision}.nix" ''
      let
        ${prerequisite}make = name: outputs: script: derivation {
          inherit name outputs;
          system = "${pkgs.stdenv.hostPlatform.system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          allowSubstitutes = false;
          ${command}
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

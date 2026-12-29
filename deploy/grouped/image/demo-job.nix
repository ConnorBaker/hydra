{ pkgs }:
lane:
pkgs.writeText "hydra-fleet-${lane}.nix" ''
  let
    bash = builtins.storePath "${pkgs.bash}";
    tools = builtins.storePath "${pkgs.coreutils}";
  in {
    ci.job = derivation {
      name = "hydra-fleet-${lane}";
      system = "${pkgs.stdenv.hostPlatform.system}";
      builder = bash + "/bin/bash";
      allowSubstitutes = false;
      args = [ "-ec" "\"$1/bin/sleep\" 75; printf '%s\\n' ${lane} > \"$out\"" "--" tools ];
    };
  }
''

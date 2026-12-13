{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Collect Nix build phase observations";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellScriptBin,
      systemd,
    }:

    writeShellScriptBin "hydra-phase-collect" ''
      export HYDRA_TELEMETRY_SYSTEMCTL=${systemd}/bin/systemctl
      exec ${lib.getExe program} "$@"
    '';
}

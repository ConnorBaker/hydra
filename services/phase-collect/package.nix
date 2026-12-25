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
      writeShellApplication,
      systemd,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-phase-collect";
      inherit program;
      inheritPath = true;
      runtimeEnv.HYDRA_TELEMETRY_SYSTEMCTL = "${systemd}/bin/systemctl";
    };
}

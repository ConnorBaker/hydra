{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Forecast resource use from build phase observations";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      sqlite,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-phase-forecast";
      inherit program;
      inheritPath = true;
      runtimeEnv.HYDRA_SCHEDULER_SQLITE = "${sqlite.bin}/bin/sqlite3";
    };
}

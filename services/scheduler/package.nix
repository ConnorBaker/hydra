{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Coordinate Hydra queues, placement and execution";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      sqlite,
      gzip,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-scheduler";
      inherit program;
      inheritPath = true;
      runtimeInputs = [ gzip ];
      runtimeEnv.HYDRA_SCHEDULER_SQLITE = "${sqlite.bin}/bin/sqlite3";
    };
}

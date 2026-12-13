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
      writeShellScriptBin,
      sqlite,
    }:

    writeShellScriptBin "hydra-scheduler" ''
      export HYDRA_SCHEDULER_SQLITE=${sqlite.bin}/bin/sqlite3
      exec ${lib.getExe program} "$@"
    '';
}

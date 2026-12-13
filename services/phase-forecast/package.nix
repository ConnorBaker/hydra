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
      writeShellScriptBin,
      sqlite,
    }:

    writeShellScriptBin "hydra-phase-forecast" ''
      export HYDRA_SCHEDULER_SQLITE=${sqlite.bin}/bin/sqlite3
      exec ${lib.getExe program} "$@"
    '';
}

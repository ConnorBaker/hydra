{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Submit approved realizations to a named Hydra queue over gRPC";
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

    writeShellScriptBin "hydra-build-ingress" ''
      export HYDRA_SCHEDULER_SQLITE=${sqlite.bin}/bin/sqlite3
      exec ${lib.getExe program} "$@"
    '';
}

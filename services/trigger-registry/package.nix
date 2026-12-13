{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve the jobset trigger registry over gRPC";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      sqlite,
      postgresql_17,
    }:

    writeShellApplication {
      name = "hydra-trigger-registry";
      inheritPath = false;
      text = ''
        export HYDRA_TRIGGER_REGISTRY_SQLITE=${sqlite.bin}/bin/sqlite3
        export HYDRA_TRIGGER_REGISTRY_PSQL=${postgresql_17}/bin/psql
        exec ${lib.getExe program} "$@"
      '';
    };
}

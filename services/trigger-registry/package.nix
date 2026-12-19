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
      postgresql,
    }:

    writeShellApplication {
      name = "hydra-trigger-registry";
      inheritPath = false;
      runtimeEnv =
        lib.optionalAttrs (sqlite != null) {
          HYDRA_TRIGGER_REGISTRY_SQLITE = "${sqlite.bin}/bin/sqlite3";
        }
        // lib.optionalAttrs (postgresql != null) {
          HYDRA_TRIGGER_REGISTRY_PSQL = "${postgresql}/bin/psql";
        };
      text = ''
        exec ${lib.getExe program} "$@"
      '';
    };
}

{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Scale a managed Kubernetes worker fleet against PostgreSQL";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      postgresql_17,
    }:

    writeShellApplication {
      name = "hydra-managed-warm-scaler-postgres";
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} ${postgresql_17}/bin/psql "$@"
      '';
    };
}

{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve managed worker admission for a protected PostgreSQL warm pool";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      postgresql_17,
      gzip,
    }:

    writeShellApplication {
      name = "hydra-managed-admission-postgres";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} ${postgresql_17}/bin/psql "$@"
      '';
    };
}

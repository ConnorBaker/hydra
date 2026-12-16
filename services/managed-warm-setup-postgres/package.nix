{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Provision one scheduled evaluator and one controlled managed worker on fresh PostgreSQL databases";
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
      name = "hydra-managed-warm-setup-postgres";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} ${postgresql_17}/bin/psql "$@"
      '';
    };
}

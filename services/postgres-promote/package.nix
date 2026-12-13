{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Promote a PostgreSQL completion authority";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      postgresql_17,
      sqlite,
    }:

    writeShellApplication {
      name = "hydra-postgres-promote";
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} \
          ${postgresql_17}/bin/psql ${sqlite.bin}/bin/sqlite3 "$@"
      '';
    };
}

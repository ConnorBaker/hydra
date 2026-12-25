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
      postgresql,
      sqlite,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-postgres-promote";
      inherit program;
      extraArgs = [
        "${postgresql}/bin/psql"
        "${sqlite.bin}/bin/sqlite3"
      ];
    };
}

{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Reconcile one scheduled evaluation and its first managed realization";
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
      name = "hydra-evaluation-reconciler-postgres";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} ${postgresql_17}/bin/psql "$@"
      '';
    };
}

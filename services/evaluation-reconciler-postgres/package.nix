{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Reconcile scheduled evaluations, visit recorded successors and transfer the first managed realization";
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

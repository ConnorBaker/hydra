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
      postgresql,
      gzip,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-evaluation-reconciler-postgres";
      inherit program;
      runtimeInputs = [ gzip ];
      extraArgs = [ "${postgresql}/bin/psql" ];
    };
}

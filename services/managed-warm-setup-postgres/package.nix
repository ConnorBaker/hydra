{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Provision one scheduled evaluator and a managed worker fleet on fresh PostgreSQL databases";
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
      name = "hydra-managed-warm-setup-postgres";
      inherit program;
      runtimeInputs = [ gzip ];
      extraArgs = [ "${postgresql}/bin/psql" ];
    };
}

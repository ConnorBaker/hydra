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
      postgresql,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-managed-warm-scaler-postgres";
      inherit program;
      extraArgs = [ "${postgresql}/bin/psql" ];
    };
}

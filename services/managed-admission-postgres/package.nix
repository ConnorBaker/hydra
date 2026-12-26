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
      postgresql,
      gzip,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-managed-admission-postgres";
      inherit program;
      runtimeInputs = [ gzip ];
      runtimeEnv = {
        HYDRA_PSQL = "${postgresql}/bin/psql";
      };
    };
}

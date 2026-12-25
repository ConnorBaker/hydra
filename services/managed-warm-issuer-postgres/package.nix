{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Issue a delivery from the original retired managed worker";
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
      nix,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-managed-warm-issuer-postgres";
      inherit program;
      runtimeInputs = [ gzip ];
      extraArgs = [
        "${postgresql}/bin/psql"
        "${nix}/bin/nix"
        "${nix}/bin/nix-store"
      ];
    };
}

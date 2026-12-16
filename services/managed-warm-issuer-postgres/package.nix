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
      postgresql_17,
      gzip,
      nix,
    }:

    writeShellApplication {
      name = "hydra-managed-warm-issuer-postgres";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} ${postgresql_17}/bin/psql ${nix}/bin/nix ${nix}/bin/nix-store "$@"
      '';
    };
}

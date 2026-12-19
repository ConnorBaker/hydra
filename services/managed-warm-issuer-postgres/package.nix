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

    writeShellApplication {
      name = "hydra-managed-warm-issuer-postgres";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        exec ${lib.getExe program} ${postgresql}/bin/psql ${nix}/bin/nix ${nix}/bin/nix-store "$@"
      '';
    };
}

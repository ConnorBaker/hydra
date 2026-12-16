{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Admit named PostgreSQL work or visit realization grants";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      postgresql_17,
      nix,
      gzip,
    }:

    writeShellApplication {
      name = "hydra-scheduler-postgres";
      # The worker can return gzip frames beyond the stored-block fallback.
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        exec ${lib.getExe program} \
          ${postgresql_17}/bin/psql ${nix}/bin/nix ${nix}/bin/nix-store "$@"
      '';
    };
}

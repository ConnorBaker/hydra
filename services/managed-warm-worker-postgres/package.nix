{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve one managed warm worker against a protected PostgreSQL pool";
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
      systemd,
      gzip,
      detachedWorker,
    }:

    writeShellApplication {
      name = "hydra-managed-warm-worker-postgres";
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        unset LEAN_GRPC_ZLIB_HELPER
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        exec ${lib.getExe program} ${postgresql_17}/bin/psql ${nix}/bin/nix ${nix}/bin/nix-store \
          ${systemd}/bin/systemd-run ${lib.getExe detachedWorker} "$@"
      '';
    };
}

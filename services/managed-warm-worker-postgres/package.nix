{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve one managed warm worker against a protected PostgreSQL pool";
  };
  worker =
    {
      lib,
      writeShellApplication,
      postgresql_17,
      nix,
      gzip,
      detachedWorker,
      name,
      profile,
      manager,
    }:
    writeShellApplication {
      inherit name;
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        unset LEAN_GRPC_ZLIB_HELPER
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        exec ${lib.getExe program} ${profile} ${postgresql_17}/bin/psql ${nix}/bin/nix ${nix}/bin/nix-store \
          ${manager} ${lib.getExe detachedWorker} "$@"
      '';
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
    worker {
      inherit
        lib
        writeShellApplication
        postgresql_17
        nix
        gzip
        detachedWorker
        ;
      name = "hydra-managed-warm-worker-postgres";
      profile = "";
      manager = "${systemd}/bin/systemd-run";
    };
  wrapLocal =
    {
      lib,
      writeShellApplication,
      postgresql_17,
      nix,
      processManager,
      gzip,
      detachedWorker,
    }:
    worker {
      inherit
        lib
        writeShellApplication
        postgresql_17
        nix
        gzip
        detachedWorker
        ;
      name = "hydra-managed-warm-worker-postgres-local";
      profile = "--scoped";
      manager = lib.getExe processManager;
    };
}

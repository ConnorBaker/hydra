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
      postgresql,
      nix,
      gzip,
      detachedWorker,
      name,
      profile,
      manager,
      leanGrpcZlibHelper,
    }:
    writeShellApplication {
      inherit name;
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        ${
          if leanGrpcZlibHelper == null then
            "unset LEAN_GRPC_ZLIB_HELPER"
          else
            "export LEAN_GRPC_ZLIB_HELPER=${lib.getExe leanGrpcZlibHelper}"
        }
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        exec ${lib.getExe program} ${profile} ${postgresql}/bin/psql ${nix}/bin/nix ${nix}/bin/nix-store \
          ${manager} ${lib.getExe detachedWorker} "$@"
      '';
    };
  scoped =
    name: profile:
    {
      lib,
      writeShellApplication,
      callPackage,
      postgresql,
      nix,
      processManager,
      gzip,
      detachedWorker,
      leanGrpcZlibHelper ? callPackage ../../packaging/lean/zlib-helper.nix { },
    }:
    worker {
      inherit
        lib
        writeShellApplication
        postgresql
        nix
        gzip
        detachedWorker
        name
        profile
        leanGrpcZlibHelper
        ;
      manager = lib.getExe processManager;
    };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      callPackage,
      postgresql,
      nix,
      systemd,
      gzip,
      detachedWorker,
      leanGrpcZlibHelper ? callPackage ../../packaging/lean/zlib-helper.nix { },
    }:
    worker {
      inherit
        lib
        writeShellApplication
        postgresql
        nix
        gzip
        detachedWorker
        leanGrpcZlibHelper
        ;
      name = "hydra-managed-warm-worker-postgres";
      profile = "";
      manager = "${systemd}/bin/systemd-run";
    };
  wrapLocal = scoped "hydra-managed-warm-worker-postgres-local" "--scoped";
  wrapPod = scoped "hydra-managed-warm-worker-postgres-pod" "--pod";
}

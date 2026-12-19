{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve realization and execution observations over gRPC";
  };
in
program
// {
  wrap =
    {
      lib,
      stdenv,
      writeShellApplication,
      callPackage,
      nix,
      sqlite,
      postgresql,
      systemd,
      cacert,
      gzip,
      nixTools ? nix,
      leanGrpcZlibHelper ? callPackage ../../packaging/lean/zlib-helper.nix { },
    }:

    writeShellApplication rec {
      name = "hydra-realization-worker";
      runtimeEnv = {
        HYDRA_CLI_NAME = name;
        HYDRA_WORKER_EXECUTOR = "${builtins.placeholder "out"}/bin/${name}";
      };
      runtimeInputs = [ gzip ];
      inheritPath = false;
      text = ''
        ${
          if leanGrpcZlibHelper == null then
            "unset LEAN_GRPC_ZLIB_HELPER"
          else
            "export LEAN_GRPC_ZLIB_HELPER=${lib.getExe leanGrpcZlibHelper}"
        }
        export HYDRA_WORKER_NIX=${nixTools}/bin/nix
        export HYDRA_WORKER_NIX_STORE=${nixTools}/bin/nix-store
        export HYDRA_WORKER_LOCAL_NIX=${nix}/bin/nix
        export HYDRA_WORKER_LOCAL_NIX_STORE=${nix}/bin/nix-store
        ${lib.optionalString stdenv.hostPlatform.isLinux ''
          export HYDRA_WORKER_SYSTEMD_RUN=${systemd}/bin/systemd-run
        ''}
        export HYDRA_WORKER_SQLITE=${sqlite}/bin/sqlite3
        export HYDRA_WORKER_PSQL=${postgresql}/bin/psql
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${cacert}/etc/ssl/certs/ca-bundle.crt}"
        exec ${lib.getExe program} "$@"
      '';
    };

  image =
    {
      pkgs,
      hydra-managed-build,
      leanGrpcZlibHelper ? pkgs.callPackage ../../packaging/lean/zlib-helper.nix { },
    }:

    let
      # The named authority runs separately. The direct worker never invokes
      # the managed build helper. Strip direct references from the executable.
      worker =
        pkgs.runCommand "hydra-direct-worker"
          {
            nativeBuildInputs = [ pkgs.removeReferencesTo ];
            disallowedReferences = [
              program
              hydra-managed-build
            ];
          }
          ''
            install -Dm755 ${pkgs.lib.getExe program} "$out/bin/hydra-realization-worker"
            remove-references-to -t ${hydra-managed-build} "$out/bin/hydra-realization-worker"
            ln -s ${pkgs.nix}/bin/nix "$out/bin/nix"
            ln -s ${pkgs.nix}/bin/nix-store "$out/bin/nix-store"
          '';
    in
    pkgs.dockerTools.buildLayeredImage {
      name = "hydra-realization-worker";
      contents = [
        pkgs.dockerTools.fakeNss
        pkgs.gzip
        worker
      ];
      config = {
        Entrypoint = [ "/bin/hydra-realization-worker" ];
        Env = [
          "HYDRA_CLI_NAME=hydra-realization-worker"
          "PATH=${pkgs.gzip}/bin"
          "HYDRA_WORKER_NIX=/bin/nix"
          "HYDRA_WORKER_NIX_STORE=/bin/nix-store"
          "NIX_REMOTE=daemon?real=/host/nix/store"
          "NIX_SSL_CERT_FILE=${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
          "NIX_CONFIG=experimental-features = nix-command flakes"
        ]
        ++ pkgs.lib.optional (
          leanGrpcZlibHelper != null
        ) "LEAN_GRPC_ZLIB_HELPER=${pkgs.lib.getExe leanGrpcZlibHelper}";
      };
    };
}

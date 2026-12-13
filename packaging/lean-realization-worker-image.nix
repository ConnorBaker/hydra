{
  pkgs,
  leanRuntime,
}:

let
  inherit (leanRuntime.components) hydra-worker hydra-managed-build;
  # The named authority runs separately. The direct worker never invokes
  # the managed build helper whose path is embedded in the host binary.
  worker =
    pkgs.runCommand "hydra-direct-worker"
      {
        nativeBuildInputs = [ pkgs.removeReferencesTo ];
        disallowedReferences = [
          hydra-worker
          hydra-managed-build
        ];
      }
      ''
        install -Dm755 ${pkgs.lib.getExe hydra-worker} "$out/bin/hydra-realization-worker"
        remove-references-to -t ${hydra-managed-build} "$out/bin/hydra-realization-worker"
        ln -s ${pkgs.nix}/bin/nix "$out/bin/nix"
        ln -s ${pkgs.nix}/bin/nix-store "$out/bin/nix-store"
      '';
in
pkgs.dockerTools.buildLayeredImage {
  name = "hydra-realization-worker";
  contents = [
    pkgs.dockerTools.fakeNss
    worker
  ];
  config = {
    Entrypoint = [ "/bin/hydra-realization-worker" ];
    Env = [
      "HYDRA_WORKER_NIX=/bin/nix"
      "HYDRA_WORKER_NIX_STORE=/bin/nix-store"
      "NIX_REMOTE=daemon?real=/host/nix/store"
      "NIX_SSL_CERT_FILE=${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt"
      "NIX_CONFIG=experimental-features = nix-command flakes"
    ];
  };
}

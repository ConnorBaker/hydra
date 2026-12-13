{
  lib,
  stdenv,
  writeShellApplication,
  nix,
  sqlite,
  postgresql_17,
  systemd,
  cacert,
  hydra-worker,
  nixTools ? nix,
}:

writeShellApplication {
  name = "hydra-realization-worker";
  inheritPath = false;
  text = ''
    export HYDRA_WORKER_NIX=${nixTools}/bin/nix
    export HYDRA_WORKER_NIX_STORE=${nixTools}/bin/nix-store
    export HYDRA_WORKER_LOCAL_NIX=${nix}/bin/nix
    export HYDRA_WORKER_LOCAL_NIX_STORE=${nix}/bin/nix-store
    ${lib.optionalString stdenv.hostPlatform.isLinux ''
      export HYDRA_WORKER_SYSTEMD_RUN=${systemd}/bin/systemd-run
    ''}
    export HYDRA_WORKER_SQLITE=${sqlite}/bin/sqlite3
    export HYDRA_WORKER_PSQL=${postgresql_17}/bin/psql
    export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
    export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${cacert}/etc/ssl/certs/ca-bundle.crt}"
    exec ${lib.getExe hydra-worker} "$@"
  '';
}

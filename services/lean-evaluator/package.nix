{ mkLeanProgram }:

let
  program = mkLeanProgram {
    src = ./.;
    meta.description = "Serve the Lean evaluation gateway over gRPC";
  };
in
program
// {
  wrap =
    {
      lib,
      writeShellApplication,
      stdenv,
      systemd,
      sqlite,
      postgresql_17,
      gitMinimal,
      openssh,
      cacert,
      iets,
    }:

    writeShellApplication rec {
      name = "hydra-evaluator-worker";
      runtimeEnv.HYDRA_CLI_NAME = name;
      inheritPath = false;
      runtimeInputs = [
        gitMinimal
        openssh
      ];
      text = ''
        export HYDRA_EVALUATOR_IETS=${lib.getExe iets}
        export HYDRA_EVALUATOR_PSQL=${postgresql_17}/bin/psql
        export HYDRA_EVALUATOR_SQLITE=${sqlite}/bin/sqlite3
        ${lib.optionalString stdenv.hostPlatform.isLinux ''
          export HYDRA_EVALUATOR_SYSTEMD_RUN=${systemd}/bin/systemd-run
        ''}
        export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
        export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${cacert}/etc/ssl/certs/ca-bundle.crt}"
        export IETS_NIX_FALLBACK="''${IETS_NIX_FALLBACK:-never}"
        exec ${lib.getExe program} "$@"
      '';
    };
}

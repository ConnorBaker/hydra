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
      postgresql,
      gitMinimal,
      openssh,
      cacert,
      iets,
    }:

    import ../../packaging/lean/service-wrapper.nix { inherit lib writeShellApplication; } {
      name = "hydra-evaluator-worker";
      inherit program cacert;
      cliName = true;
      nixExperimentalFeatures = true;
      runtimeInputs = [
        gitMinimal
        openssh
      ];
      runtimeEnv = {
        HYDRA_EVALUATOR_IETS = lib.getExe iets;
        HYDRA_EVALUATOR_PSQL = "${postgresql}/bin/psql";
        HYDRA_EVALUATOR_SQLITE = "${sqlite}/bin/sqlite3";
      }
      // lib.optionalAttrs stdenv.hostPlatform.isLinux {
        HYDRA_EVALUATOR_SYSTEMD_RUN = "${systemd}/bin/systemd-run";
      };
      extraText = ''
        export IETS_NIX_FALLBACK="''${IETS_NIX_FALLBACK:-never}"
      '';
    };
}

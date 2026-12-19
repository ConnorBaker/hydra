{
  pkgs,
  leanRuntime,
  iets,
  nix-eval-jobs,
}:

let
  # Each immutable input is closed over literals. No clock, fetches, ambient
  # search path, imports, or import from derivation enter this comparison.
  snapshot =
    revision:
    pkgs.writeText "jobs-${revision}.nix" ''
      let
        make = name: attrs: derivation ({
          inherit name;
          system = "x86_64-linux";
          builder = "/bin/sh";
        } // attrs);
        common = make "prerequisite" {};
      in {
        inherit common;
        "early.job" = make "early-${revision}" {
          inherit common;
          outputs = [ "out" "dev" ];
        };
        early = { recurseForDerivations = true; job = make "sibling" { inherit common; }; };
        floating = make "floating" {
          __contentAddressed = true;
          outputHashMode = "recursive";
          outputHashAlgo = "sha256";
        };
        broken = throw "comparison failure";
      }
    '';
in
pkgs.runCommand "hydra-evaluator-comparison" { } ''
  export TMPDIR="$PWD/tmp"
  mkdir -p "$TMPDIR"
  export XDG_CONFIG_HOME="$TMPDIR/no-config" XDG_CACHE_HOME="$TMPDIR"
  export NIX_CONF_DIR="$TMPDIR/no-config" NIX_USER_CONF_FILES= NIX_PATH=
  export NIX_REMOTE="local?root=$TMPDIR/store"
  export NIX_CONFIG="experimental-features = ca-derivations
  allow-import-from-derivation = false
  substituters ="
  export IETS_OFFLINE=1 IETS_CACHE=false IETS_PROGRESS=false
  # Query before timing so no helper child contributes to the measured waits.
  export HYDRA_COMPARE_CLK_TCK="$(${pkgs.python3}/bin/python3 -c 'import os; print(os.sysconf("SC_CLK_TCK"))' || true)"
  # Each producer owns a separate process group. The outer timeout bounds
  # the test driver. Nix builder teardown must clean up on driver death.
  set -o pipefail
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
    ${pkgs.lib.getExe leanRuntime.interpreter} -DwarningAsError=true --run ${../control/NixEvalJobs.lean} \
      ${pkgs.lib.getExe iets} ${nix-eval-jobs}/bin/nix-eval-jobs \
      ${snapshot "one"} ${snapshot "two"} | tee "$out"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
    ${pkgs.python3}/bin/python3 -I ${../control/ReleaseComparison.py} \
    ${../../scripts/compare-releases.py} ${../../scripts/release_reports.py} \
    ${pkgs.lib.getExe iets} ${nix-eval-jobs}/bin/nix-eval-jobs \
    ${pkgs.time}/bin/time ${pkgs.coreutils}/bin/timeout
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 90s \
    ${pkgs.python3}/bin/python3 ${../control/TriggerRegistryGateway.py} ${../control/NativeWorkerGateway.py} \
    ${pkgs.lib.getExe leanRuntime.components.hydra-web-gateway} ${pkgs.lib.getExe leanRuntime.components.hydra-lean-evaluator} \
    ${pkgs.lib.getExe leanRuntime.components.hydra-trigger-registry} ${pkgs.sqlite.bin}/bin/sqlite3 \
    ${nix-eval-jobs}/bin/nix-eval-jobs ${pkgs.lib.getExe iets}
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 120s \
    ${pkgs.python3}/bin/python3 ${../control/NamedQueueCompetition.py} \
    ${../control/NamedQueueGateway.py} ${../control/NativeWorkerGateway.py} \
    ${pkgs.lib.getExe leanRuntime.components.hydra-web-gateway} ${pkgs.lib.getExe leanRuntime.components.hydra-lean-evaluator} \
    ${pkgs.lib.getExe leanRuntime.components.hydra-scheduler} ${pkgs.lib.getExe leanRuntime.components.hydra-worker} ${pkgs.sqlite.bin}/bin/sqlite3 \
    ${pkgs.lib.getExe iets} ${pkgs.nix}/bin/nix ${pkgs.nix}/bin/nix-store ${pkgs.bash}/bin/bash \
    ${pkgs.stdenv.hostPlatform.system} ${nix-eval-jobs}/bin/nix-eval-jobs "$TMPDIR"
''

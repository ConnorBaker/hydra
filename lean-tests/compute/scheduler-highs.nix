{
  pkgs,
  leanRuntime,
}:

pkgs.runCommand "hydra-scheduler-highs-test" { } ''
  export TMPDIR="$PWD/highs-tmp"
  mkdir -p "$TMPDIR"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s \
    ${pkgs.lib.getExe leanRuntime.interpreter} -DwarningAsError=true --run ${./SchedulerHighs.lean} \
      ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s \
    ${pkgs.lib.getExe leanRuntime.interpreter} -DwarningAsError=true --run ${./SchedulerPlannerResolution.lean} \
      ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout

  mkdir "$TMPDIR/queue"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${pkgs.lib.getExe leanRuntime.interpreter} -DwarningAsError=true --run ${../gateways/DurableQueue.lean} --highs \
      ${pkgs.lib.getExe leanRuntime.components.hydra-scheduler} ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/queue" \
      ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout

  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${pkgs.lib.getExe leanRuntime.interpreter} -DwarningAsError=true --run ${../gateways/Locality.lean} \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout
  touch "$out"
''

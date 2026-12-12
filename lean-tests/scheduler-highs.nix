{
  pkgs,
  leanLibrary,
}:

pkgs.runCommand "hydra-scheduler-highs-test" { } ''
  export TMPDIR="$PWD/highs-tmp"
  mkdir -p "$TMPDIR"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 30s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./SchedulerHighs.lean} \
      ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout

  mkdir "$TMPDIR/queue"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./DurableQueue.lean} --highs \
      ${leanLibrary}/bin/hydra-scheduler ${pkgs.sqlite.bin}/bin/sqlite3 "$TMPDIR/queue" \
      ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout

  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./Locality.lean} \
      ${pkgs.sqlite.bin}/bin/sqlite3 ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout
  touch "$out"
''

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
  touch "$out"
''

{ pkgs, leanLibrary }:

pkgs.runCommand "hydra-lean-laws" { } ''
  export TMPDIR="$PWD/lean-tmp"
  mkdir -p "$TMPDIR"
  echo "Checking Lean denotation, reconciliation, and placement"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --stdin < ${./denotation.lean}
  echo "Checking the model-backed realization handoff"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./RealizationHandoff.lean}
  echo "Checking model-backed report materialization"
  ${pkgs.coreutils}/bin/timeout --kill-after=5s 60s \
    ${leanLibrary}/bin/hydra-lean -DwarningAsError=true --run ${./ReportMaterialization.lean}
  touch "$out"
''

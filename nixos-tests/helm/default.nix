{
  runCommand,
  kubernetes-helm,
  python3,
  fleetHelm,
}:

let
  chart = fleetHelm + "/hydra";
  verifier = fleetHelm + "/verify-workers.py";
  fixture = import ./fixture.nix;
in
runCommand "hydra-helm-chart"
  {
    outputs = [
      "out"
      "chart"
    ];
    meta.outputsToInstall = [ "out" ];
    nativeBuildInputs = [
      kubernetes-helm
      (python3.withPackages (ps: [ ps.pyyaml ]))
    ];
  }
  ''
    export HOME="$TMPDIR" SOURCE_DATE_EPOCH=1
    test ! -e ${fixture}/README.md
    python3 ${./check.py} --verify-workers ${verifier} ${chart} "$out" --fixture ${fixture} --archive "$chart"
  ''

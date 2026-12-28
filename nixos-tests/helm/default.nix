{
  runCommand,
  kubernetes-helm,
  python3,
}:

let
  chart = ../../deploy/helm/hydra;
  fixture = import ./fixture.nix;
in
runCommand "hydra-helm-chart"
  {
    nativeBuildInputs = [
      kubernetes-helm
      (python3.withPackages (ps: [ ps.pyyaml ]))
    ];
  }
  ''
    export HOME="$TMPDIR"
    test ! -e ${fixture}/README.md
    python3 ${./check.py} --verify-workers ${../../deploy/helm/verify-workers.py} ${chart} "$out" --fixture ${fixture}
  ''

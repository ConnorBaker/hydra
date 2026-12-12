{
  runCommand,
  kubernetes-helm,
  python3,
}:

runCommand "hydra-helm-chart"
  {
    nativeBuildInputs = [
      kubernetes-helm
      (python3.withPackages (ps: [ ps.pyyaml ]))
    ];
  }
  ''
    export HOME="$TMPDIR"
    python3 ${./check.py} ${../../deploy/helm/hydra}
    touch "$out"
  ''

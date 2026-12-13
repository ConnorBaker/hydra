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
    python3 ${./check.py} ${chart} "$out"
    test ! -e ${fixture}/README.md
    for role in backend web workers; do
      helm template "hydra-$role" ${fixture} --namespace hydra -f "${chart}/examples/$role.yaml" \
        | diff "$out/$role.yaml" -
    done
  ''

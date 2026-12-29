{ pkgs, chart }:

pkgs.runCommand "hydra-grouped-helm-chart"
  {
    nativeBuildInputs = [
      pkgs.kubernetes-helm
      (pkgs.python3.withPackages (ps: [ ps.pyyaml ]))
    ];
  }
  ''
    export HOME="$TMPDIR" KUBECONFIG=/dev/null GOMAXPROCS=1
    python3 -B ${./grouped.py} ${chart}
    touch "$out"
  ''

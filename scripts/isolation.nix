let
  # Use one set of locked inputs and hold revision metadata fixed. Only the source tree changes.
  root = builtins.toPath (builtins.getEnv "CASES");
  inputs = (builtins.getFlake ("path:" + toString root + "/base")).inputs;
  system = "x86_64-linux";
  packages = [
    "hydra-scheduler-highs"
    "hydra-local"
    "hydra-local-web"
    "hydra-web"
    "hydra-web-grpc-store"
    "hydra-evaluator-worker"
    "hydra-realization-worker"
    "hydra-realization-worker-grpc-store"
    "hydra-postgres-promote"
    "hydra-trigger-registry"
    "hydra-init-two-hosts"
    "hydra-headless-example"
    "hydra-cpu-arbitration"
    "hydra-server"
    "hydra-gateway-server"
    "hydra-perl"
    "hydra-design-manual"
    "hydra-ws"
    "hydra-builder"
    "hydra-evaluator"
    "hydra-ad-hoc"
    "hydra-queue-runner"
  ];
  probe =
    name: _:
    let
      path = root + "/${name}";
      self = (import (path + "/flake.nix")).outputs (inputs // { inherit self; }) // {
        outPath = path;
      };
      pkgs = self.packages.${system};
      rt = pkgs.hydra-lean-runtime;
      components = rt.components;
      raw = builtins.mapAttrs (
        name: p:
        assert
          p.meta.outputsToInstall == [ "out" ] && p.outPath == p.out.outPath && p.meta.mainProgram == name;
        p.drvPath
      ) components;
      outputs = builtins.mapAttrs (_: p: p.outPath) components;
      wrapped = builtins.listToAttrs (
        map (name: {
          inherit name;
          value = pkgs.${name}.drvPath;
        }) packages
      );
      apps = builtins.mapAttrs (_: a: a.program) self.apps.${system};
    in
    {
      inherit
        raw
        outputs
        wrapped
        apps
        ;
    };
in
builtins.mapAttrs probe (builtins.readDir root)

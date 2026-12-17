{
  system,
  nixpkgs,
  leanRuntime,
  detachedWorker,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  pod = import ./kubernetes/managed-warm-stock-pod.nix {
    inherit pkgs leanRuntime detachedWorker;
  };
  inherit (pod)
    contents
    gate
    image
    job
    stage
    worker
    workerImage
    ;
  scaler = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-scaler-postgres.wrap { };
  scheduler = pkgs.callPackage leanRuntime.programs.hydra-scheduler-postgres.wrap { };
  lean = leanRuntime.interpreterFor [ "nixos-tests/KubernetesWarmPostgresExecution.lean" ];
  profile = pkgs.writeText "warm-pod-fixture-service.conf" ''
    [fleet]
    host=/run/postgresql
    dbname=fleet
    user=fleet
  '';
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube1" ];
    images = [ workerImage ];
    imageRefs = [ image ];
    imageImportSeconds = 360;
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-warm-postgres-execution";
  nodes.kube1 = {
    imports = [ cluster.nodes.kube1 ];
    virtualisation = {
      diskSize = lib.mkForce 12288;
      writableStore = true;
      additionalPaths = [
        job
        pkgs.bash
        pkgs.coreutils
      ];
    };
    networking.firewall.allowedTCPPorts = [ 5432 ];
    services.postgresql = {
      enable = true;
      package = pg;
      enableTCPIP = true;
      ensureDatabases = [ "fleet" ];
      ensureUsers = [
        {
          name = "fleet";
          ensureDBOwnership = true;
        }
      ];
      authentication = lib.mkForce ''
        local fleet fleet trust
        local all all peer
        host fleet fleet 10.42.0.0/16 trust
      '';
    };
  };

  testScript =
    { nodes, ... }:
    let
      tools = {
        inherit
          image
          profile
          contents
          system
          job
          ;
        stage = lib.getExe stage;
        gate = lib.getExe gate;
        database = nodes.kube1.networking.primaryIPAddress;
        worker = lib.getExe worker;
        scaler = lib.getExe scaler;
        scheduler = lib.getExe scheduler;
        pg = "${pg}/bin";
        nix = "${pkgs.nix}/bin";
        k3s = "${nodes.kube1.services.k3s.package}/bin/k3s";
        fixture = [
          (lib.getExe lean)
          "-DwarningAsError=true"
          "--run"
          "${./KubernetesWarmPostgresExecution.lean}"
          "${pg}/bin/psql"
          profile
        ];
      };
    in
    cluster.setup
    + ''
      import json
      import shlex
      from time import monotonic

      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + builtins.readFile ./kubernetes-warm-postgres-execution.py;
}

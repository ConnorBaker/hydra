{
  system,
  nixpkgs,
  leanRuntime,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  scaler = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-scaler-postgres.wrap { };
  scheduler = pkgs.callPackage leanRuntime.programs.hydra-scheduler-postgres.wrap { };
  bootstrap = leanRuntime.interpreterFor [ "nixos-tests/KubernetesWarmPostgresScaler.lean" ];
  routeLean = leanRuntime.interpreterFor [ "nixos-tests/KubernetesWarmPostgresRoute.lean" ];
  responder = pkgs.writeShellScriptBin "hydra-scaler-fixture-route" ''
    exec ${lib.getExe routeLean} -DwarningAsError=true --run ${./KubernetesWarmPostgresRoute.lean} "$@"
  '';
  workerImage = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-warm-scaler-route";
    tag = "fixture";
    contents = [ pkgs.busybox ];
  };
  image = "docker.io/library/${workerImage.imageName}:${workerImage.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube1" ];
    images = [ workerImage ];
    imageRefs = [ image ];
  };
  postgres = {
    networking.firewall.allowedTCPPorts = [ 5432 ];
    services.postgresql = {
      enable = true;
      package = pg;
      enableTCPIP = true;
      settings.wal_level = "replica";
      authentication = lib.mkForce ''
        local all all peer
        host fleet fleet samenet trust
        host replication fleet_replication samenet trust
      '';
    };
  };
  profile = pkgs.writeText "hydra-scaler-promotion.conf" ''
    [fleet]
    host=replica,kube1
    dbname=fleet
    user=fleet
    connect_timeout=2
    target_session_attrs=read-write
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-warm-postgres-scaler";
  nodes = {
    kube1 = {
      imports = [
        cluster.nodes.kube1
        postgres
      ];
      # The route-only Pod runs the pinned tool from the VM's read-only store.
      # Keep the Lean compiler and test dependencies out of its image layers.
      virtualisation.additionalPaths = [ responder ];
      # Refuse a supervised restart even after the original host boots again.
      systemd.services.postgresql.unitConfig.ConditionPathExists = "!/var/lib/fleet-writer-fenced";
      services.postgresql = {
        ensureDatabases = [ "fleet" ];
        ensureUsers = [
          {
            name = "fleet";
            ensureDBOwnership = true;
          }
        ];
        initialScript = pkgs.writeText "scaler-replication-role.sql" ''
          CREATE ROLE fleet_replication WITH REPLICATION LOGIN;
        '';
      };
    };
    replica = {
      imports = [ postgres ];
      virtualisation.memorySize = 1024;
      services.postgresql.settings.recovery_target_timeline = "current";
      systemd.targets.postgresql.wantedBy = lib.mkForce [ ];
    };
  };

  testScript =
    { nodes, ... }:
    let
      tools = {
        inherit image profile;
        responder = lib.getExe responder;
        scaler = lib.getExe scaler;
        scheduler = lib.getExe scheduler;
        pg = "${pg}/bin";
        runuser = "${pkgs.util-linux}/bin/runuser";
        k3s = "${nodes.kube1.services.k3s.package}/bin/k3s";
        dataDir = nodes.replica.services.postgresql.dataDir;
        bootstrap = [
          (lib.getExe bootstrap)
          "-DwarningAsError=true"
          "--run"
          "${./KubernetesWarmPostgresScaler.lean}"
          "${pg}/bin/psql"
          profile
        ];
      };
    in
    cluster.setup
    + ''
      import json
      import re
      import shlex
      from time import monotonic

      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + builtins.readFile ./kubernetes-warm-postgres-scaler.py;
}

{
  system,
  nixpkgs,
  leanRuntime,
  detachedWorker,
  evaluator,
  iets,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  state = "/run/hydra-warm-jobset";
  evaluatorPort = 20060;
  plannerPort = 20080;
  gatewayPort = 18080;
  command = name: lib.getExe (pkgs.callPackage leanRuntime.programs.${name}.wrap { });
  programs = {
    gateway = lib.getExe leanRuntime.programs.hydra-web-gateway;
    evaluator = lib.getExe evaluator;
    setup = command "hydra-managed-warm-setup-postgres";
    scaler = command "hydra-managed-warm-scaler-postgres";
    scheduler = command "hydra-scheduler-postgres";
    reconciler = command "hydra-evaluation-reconciler-postgres";
    planner = command "hydra-scheduler-highs";
  };
  pod = import ./kubernetes/managed-warm-stock-pod.nix {
    inherit pkgs leanRuntime detachedWorker;
  };
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube1" ];
    images = [ pod.workerImage ];
    imageRefs = [ pod.image ];
    imageImportSeconds = 360;
  };
  databases = [
    "source"
    "ledger"
    "managed"
    "evaluator"
  ];
  jobs = pkgs.writeText "managed-warm-pod-jobset.nix" ''
    {
      ci.job = import ${pod.job};
      ci.waitForVerification = assert import ${state}/release.nix == "release"; { };
    }
  '';
  services = pkgs.writeText "managed-warm-jobset-service.conf" (
    lib.concatMapStrings (database: ''
      [${database}]
      host=/run/postgresql
      dbname=${database}
      user=${database}
    '') databases
    +
      lib.concatMapStrings
        (database: ''
          [${database}_ro]
          host=/run/postgresql
          dbname=${database}
          user=reader
        '')
        [
          "source"
          "ledger"
          "managed"
        ]
  );
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-warm-postgres-jobset";

  nodes.kube1 = {
    imports = [ cluster.nodes.kube1 ];
    virtualisation = {
      memorySize = lib.mkForce 5120;
      diskSize = lib.mkForce 12288;
      writableStore = true;
      additionalPaths = [
        jobs
        pkgs.bash
        pkgs.coreutils
      ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      substitute = false;
      experimental-features = [ "nix-command" ];
    };
    networking.firewall.allowedTCPPorts = [ 5432 ];
    services.postgresql = {
      enable = true;
      package = pg;
      enableTCPIP = true;
      ensureDatabases = databases;
      ensureUsers =
        map (name: {
          inherit name;
          ensureDBOwnership = true;
        }) databases
        ++ [ { name = "reader"; } ];
      authentication = lib.mkForce ''
        local all postgres peer
        local all all trust
        host managed managed 10.42.0.0/16 trust
      '';
    };
    systemd.services = {
      warm-jobset-evaluator = {
        environment.IETS_CACHE = "false";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.evaluator} --serve-postgres ${state}/evaluator.json 127.0.0.1:${toString evaluatorPort}";
        };
      };
      warm-jobset-gateway = {
        path = [ pkgs.gzip ];
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.gateway} ${state}/gateway.json ${toString gatewayPort}";
        };
      };
      warm-jobset-planner = {
        environment.TMPDIR = "${state}/planner";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${programs.planner} 127.0.0.1:${toString plannerPort}";
        };
      };
      warm-jobset-scaler.serviceConfig = {
        Type = "exec";
        ExecStart = "${programs.scaler} ${state}/scaler.json";
      };
    };
  };

  testScript =
    { nodes, ... }:
    let
      tools = programs // {
        inherit
          services
          jobs
          state
          system
          evaluatorPort
          plannerPort
          gatewayPort
          ;
        inherit (pod) image contents;
        stage = lib.getExe pod.stage;
        gate = lib.getExe pod.gate;
        database = nodes.kube1.networking.primaryIPAddress;
        k3s = "${nodes.kube1.services.k3s.package}/bin/k3s";
        runuser = "${pkgs.util-linux}/bin/runuser";
        psql = "${pg}/bin/psql";
        nix = "${pkgs.nix}/bin";
        curl = lib.getExe pkgs.curl;
        iets = lib.getExe iets;
        setupTemplate = builtins.fromJSON (builtins.readFile ../examples/managed-warm-helm/setup.json);
      };
    in
    cluster.setup
    + ''
      import json
      import shlex
      import secrets

      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + builtins.readFile ./kubernetes-warm-postgres-jobset.py;
}

{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
  iets,
  evaluator,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  gateway = leanRuntime.programs.hydra-web-gateway;
  image = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-scheduled-gateway";
    tag = "fixture";
    contents = [
      gateway
      pg
      pkgs.curl
      pkgs.socat
      pkgs.gzip
      pkgs.dockerTools.fakeNss
    ];
    config.Env = [ "PATH=/bin" ];
  };
  imageRef = "${image.imageName}:${image.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube2" ];
    agents = [ "kube1" ];
    images = [ image ];
    imageRefs = [ "docker.io/library/${imageRef}" ];
    imageImportSeconds = 360;
  };
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
    remoteProfile = "/run/hydra/pg_service.conf";
    port = 20070;
  };
  # Keep evaluation open after report zero, independently of the build.
  jobs = pkgs.writeText "managed-scheduled.nix" ''
    {
      ci.job = derivation {
        name = "hydra-managed-scheduled";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        allowSubstitutes = false;
        args = [ "-ec" "printf 'managed scheduled result\\n' > \"$out\"" ];
      };
      ci.waitForVerification = assert import /var/lib/scheduled/release.nix == "release"; { };
    }
  '';
  lean = lib.getExe (leanRuntime.interpreterFor [ "nixos-tests/KubernetesManagedWarm.lean" ]);
  wrapped = program: lib.getExe (pkgs.callPackage program.wrap { });
  common.virtualisation.diskSize = lib.mkForce 20480;
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-managed-warm-scheduled";
  nodes = {
    kube1 = {
      imports = [
        cluster.nodes.kube1
        common
        host.node
      ];
      networking.firewall.allowedTCPPorts = [ 20060 ];
      virtualisation.additionalPaths = [ jobs ];
      systemd.services.scheduled-evaluator = {
        environment.IETS_CACHE = "false";
        serviceConfig = {
          Type = "exec";
          ExecStart = "${lib.getExe evaluator} /var/lib/scheduled/evaluator.json 0.0.0.0:20060";
        };
      };
    };
    kube2 = {
      imports = [
        cluster.nodes.kube2
        common
      ];
      services.postgresql = {
        enable = true;
        package = pg;
        enableTCPIP = true;
        ensureDatabases = [
          "source"
          "ledger"
          "managed"
        ];
        ensureUsers =
          map
            (name: {
              inherit name;
              ensureDBOwnership = true;
            })
            [
              "source"
              "ledger"
              "managed"
            ];
        authentication = lib.mkForce ''
          local all all peer
          host sameuser all 0.0.0.0/0 scram-sha-256
          host source,ledger,managed web_reader 0.0.0.0/0 scram-sha-256
        '';
      };
      networking.firewall.allowedTCPPorts = [ 5432 ];
    };
  };
  testScript =
    { nodes, ... }:
    let
      endpoint = {
        name = "scheduled-builder";
        node = "kube1";
        address = nodes.kube1.networking.primaryIPAddress;
        inherit (host.settings) port;
      };
      tools = {
        inherit endpoint jobs system;
        inherit (host) prepareUnit;
        inherit (host.settings) unit directory profile;
        database = nodes.kube2.networking.primaryIPAddress;
        psql = "${pg}/bin/psql";
        runuser = "${pkgs.util-linux}/bin/runuser";
        ss = "${pkgs.iproute2}/bin/ss";
        worker = lib.getExe detachedWorker;
        scheduler = wrapped leanRuntime.programs.hydra-scheduler-postgres;
        reconciler = wrapped leanRuntime.programs.hydra-evaluation-reconciler-postgres;
        install = [
          lean
          "-DwarningAsError=true"
          "--run"
          "${./KubernetesManagedWarm.lean}"
        ];
        evaluator = lib.getExe evaluator;
        iets = lib.getExe iets;
        sqlite = lib.getExe pkgs.sqlite;
        curl = lib.getExe pkgs.curl;
        web = {
          hostname = "kube2";
          image = imageRef;
          executable = lib.getExe gateway;
          curl = lib.getExe pkgs.curl;
          socat = lib.getExe pkgs.socat;
          secret = "scheduled-gateway";
        };
      };
    in
    cluster.setup
    + import ./kubernetes/helm.nix {
      inherit pkgs;
      builders = [ endpoint ];
    }
    + ''
      import json
      import shlex
      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + builtins.readFile ./kubernetes-managed-warm-scheduled.py;
}

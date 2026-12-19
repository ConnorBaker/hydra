{
  system,
  nixpkgs,
  web,
  worker,
  evaluator,
  loss ? "writer",
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  sourceLoss = loss == "source";
  coldReplay = loss == "gateways-cold-replay";
  gatewayWriterLoss = loss == "gateways-writer" || coldReplay;
  concurrent = loss == "gateways" || gatewayWriterLoss;
  writerLoss = loss == "writer" || gatewayWriterLoss;
  scenario = {
    writer = ./kubernetes-hydra-writer-loss.py;
    evaluator = ./kubernetes-hydra-evaluator-loss.py;
    builder = ./kubernetes-hydra-builder-loss.py;
    source = ./kubernetes-hydra-source-loss.py;
  };
  # Detect a lost established connection after the database host is powered off.
  pgTimeouts = [
    "connect_timeout=5"
  ]
  ++ lib.optionals writerLoss [
    "keepalives=1"
    "keepalives_idle=3"
    "keepalives_interval=2"
    "keepalives_count=3"
    "tcp_user_timeout=10000"
  ];
  frontend = import ./kubernetes-hydra-web.nix { inherit pkgs web pgTimeouts; };
  producer = import ./kubernetes/evaluator.nix {
    inherit pkgs evaluator;
    hostname = "kube4";
  };
  builder = import ./kubernetes/managed-builder.nix {
    inherit pkgs worker;
    # The same listener must bind again after K3s has opened client sockets.
    # Keep it outside the guest's ephemeral port range.
    port = 20070;
    gateSeconds = 900;
  };
  postgres = import ./kubernetes-postgres.nix { inherit pkgs; };
  gateway = import ./kubernetes/envoy-gateway.nix { inherit pkgs; };
  port = 30082;
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    agents = [ "kube4" ];
    # Cold imports of PostgreSQL, Envoy and both Hydra images can exceed
    # three minutes per guest before the kubelet registers.
    imageImportSeconds = 360;
    images =
      postgres.images
      ++ gateway.images
      ++ [
        producer.image
        frontend.image
      ];
    imageRefs =
      postgres.imageRefs
      ++ gateway.imageRefs
      ++ [
        producer.imageRef
        "docker.io/library/${frontend.imageRef}"
      ];
    nodePorts = [ port ];
  };
  json = (pkgs.formats.json { }).generate;
  gatewayObjects = gateway.gatewayObjects {
    namespace = "hydra";
    replicas = 2;
    # The browser can enter through a node with no local Envoy replica.
    externalTrafficPolicy = "Cluster";
    listeners = [
      {
        name = "http";
        protocol = "HTTP";
        port = 80;
      }
    ];
    nodePorts = [
      {
        port = 80;
        nodePort = port;
      }
    ];
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    if coldReplay then
      "hydra-kubernetes-concurrent-gateways-cold-replay"
    else if concurrent then
      "hydra-kubernetes-concurrent-gateways" + lib.optionalString writerLoss "-writer-loss"
    else
      "hydra-kubernetes-hydra" + lib.optionalString (loss != "writer") "-${loss}-loss";
  nodes = lib.mapAttrs (name: node: {
    imports = [
      node
    ]
    ++ lib.optional (
      name == "kube4" || ((loss == "builder" || sourceLoss) && name == "kube2")
    ) producer.node
    ++ lib.optional (
      builtins.elem name [
        "kube1"
        "kube3"
      ]
      || (gatewayWriterLoss && name == "kube2")
    ) builder.node;
    virtualisation.additionalPaths = lib.optional sourceLoss pkgs.curl;
    virtualisation.diskSize = lib.mkForce 20480;
    # On same-disk restart, avoid reimporting every archive before kubelet starts.
    # Each test starts with fresh disks and keeps the same offline images.
    systemd.tmpfiles.rules = lib.optional (
      gatewayWriterLoss
      || (loss == "writer" && name != "kube4")
      || (loss == "builder" && (name == "kube1" || name == "kube3"))
      || (loss == "evaluator" && name == "kube4")
    ) "f /var/lib/rancher/k3s/agent/images/.cache.json 0600 root root -";
  }) cluster.nodes;

  testScript =
    { nodes, ... }:
    let
      # Keep the original interruption scripts stable. The cache loss test
      # submits its second lane only after the first one has settled.
      submitLane = lib.removeSuffix "\n" (builtins.readFile ./kubernetes-hydra-submit.py);
      indentLane = spaces: lib.replaceStrings [ "\n" ] [ "\n${spaces}" ] submitLane;
      submission =
        if sourceLoss then
          "def submit_lane(lane):\n    ${indentLane "    "}\n"
        else
          builtins.replaceStrings [ "pass  # @submitLane@" ] [ (indentLane "        ") ] (
            builtins.readFile ./kubernetes-hydra-submit-both.py
          );
      endpoint =
        name: node:
        builder.endpoint {
          inherit name node;
          address = nodes.${node}.networking.primaryIPAddress;
        };
      helm = import ./kubernetes/helm.nix {
        inherit pkgs;
        evaluator = producer.values;
        builders = [
          (endpoint "builder-a" "kube1")
          (endpoint "builder-b" "kube3")
        ]
        ++ lib.optional gatewayWriterLoss (endpoint "builder-c" "kube2");
      };
      settings =
        builder.settings
        // {
          inherit loss;
          gatewayPort = port;
          nodeAddresses = lib.mapAttrs (_: node: node.networking.primaryIPAddress) nodes;
          address = nodes.kube4.networking.primaryIPAddress;
          inherit (producer) cachePort;
          sqlite = lib.getExe pkgs.sqlite;
          evaluatorJournal = "${producer.state}/reports.sqlite";
          inherit (postgres) operatorManifest resources;
          profiles = [
            producer.profile
            producer.secondaryProfile
          ];
          gatewayManifest = json "hydra-gateway.json" {
            apiVersion = "v1";
            kind = "List";
            items = gatewayObjects;
          };
        }
        // lib.optionalAttrs sourceLoss {
          inherit (producer) transferState;
          cacheCurl = lib.getExe pkgs.curl;
          mirrorNode = "kube2";
        }
        // lib.optionalAttrs writerLoss {
          inherit pgTimeouts;
          bash = lib.getExe pkgs.bash;
        }
        // lib.optionalAttrs (loss == "builder") {
          grpcurl = lib.getExe pkgs.grpcurl;
          workerProto = toString (
            pkgs.writeTextDir "control.proto" (
              builtins.readFile ../packages/compute/worker/implementations/grpc/HydraWorkerRpc/Grpc/control.proto
            )
          );
        };
    in
    cluster.setup
    + lib.removePrefix "from datetime import timedelta\n" gateway.install
    + postgres.python
    + producer.testHelpers
    + lib.removePrefix "import json\nimport shlex\n" (builtins.readFile ./kubernetes/managed-builder.py)
    + helm
    + frontend.python
    + ''
      settings: dict = ${builtins.toJSON settings}
    ''
    + (
      if concurrent then
        builtins.readFile ./kubernetes-concurrent-gateways.py
      else
        builtins.readFile ./kubernetes-hydra-setup.py
        + "\n\n"
        + lib.optionalString sourceLoss (builtins.readFile ./kubernetes-hydra-mirror.py)
        +
          builtins.replaceStrings
            [ "@pgTimeouts@" "'@cacheNode@'" "# @submitLanes@\n" ]
            [
              (lib.concatStringsSep "\\n" pgTimeouts)
              (if sourceLoss then "settings.get('mirrorNode', evaluator_node)" else "evaluator_node")
              submission
            ]
            (builtins.readFile ./kubernetes-hydra.py)
        + "\n\n"
        + lib.optionalString (!sourceLoss) (builtins.readFile ./kubernetes-hydra-interrupt.py)
        + builtins.readFile scenario.${loss}
    );
}

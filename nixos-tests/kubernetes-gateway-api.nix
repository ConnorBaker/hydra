{
  system,
  nixpkgs,
  triggerRegistry,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  envoyGateway = import ./kubernetes/envoy-gateway.nix { inherit pkgs; };
  listenerPort = 50080;
  gatewayPort = 30082;
  imageRef = image: "${image.imageName}:${image.imageTag}";
  registryConfig = (pkgs.formats.json { }).generate "gateway-api-registry.json" {
    authority = "gateway-api-fixture";
    backend = "sqlite";
    executable = "${pkgs.sqlite.bin}/bin/sqlite3";
    database = "/run/hydra/registry.sqlite";
  };
  registryFiles = pkgs.runCommand "hydra-gateway-registry-files" { } ''
    mkdir -p "$out/etc/hydra"
    ln -s ${registryConfig} "$out/etc/hydra/registry.json"
  '';
  registryImage = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-gateway-api-registry";
    tag = "fixture";
    contents = [
      triggerRegistry
      pkgs.sqlite.bin
      registryFiles
    ];
  };
  route =
    methods:
    envoyGateway.route {
      kind = "GRPCRoute";
      name = "hydra";
      listener = "grpc";
      rules = [
        {
          matches = map (method: {
            method = {
              inherit method;
              service = "hydra.registry.v1.JobsetRunRegistry";
            };
          }) methods;
          backendRefs = [
            {
              name = "hydra-backend";
              port = listenerPort;
            }
          ];
        }
      ];
    };
  narrow = (pkgs.formats.json { }).generate "hydra-narrowed-route.json" (route [ "Register" ]);
  resources = (pkgs.formats.json { }).generate "hydra-gateway-objects.json" {
    apiVersion = "v1";
    kind = "List";
    items =
      envoyGateway.gatewayObjects {
        listeners = [
          {
            name = "grpc";
            protocol = "HTTP";
            port = 80;
          }
        ];
        nodePorts = [
          {
            port = 80;
            nodePort = gatewayPort;
          }
        ];
      }
      ++ [
        {
          apiVersion = "v1";
          kind = "Pod";
          metadata = {
            name = "hydra-backend";
            labels.app = "hydra-backend";
          };
          spec = {
            automountServiceAccountToken = false;
            containers = [
              {
                name = "registry";
                image = imageRef registryImage;
                imagePullPolicy = "Never";
                command = [
                  (lib.getExe triggerRegistry)
                  "/etc/hydra/registry.json"
                  "0.0.0.0:${toString listenerPort}"
                ];
                env = [
                  {
                    name = "TMPDIR";
                    value = "/run/hydra";
                  }
                  {
                    name = "LEAN_NUM_THREADS";
                    value = "2";
                  }
                ];
                volumeMounts = [
                  {
                    name = "state";
                    mountPath = "/run/hydra";
                  }
                ];
                readinessProbe = {
                  tcpSocket.port = listenerPort;
                  periodSeconds = 1;
                };
              }
            ];
            volumes = [
              {
                name = "state";
                emptyDir = { };
              }
            ];
          };
        }
        {
          apiVersion = "v1";
          kind = "Service";
          metadata.name = "hydra-backend";
          spec = {
            type = "ClusterIP";
            selector.app = "hydra-backend";
            ports = [
              {
                name = "grpc";
                port = listenerPort;
                appProtocol = "kubernetes.io/h2c";
              }
            ];
          };
        }
        (route [
          "Register"
          "Lookup"
        ])
      ];
  };
  runtime = pkgs.python3.withPackages (p: [
    p.grpcio
    p.protobuf
  ]);
  generator = pkgs.python3.withPackages (p: [ p.grpcio-tools ]);
  clientFiles = pkgs.runCommand "hydra-gateway-api-client" { nativeBuildInputs = [ generator ]; } ''
    mkdir "$out"
    cp ${../packages/registry/HydraRegistry/JobsetRunRegistry/registry.proto} registry.proto
    python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" registry.proto
    cp ${./kubernetes-gateway-api.py} "$out/fixture.py"
  '';
  client = "${runtime}/bin/python ${clientFiles}/fixture.py";
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-gateway-api";

  nodes.server = {
    virtualisation = {
      memorySize = 4096;
      cores = 2;
      diskSize = 6144;
    };
    services.k3s = {
      enable = true;
      disable = [
        "local-storage"
        "metrics-server"
        "servicelb"
        "traefik"
      ];
      images = [ pkgs.k3s.airgap-images ] ++ envoyGateway.images ++ [ registryImage ];
    };
    networking.firewall.allowedTCPPorts = [ gatewayPort ];
  };
  nodes.caller.virtualisation.memorySize = 1024;

  testScript =
    { nodes, ... }:
    envoyGateway.install
    + ''
      from shlex import quote

      start_all()
      startup = timedelta(seconds=180)
      endpoint = "${nodes.server.networking.primaryIPAddress}:${toString gatewayPort}"
      server.wait_for_unit("k3s.service", timeout=startup)
      server.wait_until_succeeds("k3s kubectl get node server", timeout=startup)
      server.succeed("k3s kubectl wait --for=condition=Ready node server --timeout=120s")
      server.wait_until_succeeds("k3s kubectl get serviceaccount default", timeout=startup)
      for image in ${
        builtins.toJSON (
          envoyGateway.imageRefs
          ++ [
            (imageRef registryImage)
            "docker.io/rancher/mirrored-pause:"
          ]
        )
      }:
          server.wait_until_succeeds(f"k3s ctr images list -q | grep -F {quote(image)}", timeout=startup)
      with subtest("Install the Envoy Gateway controller and Gateway API offline"):
          install_envoy_gateway(server)
          server.succeed("k3s kubectl apply --server-side -f ${resources}")
          server.succeed("k3s kubectl wait --for=condition=Accepted gatewayclass/envoy-fixture --timeout=120s")
          accepted = '{.status.parents[0].conditions[?(@.type=="Accepted")].status}'
          server.succeed(f"k3s kubectl wait --for=jsonpath='{accepted}'=True grpcroute/hydra --timeout=120s")
          refs = '{.status.parents[0].conditions[?(@.type=="ResolvedRefs")].status}'
          server.succeed(f"k3s kubectl wait --for=jsonpath='{refs}'=True grpcroute/hydra --timeout=120s")
          server.succeed("k3s kubectl wait --for=condition=Programmed gateway/hydra --timeout=120s")
      with subtest("Exercise the reconciled native gRPC route"):
          caller.wait_until_succeeds(f"${client} ready {endpoint}", timeout=startup)
          caller.succeed(f"${client} register {endpoint}")
          caller.succeed(f"${client} filtered {endpoint}")
      with subtest("Reconcile a changed method match"):
          server.succeed("k3s kubectl apply --server-side -f ${narrow}")
          generation = server.succeed("k3s kubectl get grpcroute hydra -o=jsonpath='{.metadata.generation}'").strip()
          observed = '{.status.parents[0].conditions[?(@.type=="Accepted")].observedGeneration}'
          server.succeed(f"k3s kubectl wait --for=jsonpath='{observed}'={generation} grpcroute/hydra --timeout=120s")
          caller.wait_until_succeeds(f"${client} removed {endpoint}", timeout=startup)
          caller.succeed(f"${client} retained {endpoint}")
    '';
}

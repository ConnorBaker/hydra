{
  system,
  nixpkgs,
  triggerRegistry,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  name = "hydra-kubernetes-ingress-recovery";
  database = "hydra_ingress";
  authority = "shared-trigger-history";
  podState = "/run/hydra-registry";
  clientState = "/run/${name}";
  listenerPort = 50080;
  ingressPort = 30080;
  observerPort = 30081;
  postgres = pkgs.postgresql;
  serviceFile = pkgs.writeText "hydra-kubernetes-postgres.conf" ''
    [ingress]
    host=registry-database
    dbname=${database}
    user=${database}
  '';
  holdCommittedReply = pkgs.writeShellScript "hold-committed-trigger-reply" ''
    set -eu
    output=$(${postgres}/bin/psql "$@")
    case "$output" in
      accepted:*)
        printf '%s\n' "$output" > ${podState}/committed
        exec ${pkgs.coreutils}/bin/sleep 120
        ;;
    esac
    printf '%s\n' "$output"
  '';
  registryConfig =
    executable:
    pkgs.writeText "hydra-kubernetes-registry.json" (
      builtins.toJSON {
        inherit authority executable;
        backend = "postgres";
        postgres = {
          service = "ingress";
          inherit serviceFile;
        };
      }
    );
  initialConfig = registryConfig holdCommittedReply;
  replacementConfig = registryConfig null;
  registryFiles = pkgs.runCommand "hydra-kubernetes-registry-files" { } ''
    mkdir -p "$out/etc/hydra"
    ln -s ${initialConfig} "$out/etc/hydra/initial.json"
    ln -s ${replacementConfig} "$out/etc/hydra/replacement.json"
  '';
  image = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-kubernetes-trigger-registry";
    tag = "fixture";
    contents = [
      triggerRegistry
      postgres
      pkgs.coreutils
      registryFiles
    ];
  };
  imageRef = "${image.imageName}:${image.imageTag}";
  pod = name: databaseAddress: {
    apiVersion = "v1";
    kind = "Pod";
    metadata = {
      inherit name;
      labels = {
        app = "hydra-trigger-registry";
        replica = name;
      };
    };
    spec = {
      restartPolicy = "Never";
      terminationGracePeriodSeconds = 0;
      automountServiceAccountToken = false;
      hostAliases = [
        {
          ip = databaseAddress;
          hostnames = [ "registry-database" ];
        }
      ];
      containers = [
        {
          name = "registry";
          image = imageRef;
          imagePullPolicy = "Never";
          command = [
            (lib.getExe triggerRegistry)
            "/etc/hydra/${name}.json"
            "0.0.0.0:${toString listenerPort}"
          ];
          env = [
            {
              name = "TMPDIR";
              value = podState;
            }
          ];
          ports = [
            {
              name = "grpc";
              containerPort = listenerPort;
            }
          ];
          readinessProbe = {
            tcpSocket.port = "grpc";
            periodSeconds = 1;
          };
          volumeMounts = [
            {
              name = "state";
              mountPath = podState;
            }
          ];
        }
      ];
      volumes = [
        {
          name = "state";
          emptyDir = { };
        }
      ];
    };
  };
  registryService = name: nodePort: selector: {
    apiVersion = "v1";
    kind = "Service";
    metadata.name = name;
    spec = {
      inherit selector;
      type = "NodePort";
      ports = [
        {
          inherit nodePort;
          name = "grpc";
          port = listenerPort;
          targetPort = "grpc";
          appProtocol = "kubernetes.io/h2c";
        }
      ];
    };
  };
  manifest =
    databaseAddress:
    (pkgs.formats.json { }).generate "hydra-kubernetes-registry-manifest.json" {
      apiVersion = "v1";
      kind = "List";
      items = [
        (pod "initial" databaseAddress)
        (registryService "hydra" ingressPort {
          app = "hydra-trigger-registry";
        })
        (registryService "hydra-observer" observerPort {
          app = "hydra-trigger-registry";
          replica = "replacement";
        })
      ];
    };
  replacementManifest =
    databaseAddress:
    (pkgs.formats.json { }).generate "hydra-kubernetes-replacement.json" (
      pod "replacement" databaseAddress
    );
  runtime = pkgs.python3.withPackages (python: [
    python.grpcio
    python.protobuf
  ]);
  generator = pkgs.python3.withPackages (python: [ python.grpcio-tools ]);
  clientSource =
    pkgs.runCommand "hydra-kubernetes-ingress-client" { nativeBuildInputs = [ generator ]; }
      ''
        mkdir -p "$out"
        cp ${../packages/control/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/registry.proto} registry.proto
        python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" registry.proto
        cp ${./native-ingress-recovery.py} "$out/fixture.py"
      '';
  client = "${runtime}/bin/python ${clientSource}/fixture.py";
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes = {
    server = {
      virtualisation = {
        memorySize = 4096;
        cores = 2;
        # Allow containerd to keep the packaged image blobs and unpacked layers.
        diskSize = 8192;
      };
      services.k3s = {
        enable = true;
        disable = [
          "coredns"
          "local-storage"
          "metrics-server"
          "servicelb"
          "traefik"
        ];
        images = [
          pkgs.k3s.airgap-images
          image
        ];
      };
      networking.firewall.allowedTCPPorts = [
        ingressPort
        observerPort
      ];
    };
    caller = {
      virtualisation.memorySize = 1024;
      networking.firewall.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        enableTCPIP = true;
        package = postgres;
        ensureDatabases = [ database ];
        ensureUsers = [
          {
            name = database;
            ensureDBOwnership = true;
          }
        ];
        authentication = lib.mkForce ''
          local all all peer
          host ${database} ${database} samenet trust
          host ${database} ${database} 10.42.0.0/16 trust
        '';
      };
      systemd.tmpfiles.rules = [ "d ${clientState} 0700 root root -" ];
    };
  };

  testScript =
    { nodes, ... }:
    ''
      from datetime import timedelta
      from shlex import quote

      start_all()
      startup = timedelta(seconds=150)
      timeout = timedelta(seconds=40)
      caller.wait_for_unit("postgresql-setup.service", timeout=timeout)
      server.wait_for_unit("k3s.service", timeout=startup)
      server.wait_until_succeeds(
          "k3s kubectl wait --for=condition=Ready node/server --timeout=5s", timeout=startup
      )
      server.wait_until_succeeds("k3s kubectl get serviceaccount default", timeout=timeout)
      server.wait_until_succeeds(
          "k3s ctr images list --quiet | grep -Fx docker.io/library/${imageRef}", timeout=startup
      )
      server.wait_until_succeeds(
          "k3s ctr images list --quiet | grep -F docker.io/rancher/mirrored-pause:", timeout=startup
      )
      server.succeed("k3s kubectl apply -f ${manifest nodes.caller.networking.primaryIPAddress}")
      server.succeed("k3s kubectl wait --for=condition=Ready pod/initial --timeout=120s")

      endpoint = "server:${toString ingressPort}"
      observer = "server:${toString observerPort}"
      expression = '{range .items[*].endpoints[?(@.conditions.ready == true)]}{.targetRef.name}{end}'
      endpoints = f'k3s kubectl get endpointslices -l kubernetes.io/service-name=hydra -o=jsonpath={quote(expression)}'
      server.wait_until_succeeds(f'test "$({endpoints})" = initial', timeout=timeout)

      caller.succeed(f"systemd-run --unit=${name}-client ${client} exercise {endpoint} ${clientState}")
      try:
          server.wait_until_succeeds(
              "k3s kubectl exec initial -- ${pkgs.coreutils}/bin/test -s ${podState}/committed",
              timeout=timeout,
          )
          server.succeed("k3s kubectl apply -f ${replacementManifest nodes.caller.networking.primaryIPAddress}")
          server.succeed("k3s kubectl wait --for=condition=Ready pod/replacement --timeout=25s")
          caller.wait_until_succeeds(
              f"${client} observe {observer} ${clientState}/original", timeout=timeout
          )
          caller.fail("test -e ${clientState}/lost-reply")

          server.succeed("k3s kubectl delete pod initial --timeout=30s")
          caller.wait_until_succeeds("test -e ${clientState}/lost-reply", timeout=timeout)
          server.wait_until_succeeds(f'test "$({endpoints})" = replacement', timeout=timeout)
          caller.wait_until_succeeds(
              f"${client} observe {endpoint} ${clientState}/after-switch", timeout=timeout
          )
          caller.succeed("cmp ${clientState}/original ${clientState}/after-switch")
          caller.succeed("touch ${clientState}/resume")
          caller.wait_until_succeeds("test -e ${clientState}/passed", timeout=timeout)
      finally:
          server.succeed("k3s kubectl get pods,services,endpointslices -o wide")
          caller.succeed("journalctl --no-pager -u ${name}-client")
    '';
}

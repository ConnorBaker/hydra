{
  pkgs,
  worker,
  port ? 50070,
  gateSeconds ? 180,
}:

let
  inherit (pkgs) lib;
  unit = "hydra-kube-builder";
  state = "/var/lib/${unit}";
  workerBin = lib.getExe worker;
  scopedNix = pkgs.writeShellScript "kubernetes-builder-gated-stock-nix" ''
    set -eu
    for argument in "$@"; do
      if test "$argument" = build; then
        printf '%s\n' "$BASHPID" >> "${state}/build-invocations"
        (
          exec </dev/null >/dev/null 2>&1
          exec 4<> "${state}/descendant-release"
          printf '%s\n' "$BASHPID" > "${state}/descendant"
          IFS= read -r -t ${toString gateSeconds} release <&4
          test "$release" = release
          printf '%s\n' joined > "${state}/descendant-joined"
        ) &
        break
      fi
    done
    exec ${pkgs.nix}/bin/nix "$@"
  '';
  initialize = pkgs.writeShellScript "initialize-${unit}" ''
    if [[ ! -e ${state}/execution ]]; then
      exec ${workerBin} --init-managed-nix ${state}/execution
    fi
    test -s ${state}/execution/boundary.json
  '';
in
{
  node = {
    virtualisation = {
      writableStore = true;
      additionalPaths = [
        pkgs.bash
        pkgs.coreutils
      ];
    };
    networking.firewall.allowedTCPPorts = [ port ];
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      require-sigs = true;
      sandbox = true;
      sandbox-build-dir = "/build";
      substitute = false;
    };
    systemd.services.${unit} = {
      environment.TMPDIR = state;
      wants = [ "network-online.target" ];
      after = [ "network-online.target" ];
      serviceConfig = {
        Type = "exec";
        StateDirectory = unit;
        StateDirectoryMode = "0700";
        ExecStartPre = initialize;
        ExecStart = "${workerBin} ${state}/worker.json 0.0.0.0:${toString port}";
      };
    };
  };

  # Each Service names one durable execution authority. The Kubernetes
  # dataplane routes a connection without replacing that authority.
  endpoint =
    {
      name,
      node,
      address,
    }:
    [
      {
        apiVersion = "v1";
        kind = "Service";
        metadata = {
          inherit name;
          namespace = "hydra";
        };
        spec.ports = [
          {
            inherit port;
            name = "grpc";
            targetPort = port;
            protocol = "TCP";
            appProtocol = "kubernetes.io/h2c";
          }
        ];
      }
      {
        apiVersion = "discovery.k8s.io/v1";
        kind = "EndpointSlice";
        metadata = {
          name = "${name}-host";
          namespace = "hydra";
          labels = {
            "kubernetes.io/service-name" = name;
            "endpointslice.kubernetes.io/managed-by" = "hydra.nixos-tests";
          };
        };
        addressType = "IPv4";
        ports = [
          {
            inherit port;
            name = "grpc";
            protocol = "TCP";
            appProtocol = "kubernetes.io/h2c";
          }
        ];
        endpoints = [
          {
            addresses = [ address ];
            nodeName = node;
            conditions.ready = true;
          }
        ];
      }
    ];

  settings = {
    inherit port state unit;
    scopedNix = toString scopedNix;
    nix = "${pkgs.nix}/bin/nix";
    nixStore = "${pkgs.nix}/bin/nix-store";
    systemdRun = "${pkgs.systemd}/bin/systemd-run";
  };
}

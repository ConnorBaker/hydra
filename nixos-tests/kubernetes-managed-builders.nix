{
  system,
  nixpkgs,
  worker,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  name = "hydra-kubernetes-managed-builders";
  cacheState = "/var/lib/${name}";
  cachePort = 50054;
  probe = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-kubernetes-builder-probe";
    tag = "fixture";
    contents = [
      pkgs.coreutils
      pkgs.grpc-health-probe
    ];
  };
  image = "${probe.imageName}:${probe.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    images = [ probe ];
    imageRefs = [ "docker.io/library/${image}" ];
    servers = [ "kube2" ];
    agents = [
      "kube1"
      "kube3"
    ];
  };
  builder = import ./kubernetes/managed-builder.nix { inherit pkgs worker; };
  jobs = pkgs.writeText "hydra-kubernetes-remote-builds.nix" ''
    let
      job = label: derivation {
        inherit label;
        name = "hydra-kubernetes-remote-output-" + label;
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        input = builtins.toFile ("hydra-kubernetes-cache-input-" + label) (label + "\n");
        allowSubstitutes = false;
        args = [ "-c" "IFS= read -r text < \"$input\"; printf '%s\\n' \"$text\" > \"$out\"" ];
      };
    in { alpha = job "alpha"; beta = job "beta"; }
  '';
  probePod = {
    apiVersion = "v1";
    kind = "Pod";
    metadata = {
      name = "builder-probe";
      namespace = "hydra";
    };
    spec = {
      automountServiceAccountToken = false;
      nodeSelector."kubernetes.io/hostname" = "kube2";
      containers = [
        {
          name = "probe";
          image = image;
          imagePullPolicy = "Never";
          command = [
            "${pkgs.coreutils}/bin/sleep"
            "infinity"
          ];
        }
      ];
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes = cluster.nodes // {
    kube1 = {
      imports = [
        cluster.nodes.kube1
        builder.node
      ];
      virtualisation.memorySize = lib.mkForce 2048;
    };
    kube3 = {
      imports = [
        cluster.nodes.kube3
        builder.node
      ];
      virtualisation.memorySize = lib.mkForce 2048;
    };
    kube2 = {
      imports = [ cluster.nodes.kube2 ];
      virtualisation = {
        writableStore = true;
        additionalPaths = [ pkgs.bash ];
      };
      networking.firewall.allowedTCPPorts = [ cachePort ];
      nix.package = pkgs.nix;
      nix.settings.experimental-features = [ "nix-command" ];
      systemd.services.hydra-kube-test-cache.serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe pkgs.python3} -m http.server --bind 0.0.0.0 --directory ${cacheState}/cache ${toString cachePort}";
      };
    };
  };

  testScript =
    { nodes, ... }:
    let
      helm = import ./kubernetes/helm.nix {
        inherit pkgs;
        builders = [
          (builder.endpoint {
            name = "builder-a";
            node = "kube1";
            address = nodes.kube1.networking.primaryIPAddress;
          })
          (builder.endpoint {
            name = "builder-b";
            node = "kube3";
            address = nodes.kube3.networking.primaryIPAddress;
          })
        ];
      };
      fixtureSettings = builtins.toJSON (
        builder.settings
        // {
          inherit cacheState cachePort;
          cacheAddress = nodes.kube2.networking.primaryIPAddress;
          sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
          instantiate = "${pkgs.nix}/bin/nix-instantiate";
          driver = pkgs.writeShellScript "hydra-check-kubernetes-builder" ''
            exec ${pkgs.lib.getExe leanPrograms.hydra-check-suite} kubernetes-builder "$@"
          '';
          health = lib.getExe pkgs.grpc-health-probe;
          jobs = toString jobs;
          probeManifest = (pkgs.formats.json { }).generate "${name}-probe.json" probePod;
        }
      );
    in
    cluster.setup
    + builtins.readFile ./kubernetes/managed-builder.py
    + helm
    + ''
      settings = ${fixtureSettings}
    ''
    + builtins.readFile ./kubernetes-managed-builders.py;
}

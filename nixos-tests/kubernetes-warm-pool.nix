{
  system,
  nixpkgs,
  leanRuntime,
  worker,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  name = "hydra-kubernetes-warm-pool";
  gates = "/run/warm-builds";
  jobs = pkgs.writeText "${name}-jobs.nix" ''
    { label }: derivation {
      inherit label;
      name = "hydra-warm-" + label;
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      allowSubstitutes = false;
      args = [ "-ec" '''
        printf '%s\n' "$label" >> /hydra-gates/started
        IFS= read -r release < "/hydra-gates/$label"
        test "$release" = release
        printf '%s\n' "$label" > "$out"
      ''' ];
    }
  '';
  image = pkgs.dockerTools.buildLayeredImage {
    inherit name;
    tag = "fixture";
    contents = [
      pkgs.dockerTools.fakeNss
      worker
      pkgs.nix
    ];
  };
  imageRef = "docker.io/library/${image.imageName}:${image.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube2" ];
    agents = [
      "kube1"
      "kube3"
    ];
    images = [ image ];
    imageRefs = [ imageRef ];
  };
  common = {
    virtualisation.diskSize = lib.mkForce 20480;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
  };
  agent = {
    imports = [ common ];
    virtualisation = {
      memorySize = lib.mkForce 2048;
      writableStore = true;
      additionalPaths = [
        pkgs.bash
        pkgs.nix
        worker
      ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      sandbox = true;
      substitute = false;
      extra-sandbox-paths = [ "/hydra-gates=${gates}" ];
    };
  };
  authorityPort = 20071;
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes = {
    kube1.imports = [
      cluster.nodes.kube1
      agent
    ];
    kube3.imports = [
      cluster.nodes.kube3
      agent
    ];
    kube2 = {
      imports = [
        cluster.nodes.kube2
        common
      ];
      networking.firewall.allowedTCPPorts = [
        authorityPort
        (authorityPort + 1)
      ];
    };
  };
  testScript =
    { nodes, ... }:
    let
      tools = {
        inherit
          authorityPort
          imageRef
          system
          gates
          ;
        jobs = toString jobs;
        scheduler = "${leanRuntime}/bin/hydra-scheduler";
        worker = lib.getExe worker;
        server = nodes.kube2.networking.primaryIPAddress;
        k3s = "${nodes.kube2.services.k3s.package}/bin/k3s";
        nix = "${pkgs.nix}/bin/nix";
        nixStore = "${pkgs.nix}/bin/nix-store";
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
        sqlite = lib.getExe pkgs.sqlite;
      };
    in
    cluster.setup
    + ''
      import json
      import shlex

      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + import ./kubernetes/helm.nix {
      inherit pkgs;
      builders = [ ];
    }
    + builtins.readFile ./kubernetes-warm-pool.py;
}

{
  system,
  nixpkgs,
  worker,
  scheduler,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube2" ];
    agents = [ "kube1" ];
  };
  builder = import ./kubernetes/managed-builder.nix {
    inherit pkgs worker;
    port = 20070;
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-host-directory";
  nodes = {
    kube2 = cluster.nodes.kube2;
    kube1 = {
      imports = [
        cluster.nodes.kube1
        builder.node
      ];
      services.postgresql = {
        enable = true;
        ensureDatabases = [ "root" ];
        ensureUsers = [
          {
            name = "root";
            ensureDBOwnership = true;
          }
        ];
      };
    };
  };
  testScript =
    { nodes, ... }:
    let
      endpoint = builder.endpoint {
        name = "builder-a";
        node = "kube1";
        address = nodes.kube1.networking.primaryIPAddress;
      };
      helm = import ./kubernetes/helm.nix {
        inherit pkgs;
        builders = [ endpoint ];
      };
      settings = builder.settings // {
        inherit endpoint;
        scheduler = lib.getExe scheduler;
        worker = lib.getExe worker;
        sqlite = lib.getExe pkgs.sqlite;
        psql = "${nodes.kube1.services.postgresql.package}/bin/psql";
        ss = "${pkgs.iproute2}/bin/ss";
        grpcurl = lib.getExe pkgs.grpcurl;
        proto = toString (
          pkgs.writeTextDir "control.proto" (
            builtins.readFile ../packages/compute/worker/implementations/grpc/HydraWorkerRpc/Grpc/control.proto
          )
        );
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
        job = pkgs.writeText "directory-control.nix" ''
          derivation {
            name = "hydra-directory-control";
            system = "${system}";
            builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
            args = [ "-c" "echo unexpected > $out" ];
          }
        '';
      };
    in
    cluster.setup
    + helm
    + ''
      settings: dict = ${builtins.toJSON settings}
    ''
    + builtins.readFile ./kubernetes-host-directory.py;
}

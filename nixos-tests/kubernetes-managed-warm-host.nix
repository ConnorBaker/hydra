{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube2" ];
    agents = [ "kube1" ];
  };
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
    port = 20070;
  };
  lean = lib.getExe (leanRuntime.interpreterFor [ "lean-tests/ManagedWarmHostDirectory.lean" ]);
  # Let the test driver check the live Service from kube2 and the owning
  # invocation on kube1 before each directory comparison.
  registration = pkgs.writeShellScript "managed-warm-registration" ''
    set -eu
    case "$1" in register|drain|replace) ;; *) exit 1 ;; esac
    flag="${host.settings.directory}/$1"
    printf '%s\n' "$2" "$3" "$4" > "$flag.pending"
    ${pkgs.coreutils}/bin/mv "$flag.pending" "$flag.ready"
    for ((i=0;i<900;i++)); do
      if test -e "$flag.checked"; then
        exec ${lean} -DwarningAsError=true --run ${../lean-tests/ManagedWarmHostDirectory.lean} \
          ${host.settings.psql} "$@"
      fi
      ${pkgs.coreutils}/bin/sleep 0.1
    done
    echo "timed out waiting for $1 Service and owner checks" >&2
    exit 1
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-managed-warm-host";
  nodes = {
    kube2 = cluster.nodes.kube2;
    kube1.imports = [
      cluster.nodes.kube1
      host.node
    ];
  };
  testScript =
    { nodes, ... }:
    let
      endpoint = {
        name = "builder-a";
        node = "kube1";
        address = nodes.kube1.networking.primaryIPAddress;
        inherit (host.settings) port;
      };
      helm = import ./kubernetes/helm.nix {
        inherit pkgs;
        builders = [ endpoint ];
      };
      settings = {
        inherit endpoint;
        inherit (host) prepareUnit driver job;
        stock = host.settings // {
          inherit registration;
        };
        # The stock Lean client advertises gzip for gRPC responses.
        clientPath = lib.makeBinPath [ pkgs.gzip ];
        ss = "${pkgs.iproute2}/bin/ss";
        worker = lib.getExe detachedWorker;
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
      };
    in
    cluster.setup
    + helm
    + ''
      settings: dict = ${builtins.toJSON settings}
    ''
    + builtins.readFile ./kubernetes-managed-warm-host.py;
}

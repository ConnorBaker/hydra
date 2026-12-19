{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
  writerLoss ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  db = import ./kubernetes-postgres.nix {
    inherit pkgs;
    databaseHosts = [
      "kube2"
      "kube3"
      "kube4"
    ];
  };
  cluster = import ./kubernetes/cluster.nix (
    if writerLoss then
      {
        inherit pkgs;
        inherit (db) images imageRefs;
        servers = [
          "kube1"
          "kube2"
          "kube3"
        ];
        agents = [ "kube4" ];
        imageImportSeconds = 360;
      }
    else
      {
        inherit pkgs;
        servers = [ "kube2" ];
        agents = [ "kube1" ];
      }
  );
  host = import ./managed-warm-worker/host.nix (
    {
      inherit
        pkgs
        leanRuntime
        managedWorker
        detachedWorker
        ;
      port = 20070;
    }
    // lib.optionalAttrs writerLoss {
      remoteProfile = "/run/managed-warm-pg-service.conf";
      # Keep the sandbox blocked across K3s API recovery and CNPG promotion.
      releaseTimeout = 360;
    }
  );
  promotion = pkgs.writeShellScript "managed-warm-writer-loss" ''
    set -eu
    case "$1" in pending|claimed) ;; *) exit 1 ;; esac
    flag="${host.settings.directory}/$1"
    printf '%s\n' "$2" "$3" "$4" > "$flag.pending"
    ${pkgs.coreutils}/bin/mv "$flag.pending" "$flag.ready"
    for ((i=0; i<3000; ++i)); do
      test ! -e "$flag.checked" || exit 0
      ${pkgs.coreutils}/bin/sleep 0.1
    done
    echo "timed out waiting for $1 writer check" >&2
    exit 1
  '';
  lean = lib.getExe (leanRuntime.interpreterFor [ "lean-tests/control/ManagedWarmHostDirectory.lean" ]);
  # Let the test driver check the live Service from a surviving peer and the owning
  # invocation on kube1 before each directory comparison.
  registration = pkgs.writeShellScript "managed-warm-registration" ''
    set -eu
    case "$1" in register|drain|replace) ;; *) exit 1 ;; esac
    flag="${host.settings.directory}/$1"
    printf '%s\n' "$2" "$3" "$4" > "$flag.pending"
    ${pkgs.coreutils}/bin/mv "$flag.pending" "$flag.ready"
    for ((i=0;i<900;i++)); do
      if test -e "$flag.checked"; then
        exec ${lean} -DwarningAsError=true --run ${../lean-tests/control/ManagedWarmHostDirectory.lean} \
          ${host.settings.psql} "$@"
      fi
      ${pkgs.coreutils}/bin/sleep 0.1
    done
    echo "timed out waiting for $1 Service and owner checks" >&2
    exit 1
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-managed-warm-host" + lib.optionalString writerLoss "-writer-loss";
  nodes = lib.mapAttrs (name: node: {
    imports = [ node ] ++ lib.optional (name == "kube1") host.node;
    virtualisation.diskSize = lib.mkIf writerLoss (lib.mkForce 20480);
  }) cluster.nodes;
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
        stock =
          host.settings
          // {
            inherit registration;
          }
          // lib.optionalAttrs writerLoss { inherit promotion; };
        # The stock Lean client advertises gzip for gRPC responses.
        clientPath = lib.makeBinPath [ pkgs.gzip ];
        ss = "${pkgs.iproute2}/bin/ss";
        worker = lib.getExe detachedWorker;
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
      }
      // lib.optionalAttrs writerLoss { inherit (db) operatorManifest resources; };
    in
    cluster.setup
    + helm
    + ''
      settings: dict = ${builtins.toJSON settings}
      start_kubernetes()
    ''
    + (
      if writerLoss then
        db.python + builtins.readFile ./kubernetes-managed-warm-writer-loss.py
      else
        ''
          control = peer = kube2
          lose_writer = None
        ''
    )
    + builtins.readFile ./kubernetes-managed-warm-host.py;
}

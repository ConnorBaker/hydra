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
  postgres = pkgs.postgresql_17;
  database = "hydra_warm_promotion";
  replicationUser = "hydra_replication";
  standbyName = "hydra_standby";
  profile = pkgs.writeText "managed-warm-promotion-service.conf" ''
    [fixture]
    host=replica,primary
    port=5432
    dbname=${database}
    user=${database}
    connect_timeout=2
    target_session_attrs=read-write
  '';
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
    unit = "hydra-managed-warm-promotion";
    remoteProfile = profile;
  };
  checkpoint = pkgs.writeShellScript "check-managed-warm-promotion" ''
    set -eu
    case "$1" in pending|claimed) ;; *) exit 1 ;; esac
    flag="${host.settings.directory}/$1"
    printf '%s\n' "$2" "$3" "$4" > "$flag.pending"
    ${pkgs.coreutils}/bin/mv "$flag.pending" "$flag.ready"
    for ((i=0; i<550; ++i)); do
      test ! -e "$flag.checked" || exit 0
      ${pkgs.coreutils}/bin/sleep 0.1
    done
    echo "timed out waiting for $1 promotion checkpoint" >&2
    exit 1
  '';
  client = pkgs.writeShellScript "managed-warm-promotion-client" ''
    export PATH=${pkgs.gzip}/bin
    exec ${host.driver} stock "$@"
  '';
  postgresNode = {
    virtualisation.memorySize = 1024;
    networking.firewall.allowedTCPPorts = [ 5432 ];
    services.postgresql = {
      enable = true;
      package = postgres;
      enableTCPIP = true;
      settings = {
        synchronous_commit = "on";
        wal_level = "replica";
      };
      authentication = lib.mkForce ''
        local all all peer
        host ${database} ${database} samenet trust
        host replication ${replicationUser} samenet trust
      '';
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-warm-worker-promotion";

  nodes.primary = {
    imports = [ postgresNode ];
    services.postgresql = {
      initialScript = pkgs.writeText "managed-warm-promotion-role.sql" ''
        CREATE ROLE ${replicationUser} WITH REPLICATION LOGIN;
      '';
      ensureDatabases = [ database ];
      ensureUsers = [
        {
          name = database;
          ensureDBOwnership = true;
        }
      ];
    };
  };

  nodes.replica = {
    imports = [ postgresNode ];
    services.postgresql.settings.recovery_target_timeline = "current";
    systemd.targets.postgresql.wantedBy = lib.mkForce [ ];
  };

  nodes.worker.imports = [
    host.node
    {
      virtualisation.additionalPaths = [
        client
        checkpoint
        profile
      ];
    }
  ];

  testScript =
    { nodes, ... }:
    let
      settings = {
        inherit
          database
          replicationUser
          standbyName
          client
          ;
        inherit (host) prepareUnit job;
        stock = host.settings // {
          promotion = checkpoint;
        };
        pg = "${postgres}/bin";
        replicaData = nodes.replica.services.postgresql.dataDir;
        runuser = "${pkgs.util-linux}/bin/runuser";
        install = "${pkgs.coreutils}/bin/install";
        systemdRun = "${pkgs.systemd}/bin/systemd-run";
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
      };
    in
    ''
      settings: dict = ${builtins.toJSON settings}
    ''
    + builtins.readFile ./managed-warm-promotion.py;
}

# Only the managed realization history moves. The gateway, evaluator journal,
# trigger registry, evaluator ledger and worker keep their original hosts.
{ pkgs }:
let
  inherit (pkgs) lib;
  pg = pkgs.postgresql_17;
  database = {
    networking.firewall.allowedTCPPorts = [ 5432 ];
    virtualisation.memorySize = 1024;
    services.postgresql = {
      enable = true;
      package = pg;
      enableTCPIP = true;
      settings.wal_level = "replica";
      authentication = lib.mkForce ''
        local all all peer
        host managed managed,reader samenet trust
        host managed managed 10.42.0.0/16 trust
        host replication managed_replication samenet trust
      '';
    };
  };
in
{
  nodes = {
    writer = {
      imports = [ database ];
      systemd.services.postgresql.unitConfig.ConditionPathExists = "!/var/lib/managed-writer-fenced";
      services.postgresql = {
        ensureDatabases = [ "managed" ];
        ensureUsers = [
          {
            name = "managed";
            ensureDBOwnership = true;
          }
          { name = "reader"; }
        ];
        initialScript = pkgs.writeText "managed-replication.sql" ''
          CREATE ROLE managed_replication WITH REPLICATION LOGIN;
        '';
      };
    };
    replica = {
      imports = [ database ];
      services.postgresql.settings.recovery_target_timeline = "current";
      systemd.targets.postgresql.wantedBy = lib.mkForce [ ];
    };
  };

  # The gateway reader starts read-only even on a primary. Asking libpq for
  # read-write sessions would exclude both hosts for this role.
  services = ''
    [managed]
    host=replica,writer
    dbname=managed
    user=managed
    connect_timeout=2
    target_session_attrs=read-write
    [managed_ro]
    host=replica,writer
    dbname=managed
    user=reader
    connect_timeout=2
    target_session_attrs=primary
  '';

  tools = nodes: {
    pg = "${pg}/bin";
    dataDir = nodes.replica.services.postgresql.dataDir;
    # Named host profiles on kube1 resolve both VLAN addresses of each guest.
    primaryAddresses = lib.genAttrs [ "writer" "replica" ] (name: [
      nodes.${name}.networking.primaryIPAddress
      nodes.${name}.networking.primaryIPv6Address
    ]);
    # The Pod uses numeric guest addresses independently of the cluster DNS.
    database = "${nodes.replica.networking.primaryIPAddress},${nodes.writer.networking.primaryIPAddress}";
  };
}

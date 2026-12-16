# Isolated, trusted LAN. Patroni owns PostgreSQL lifecycle on all three hosts.
{
  hydra,
  db1,
  db2,
  db3,
  first,
  second,
  virtualIP,
  interface,
  authority,
  routerId ? 63,
  environmentFiles,
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  members = { inherit db1 db2 db3; };
  ips = lib.attrValues members;
  edges = import ../. {
    inherit
      hydra
      first
      second
      virtualIP
      interface
      authority
      routerId
      ;
    primary = db1;
    standby = db2;
    localWriterProxy = true;
  };
  edge = name: {
    imports = [ edges.${name} ];
    services.haproxy.config = lib.mkAfter ''
      listen registry_writer
        bind 127.0.0.1:5432
        mode tcp
        option httpchk GET /primary
        http-check expect status 200
        default-server inter 1s fall 1 rise 2 on-marked-down shutdown-sessions
        ${lib.concatStringsSep "\n  " (
          lib.mapAttrsToList (node: ip: "server ${node} ${ip}:5432 check port 8008") members
        )}
    '';
  };
  database =
    name: ip:
    { pkgs, ... }:
    let
      pg = pkgs.postgresql_17;
      bootstrap = pkgs.writeShellScript "hydra-registry-bootstrap" ''
        exec ${pg}/bin/psql -X -v ON_ERROR_STOP=1 "$1" <<'SQL'
        CREATE ROLE hydra_registry LOGIN;
        CREATE DATABASE hydra_registry OWNER hydra_registry;
        SQL
      '';
      # Patroni calls this after obtaining the leader lock, before promotion.
      # Exclusion of the old writer remains a separate provider obligation.
      applied = pkgs.writeShellScript "hydra-registry-replay" ''
        set -eu
        result=$(${pg}/bin/psql -XAtq -h /var/lib/patroni -U postgres -d postgres -v ON_ERROR_STOP=1 <<'SQL'
        SELECT pg_is_in_recovery() AND NOT pg_is_wal_replay_paused()
               AND pg_last_wal_replay_lsn() >= pg_last_wal_receive_lsn();
        SQL
        )
        test "$result" = t
      '';
    in
    {
      assertions = [
        {
          assertion =
            lib.allUnique addresses && lib.all (address: builtins.match private address != null) addresses;
          message = "Use six distinct private IPv4 addresses for the automatic registry.";
        }
      ];
      networking.firewall.interfaces.${interface}.allowedTCPPorts = [
        2379
        2380
        5432
        8008
      ];
      services.etcd = {
        enable = true;
        inherit name;
        listenClientUrls = [ "http://${ip}:2379" ];
        listenPeerUrls = [ "http://${ip}:2380" ];
        initialCluster = lib.mapAttrsToList (node: addr: "${node}=http://${addr}:2380") members;
        initialClusterToken = "hydra-registry";
      };
      services.patroni = {
        enable = true;
        inherit name environmentFiles;
        scope = "hydra-registry";
        postgresqlPackage = pg;
        nodeIp = ip;
        otherNodesIps = lib.remove ip ips;
        softwareWatchdog = true;
        settings = {
          watchdog.safety_margin = lib.mkForce (-1);
          etcd3.hosts = map (addr: "${addr}:2379") ips;
          bootstrap = {
            initdb = [
              { encoding = "UTF8"; }
              "data-checksums"
            ];
            post_bootstrap = toString bootstrap;
            dcs = {
              ttl = 30;
              loop_wait = 5;
              retry_timeout = 8;
              check_timeline = true;
              synchronous_mode = true;
              synchronous_mode_strict = true;
              synchronous_node_count = 1;
              postgresql = {
                use_pg_rewind = true;
                use_slots = true;
                parameters = {
                  wal_level = "replica";
                  synchronous_commit = "remote_apply";
                  fsync = "on";
                };
              };
            };
          };
          postgresql = {
            pre_promote = toString applied;
            authentication = {
              superuser.username = "postgres";
              replication.username = "replicator";
            };
            parameters.unix_socket_directories = "/var/lib/patroni";
            pg_hba = [
              "local all postgres trust"
            ]
            ++ lib.concatMap (addr: [
              "host replication replicator ${addr}/32 scram-sha-256"
              "host all postgres ${addr}/32 scram-sha-256"
            ]) ips
            ++ map (addr: "host hydra_registry hydra_registry ${addr}/32 trust") [
              first
              second
            ];
          };
        };
      };
    };
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  private = "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}";
  addresses = ips ++ [
    first
    second
    virtualIP
  ];
in
lib.mapAttrs database members
// {
  first = edge "first";
  second = edge "second";
}

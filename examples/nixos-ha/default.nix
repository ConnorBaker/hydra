{
  hydra,
  primary,
  standby,
  first,
  second,
  virtualIP,
  interface,
  authority,
  routerId ? 63,
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  addresses = [
    primary
    standby
    first
    second
    virtualIP
  ];
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  private = "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}";
  database =
    isPrimary:
    {
      pkgs,
      config,
      utils,
      ...
    }:
    let
      postgres = pkgs.postgresql_17;
      data = config.services.postgresql.dataDir;
    in
    {
      networking.firewall.interfaces.${interface}.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        enableTCPIP = true;
        package = postgres;
        settings = {
          wal_level = "replica";
          synchronous_commit = "on";
          synchronous_standby_names = if isPrimary then "FIRST 1 (hydra_standby)" else "";
          recovery_target_timeline = "current";
        };
        authentication = lib.mkForce ''
          local all all peer
          host hydra_registry hydra_registry ${first}/32 trust
          host hydra_registry hydra_registry ${second}/32 trust
          ${lib.optionalString isPrimary "host replication hydra_replication ${standby}/32 trust"}
        '';
        initialScript = lib.mkIf isPrimary (
          pkgs.writeText "hydra-registry.sql" ''
            \set ON_ERROR_STOP on
            CREATE ROLE hydra_replication WITH REPLICATION LOGIN;
            CREATE ROLE hydra_registry LOGIN;
            CREATE DATABASE hydra_registry OWNER hydra_registry;
          ''
        );
      };
      # Only local bootstrap may commit before the standby connects.
      systemd.services.postgresql-setup.environment.PGOPTIONS = "-c synchronous_commit=local";
      # Neither an obsolete primary nor a blank standby should start at boot.
      systemd.targets.postgresql.wantedBy = lib.mkForce [ ];
      systemd.services.postgresql.unitConfig.ConditionPathExists =
        if isPrimary then "/run/hydra-primary-enabled" else "${data}/PG_VERSION";
      systemd.services.hydra-promote-standby = lib.mkIf (!isPrimary) {
        after = [ "postgresql.service" ];
        unitConfig.Requisite = "postgresql.service";
        serviceConfig = {
          Type = "oneshot";
          User = "postgres";
          Group = "postgres";
          EnvironmentFile = "/run/hydra-primary-fenced";
        };
        script = ''
          set -eu
          promoted=$(${postgres}/bin/psql -XAtq -v ON_ERROR_STOP=1 \
            -v cluster="$CLUSTER" -v cutoff="$CUTOFF" <<'SQL'
          SELECT CASE WHEN pg_is_in_recovery()
              AND (SELECT system_identifier FROM pg_control_system()) = :'cluster'::bigint
              AND (SELECT timeline_id FROM pg_control_checkpoint()) = 1
              AND current_setting('recovery_target_timeline') = 'current'
              AND pg_last_wal_replay_lsn() >= :'cutoff'::pg_lsn
            THEN pg_promote(true, 30) ELSE false END;
          SQL
          )
          test "$promoted" = t
        '';
      };
      systemd.services.hydra-seed-standby = lib.mkIf (!isPrimary) {
        unitConfig.ConditionPathExists = "!${data}/PG_VERSION";
        serviceConfig = {
          Type = "oneshot";
          User = "postgres";
          Group = "postgres";
          StateDirectory = "postgresql postgresql/${postgres.psqlSchema}";
          StateDirectoryMode = "0700";
          ExecStart = utils.escapeSystemdExecArgs [
            "${postgres}/bin/pg_basebackup"
            "--pgdata=${data}"
            "--wal-method=stream"
            "--checkpoint=fast"
            "--write-recovery-conf"
            "--no-password"
            "--dbname=host=${primary} user=hydra_replication application_name=hydra_standby connect_timeout=5"
          ];
        };
      };
    };

  edge =
    local: peer: priority:
    { config, pkgs, ... }:
    let
      serviceFile = pkgs.writeText "hydra-registry.conf" ''
        [registry]
        host=${primary},${standby}
        connect_timeout=2
        target_session_attrs=read-write
        dbname=hydra_registry
        user=hydra_registry
      '';
      registry = hydra.packages.${pkgs.stdenv.hostPlatform.system}.hydra-trigger-registry-postgres;
      listener = pkgs.writeText "hydra-registry.json" (
        builtins.toJSON {
          inherit authority;
          backend = "postgres";
          executable = config.services.hydra-ha.psql;
          postgres = {
            inherit serviceFile;
            service = "registry";
          };
        }
      );
    in
    {
      options.services.hydra-ha.psql = lib.mkOption {
        type = lib.types.nullOr lib.types.path;
        default = null;
        description = "Optional PostgreSQL client override for fault injection.";
      };
      config = {
        assertions = [
          {
            assertion =
              lib.all (address: builtins.match private address != null) addresses && lib.allUnique addresses;
            message = "Hydra HA requires five distinct private IPv4 addresses.";
          }
        ];
        networking.firewall.interfaces.${interface}.allowedTCPPorts = [ 50081 ];
        systemd.services.hydra-registry = {
          wantedBy = [ "multi-user.target" ];
          after = [ "network-online.target" ];
          wants = [ "network-online.target" ];
          unitConfig.StartLimitIntervalSec = 0;
          serviceConfig = {
            DynamicUser = true;
            RuntimeDirectory = "hydra-registry";
            ExecStart = "${lib.getExe registry} ${listener} 127.0.0.1:50080";
            Restart = "on-failure";
            RestartSec = "3s";
          };
        };
        services.haproxy = {
          enable = true;
          config = ''
            defaults
              mode http
              timeout connect 2s
              timeout client 60s
              timeout server 60s
              retries 0
            frontend registry_rpc
              bind :50081 proto h2
              default_backend registry
            backend registry
              server local 127.0.0.1:50080 proto h2 check inter 200ms on-marked-down shutdown-sessions
          '';
        };
        users.groups.hydra-vrrp = { };
        users.users.hydra-vrrp = {
          isSystemUser = true;
          group = "hydra-vrrp";
        };
        services.keepalived = {
          enable = true;
          openFirewall = true;
          enableScriptSecurity = true;
          vrrpScripts.registry = {
            user = "hydra-vrrp";
            script = toString (
              pkgs.writeShellScript "hydra-registry-active" ''
                ${pkgs.systemd}/bin/systemctl is-active --quiet hydra-registry.service &&
                  ${pkgs.systemd}/bin/systemctl is-active --quiet haproxy.service
              ''
            );
            rise = 2;
            fall = 2;
          };
          vrrpInstances.hydra = {
            inherit priority interface;
            virtualRouterId = routerId;
            unicastSrcIp = local;
            unicastPeers = [ peer ];
            virtualIps = [ { addr = "${virtualIP}/32"; } ];
            trackScripts = [ "registry" ];
          };
        };
      };
    };
in
{
  primary = database true;
  standby = database false;
  first = edge first second 150;
  second = edge second first 100;
}

# Dedicated PostgreSQL 17 pair for one operator-controlled handoff.
{
  lib,
  primary,
  standby,
  interface,
  name,
  applicationHBA,
  bootstrap,
}:
let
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
          ${applicationHBA}
          ${lib.optionalString isPrimary "host replication hydra_replication ${standby}/32 trust"}
        '';
        initialScript = lib.mkIf isPrimary (
          pkgs.writeText "hydra-${name}.sql" ''
            \set ON_ERROR_STOP on
            CREATE ROLE hydra_replication WITH REPLICATION LOGIN;
            ${bootstrap}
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
in
{
  primary = database true;
  standby = database false;
}

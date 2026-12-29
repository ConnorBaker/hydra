{
  system,
  nixpkgs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  postgresql = pkgs.postgresql;
  databaseName = "hydra_completion";
  replicationUser = "hydra_replication";
  standbyName = "hydra_standby";
  # Suppress only the first successful resolution. psql has already
  # completed COMMIT, but the Lean store has received no result.
  holdResolution = pkgs.writeShellScript "hold-resolution-reply" ''
    set -eu
    result=$("${postgresql}/bin/psql" "$@")
    if [[ "$result" == $'committed\nhydra-journal-committed' ]]; then
      printf '%s\n' committed > /run/resolution.committed
      IFS= read -r _ < /run/resolution.gate
    fi
    printf '%s\n' "$result"
  '';
  postgresNode =
    { lib, ... }:
    {
      networking.firewall.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        package = postgresql;
        enableTCPIP = true;
        settings.synchronous_commit = "on";
        settings.wal_level = "replica";
        # The isolated guest network uses fixture roles with trust authentication.
        authentication = lib.mkForce ''
          local all all peer
          host ${databaseName} ${databaseName} samenet trust
          host replication ${replicationUser} samenet trust
        '';
      };
    };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-completion-failover";

  nodes.primary = {
    imports = [ postgresNode ];
    services.postgresql = {
      initialScript = pkgs.writeText "completion-failover-role.sql" ''
        CREATE ROLE ${replicationUser} WITH REPLICATION LOGIN;
      '';
      ensureDatabases = [ databaseName ];
      ensureUsers = [
        {
          name = databaseName;
          ensureDBOwnership = true;
        }
      ];
    };
  };

  nodes.replica =
    { lib, ... }:
    {
      imports = [ postgresNode ];
      # The test installs the physical base backup before starting PostgreSQL.
      systemd.targets.postgresql.wantedBy = lib.mkForce [ ];
    };

  nodes.controller.virtualisation = {
    memorySize = 2048;
    additionalPaths = [
      leanPrograms.hydra-check-suite
      postgresql
    ];
  };

  testScript = { nodes, ... }: ''
    import shlex
    from datetime import timedelta

    start_all()
    primary.wait_for_unit("postgresql-setup.service")

    pg = "${postgresql}/bin"
    replica_data = "${nodes.replica.services.postgresql.dataDir}"
    as_postgres = ["${pkgs.util-linux}/bin/runuser", "-u", "postgres", "--"]
    timeout = timedelta(seconds=45)

    def admin_command(statement):
        return shlex.join([
            *as_postgres, f"{pg}/psql", "--no-psqlrc", "--no-password", "--quiet",
            "--tuples-only", "--no-align", "--set", "ON_ERROR_STOP=1", "--dbname", "postgres",
            "--command", statement,
        ])

    def admin(node, statement):
        return node.succeed(admin_command(statement), timeout=timeout).strip()

    def wait_for_query(node, statement, *, deadline=timeout):
        node.wait_until_succeeds(f'test "$({admin_command(statement)})" = t', timeout=deadline)

    def history_command(host, subject, *args, client=None):
        return [
            "${pkgs.coreutils}/bin/env", f"PGHOST={host}", "PGDATABASE=${databaseName}",
            "PGUSER=${databaseName}", "PGCONNECT_TIMEOUT=5",
            "${pkgs.lib.getExe leanPrograms.hydra-check-suite}", "completion-history", subject, "postgres", client or f"{pg}/psql", *args,
        ]

    with subtest("Start an independent named synchronous standby"):
        replica.wait_until_succeeds(f"{pg}/pg_isready --host=primary --timeout=2", timeout=timeout)
        replica.succeed(shlex.join([
            "${pkgs.coreutils}/bin/install", "-d", "-o", "postgres", "-g", "postgres", "-m", "0700", replica_data,
        ]))
        replica.succeed(shlex.join([
            *as_postgres, f"{pg}/pg_basebackup", "--pgdata", replica_data, "--wal-method=stream",
            "--checkpoint=fast", "--verbose", "--write-recovery-conf", "--no-password", "--dbname",
            "host=primary user=${replicationUser} application_name=${standbyName} connect_timeout=5",
        ]), timeout=timeout)
        replica.succeed("systemctl start postgresql.target", timeout=timeout)
        replica.wait_for_unit("postgresql-setup.service", timeout=timeout)
        assert admin(replica, "SELECT pg_is_in_recovery()") == "t"
        # Set the old writer's synchronous standby after creating the base backup.
        admin(primary, "ALTER SYSTEM SET synchronous_standby_names TO 'FIRST 1 (${standbyName})'")
        assert admin(primary, "SELECT pg_reload_conf()") == "t"
        wait_for_query(primary, (
            "SELECT EXISTS (SELECT FROM pg_stat_replication WHERE application_name = '${standbyName}' "
            "AND state = 'streaming' AND sync_state = 'sync')"
        ))

    with subtest("Acknowledge a Hydra write after synchronous flush with replay paused"):
        marker = "/run/hydra-failover.committed"
        gate = "/run/hydra-failover.reply"
        controller.succeed(f"printf 'reply\n' > {gate}", timeout=timeout)
        prepare = shlex.join(history_command("primary", "discovery", "prepare", marker, gate))
        reply = controller.succeed(prepare, timeout=timeout)
        assert reply.strip() == "grant discovery fixture ready", reply
        prepare = shlex.join(history_command("primary", "report-journal", "prepare"))
        reply = controller.succeed(prepare, timeout=timeout)
        assert reply.strip() == "evaluator journal fixture ready", reply

        seal_application = "hydra-failover-seal"
        seal_unit = f"{seal_application}.service"
        seal_ready = "/run/hydra-seal.ready"
        seal_gate = "/run/hydra-seal.gate"
        seal_reply = "/run/hydra-seal.reply"
        seal_deadline = timedelta(seconds=15)
        controller.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", seal_gate]), timeout=timeout)
        controller.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", f"--unit={seal_unit}", "--property=Type=exec",
            "--property=RuntimeMaxSec=70s", "--property=RemainAfterExit=yes",
            f"--property=StandardOutput=append:{seal_reply}",
            *history_command("primary", "report-journal", "seal", seal_ready, seal_gate),
        ]), timeout=timeout)
        controller.wait_until_succeeds(f"test -s {seal_ready}", timeout=timeout)
        seal_writer = (f"application_name = '{seal_application}' AND datname = '${databaseName}' "
                       "AND usename = '${databaseName}' AND backend_type = 'client backend'")
        assert admin(primary, f"SELECT EXISTS (SELECT FROM pg_stat_activity WHERE {seal_writer})") == "t"

        admin(replica, "SELECT pg_wal_replay_pause()")
        wait_for_query(replica, "SELECT pg_get_wal_replay_pause_state() = 'paused'")
        receiver = int(admin(replica, "SELECT pid FROM pg_stat_wal_receiver WHERE status = 'streaming'"))
        assert receiver > 1, receiver
        replica.succeed(f"kill -STOP {receiver}", timeout=seal_deadline)
        try:
            stopped = shlex.join([
                "${pkgs.gawk}/bin/awk", '$1 == "State:" { print $2 }', f"/proc/{receiver}/status",
            ])
            replica.wait_until_succeeds(f'test "$({stopped})" = T', timeout=seal_deadline)
            controller.succeed(f"printf 'seal\n' > {seal_gate}", timeout=seal_deadline)
            wait_for_query(primary, (
                "SELECT EXISTS (SELECT FROM pg_stat_activity "
                f"WHERE {seal_writer} AND query LIKE 'COMMIT%' "
                "AND wait_event_type = 'IPC' AND wait_event = 'SyncRep')"
            ), deadline=seal_deadline)
            controller.succeed(f"systemctl is-active --quiet {seal_unit} && test ! -s {seal_reply}",
                               timeout=seal_deadline)
        finally:
            replica.succeed(f"kill -CONT {receiver}", timeout=seal_deadline)

        controller.wait_until_succeeds(
            f'test "$(systemctl show --property=SubState --value {seal_unit})" = exited && '
            f'test "$(systemctl show --property=ExecMainStatus --value {seal_unit})" = 0 && '
            f'test "$(cat {seal_reply})" = "evaluator journal seal acknowledged"', timeout=seal_deadline,
        )

    with subtest("Expose a committed decision to a second client while the resolver still has no reply"):
        unit = "hydra-resolution.service"
        controller.succeed("${pkgs.coreutils}/bin/mkfifo /run/resolution.gate")
        controller.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", f"--unit={unit}", "--property=Type=exec",
            "--property=RuntimeMaxSec=120s", "--property=StandardOutput=append:/run/resolution.reply",
            *history_command("primary", "prepare", "/run/resolution.seen", gate, client="${holdResolution}"),
        ]), timeout=timeout)
        controller.wait_until_succeeds('test "$(cat /run/resolution.committed)" = committed', timeout=timeout)
        controller.succeed(shlex.join(history_command("primary", "observe")), timeout=timeout)
        no_reply = "test ! -e /run/resolution.seen && test ! -s /run/resolution.reply"
        controller.succeed(f"systemctl is-active --quiet {unit} && {no_reply}", timeout=timeout)
        controller.succeed(f"systemctl kill --kill-whom=all --signal=SIGKILL {unit}", timeout=timeout)
        controller.wait_until_succeeds(
            f"systemctl is-failed --quiet {unit} && "
            f'test "$(systemctl show --property=ExecMainStatus --value {unit})" = 9 && {no_reply}',
            timeout=timeout,
        )
        # Bound the observed decision by a flushed prefix on the standby
        # while the old replay position is still held.
        flushed = admin(primary, "SELECT pg_current_wal_flush_lsn()")
        wait_for_query(replica, (
            f"SELECT pg_last_wal_replay_lsn() < '{flushed}'::pg_lsn AND "
            f"pg_last_wal_receive_lsn() >= '{flushed}'::pg_lsn"
        ))

    with subtest("Fence the old writer and read the acknowledged state on the promoted standby"):
        primary.crash()
        controller.fail(f"{pg}/pg_isready --host=primary --timeout=2", timeout=timeout)
        assert admin(replica, "SELECT pg_get_wal_replay_pause_state()") == "paused"
        assert admin(replica, "SELECT pg_last_wal_replay_lsn() < pg_last_wal_receive_lsn()") == "t"
        admin(replica, "SELECT pg_wal_replay_resume()")
        assert admin(replica, "SELECT pg_promote(true, 30)") == "t"
        assert admin(replica, "SELECT pg_is_in_recovery()") == "f"
        assert admin(replica, "SHOW synchronous_standby_names") == ""
        controller.succeed(shlex.join(history_command("replica", "recover")), timeout=timeout)
        controller.succeed(shlex.join(history_command("replica", "discovery", "resume")), timeout=timeout)
        controller.succeed(shlex.join(history_command("replica", "report-journal", "resume")), timeout=timeout)
  '';
}

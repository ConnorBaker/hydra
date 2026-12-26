{
  system,
  nixpkgs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  postgresql = pkgs.postgresql;
  databaseName = "hydra_completion";
  discoveryDatabase = "hydra_dispatch_recovery";
  databases = [
    databaseName
    discoveryDatabase
  ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-completion-history";

  nodes.controller.virtualisation = {
    memorySize = 2048;
    additionalPaths = [
      leanPrograms.hydra-check-suite
      postgresql
      pkgs.sqlite
    ];
  };

  nodes.contender.virtualisation = {
    memorySize = 2048;
    additionalPaths = [
      leanPrograms.hydra-check-suite
      postgresql
    ];
  };

  nodes.database =
    { lib, ... }:
    {
      networking.firewall.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        package = postgresql;
        enableTCPIP = true;
        ensureDatabases = databases;
        ensureUsers = map (name: {
          inherit name;
          ensureDBOwnership = true;
        }) databases;
        # These test-only roles are reachable on the isolated guest network.
        authentication = lib.mkForce ''
          local all all peer
          host ${databaseName} ${databaseName} samenet trust
          host ${discoveryDatabase} ${discoveryDatabase} samenet trust
        '';
      };
    };

  testScript = ''
    import shlex
    from datetime import timedelta

    boot_deadline = timedelta(seconds=90)
    readiness_deadline = timedelta(seconds=20)
    command_deadline = timedelta(seconds=45)
    barrier_deadline = timedelta(seconds=30)
    verifier = "${pkgs.lib.getExe leanPrograms.hydra-check-suite} completion-history"
    directory = "/var/lib/hydra-completion-test"
    env = "${pkgs.coreutils}/bin/env"
    psql = "${postgresql}/bin/psql"
    postgres_environment = [
        "PGHOST=database", "PGCONNECT_TIMEOUT=5",
        "PGDATABASE=${databaseName}", "PGUSER=${databaseName}",
    ]
    discovery_environment = [
        "PGHOST=database", "PGCONNECT_TIMEOUT=5",
        "PGDATABASE=${discoveryDatabase}", "PGUSER=${discoveryDatabase}",
    ]
    psql_options = [
        "--no-psqlrc", "--no-password", "--quiet", "--no-align",
        "--tuples-only", "--set", "ON_ERROR_STOP=1",
    ]
    controllers = [controller, contender]

    def run(node, command):
        return node.succeed(shlex.join(command), timeout=command_deadline)

    start_all()
    database.wait_for_unit("postgresql-setup.service", timeout=boot_deadline)
    database.wait_for_open_port(5432, timeout=readiness_deadline)
    for node in controllers:
        node.wait_for_unit("multi-user.target", timeout=boot_deadline)
        node.succeed(f"mkdir -p {directory}", timeout=readiness_deadline)
        for environment in [postgres_environment, discovery_environment]:
            probe = shlex.join([env, *environment, psql, *psql_options, "--command", "SELECT 1"])
            node.wait_until_succeeds(
                f'actual=$({probe}) && test "$actual" = 1',
                timeout=readiness_deadline,
            )

    def crash_before_reply(name, command, environment):
        unit = f"hydra-completion-{name}.service"
        marker = f"{directory}/{name}.committed"
        gate = f"{directory}/{name}.gate"
        reply = f"{directory}/{name}.reply"

        run(controller, ["${pkgs.coreutils}/bin/mkfifo", gate])
        run(controller, [
            "${pkgs.systemd}/bin/systemd-run",
            f"--unit={unit}",
            "--property=Type=exec",
            "--property=RuntimeMaxSec=45s",
            f"--property=StandardOutput=append:{reply}",
            *(f"--setenv={setting}" for setting in environment),
            *command, marker, gate,
        ])
        controller.wait_until_succeeds(f"test -e {marker}", timeout=barrier_deadline)
        controller.succeed(f"systemctl is-active --quiet {unit}", timeout=readiness_deadline)
        controller.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {unit}", timeout=readiness_deadline)
        controller.wait_until_succeeds(
            f"systemctl is-failed --quiet {unit} && "
            f'test "$(systemctl show --property=ExecMainStatus --value {unit})" = 9',
            timeout=timedelta(seconds=15),
        )
        controller.succeed(f"test ! -s {reply}", timeout=readiness_deadline)

    def check_recovery(engine, adapter_args, environment):
        crash_before_reply(engine, [*verifier.split(), "prepare", engine, *adapter_args], environment)
        run(controller, [
            env, *environment,
            *verifier.split(), "recover", engine, *adapter_args,
        ])

    with subtest("Recover from controller failure using remote PostgreSQL"):
        check_recovery("postgres", [psql], postgres_environment)

    with subtest("Recover from controller failure using SQLite"):
        check_recovery("sqlite", ["${pkgs.sqlite}/bin/sqlite3", f"{directory}/history.sqlite"], [])

    def guarded(operation, *args):
        return [env, *postgres_environment, *verifier.split(), operation, psql, *args]

    sql_client = [env, *postgres_environment, psql, *psql_options]
    assignment_query = "WITH granted AS"
    resolution_query = "SELECT hydra_completion.resolve_authorized_request"

    def wait_for_sql(query):
        command = shlex.join([*sql_client, "--command", query])
        controller.wait_until_succeeds(
            f'actual=$({command}) && test "$actual" = 1',
            timeout=barrier_deadline,
        )

    def wait_for_clean_exit(node, unit):
        node.wait_until_succeeds(
            f'case "$(systemctl show --property=SubState --value {unit})" '
            "in exited|failed) true ;; *) false ;; esac",
            timeout=barrier_deadline,
        )
        result = run(node, [
            "systemctl", "show", "--property=Result", "--property=ExecMainCode",
            "--property=ExecMainStatus", unit,
        ])
        assert set(result.splitlines()) == {"Result=success", "ExecMainCode=1", "ExecMainStatus=0"}, (unit, result)

    def race_on_row(label, request, generation, calls, table="authorized_requests"):
        release = f"{directory}/{label}.release"
        run(controller, ["${pkgs.coreutils}/bin/mkfifo", release])
        lock = (
            f"BEGIN; SELECT request_id FROM hydra_completion.{table} "
            f"WHERE request_id = {request} AND generation = {generation} FOR UPDATE;"
        )
        lock_client = shlex.join([*sql_client, "--file", "-"])
        hold = (
            f"{{ printf '%s\n' {shlex.quote(lock)}; "
            f"${pkgs.coreutils}/bin/cat {shlex.quote(release)}; printf '%s\n' 'COMMIT;'; }} "
            f"| {lock_client}"
        )
        holder = f"hydra-{label}-lock"
        holder_unit = f"{holder}.service"
        run(controller, [
            "${pkgs.systemd}/bin/systemd-run", f"--unit={holder_unit}",
            "--property=Type=exec", "--property=RemainAfterExit=yes", "--property=RuntimeMaxSec=120s",
            f"--setenv=PGAPPNAME={holder}",
            "${pkgs.bash}/bin/bash", "-e", "-o", "pipefail", "-c", hold,
        ])
        wait_for_sql(
            "SELECT count(*) FROM pg_stat_activity "
            f"WHERE application_name = '{holder}' AND state = 'idle in transaction'"
        )

        reply = f"{directory}/{label}.reply"
        waiters = []
        for index, (node, (command, query)) in enumerate(zip(controllers, calls, strict=True)):
            waiter = f"hydra-{label}-{index}"
            waiter_unit = f"{waiter}.service"
            run(node, [
                "${pkgs.systemd}/bin/systemd-run", f"--unit={waiter_unit}",
                "--property=Type=exec", "--property=RemainAfterExit=yes", "--property=RuntimeMaxSec=100s",
                f"--property=StandardOutput=append:{reply}",
                f"--setenv=PGAPPNAME={waiter}",
                *command,
            ])
            waiters.append((node, waiter_unit))
            waiting = (
                "SELECT count(*) FROM pg_stat_activity AS waiter "
                f"WHERE application_name = '{waiter}' "
                f"AND wait_event_type = 'Lock' AND query LIKE '%{query}%'"
            )
            if index == 1:
                # Wait for PostgreSQL to observe the second call queued behind the first call.
                waiting += (
                    " AND EXISTS (SELECT FROM pg_stat_activity AS predecessor "
                    f"WHERE predecessor.application_name = 'hydra-{label}-0' "
                    "AND predecessor.pid = ANY(pg_blocking_pids(waiter.pid)))"
                )
            wait_for_sql(waiting)
        run(controller, [
            "${pkgs.coreutils}/bin/timeout", "--kill-after=2s", "10s",
            "${pkgs.bash}/bin/bash", "-c", "printf '\n' > \"$1\"", "release", release,
        ])

        wait_for_clean_exit(controller, holder_unit)
        for node, unit in waiters:
            wait_for_clean_exit(node, unit)
        return [run(node, ["${pkgs.coreutils}/bin/cat", reply]) for node, _ in waiters]

    with subtest("Independent controllers compete for completion authority"):
        run(controller, guarded("guarded-initialize"))
        replies = race_on_row(
            "guarded-contend", 18446744073709551615, 18446744073709551615,
            [(guarded("guarded-contend"), assignment_query)] * 2,
        )
        assert sorted(replies) == ["granted\n", "refused\n"], replies
        run(controller, guarded("guarded-stale"))
        run(controllers[replies.index("granted\n")], guarded("guarded-commit"))
        run(controllers[replies.index("refused\n")], guarded("guarded-recover"))

    with subtest("Replacement queued before resolution invalidates the old assignment"):
        replies = race_on_row("assign-first", 0, 1, [
            (guarded("guarded-race-assign", "1"), assignment_query),
            (guarded("guarded-race-resolve", "1"), resolution_query),
        ])
        assert replies == ["granted\n", "stale\n"], replies

    with subtest("Resolution queued before replacement fixes the decision"):
        replies = race_on_row("resolve-first", 0, 2, [
            (guarded("guarded-race-resolve", "2"), resolution_query),
            (guarded("guarded-race-assign", "2"), assignment_query),
        ])
        assert replies == ["committed\n", "refused\n"], replies
        run(contender, guarded("guarded-race-recover"))

    def recoverable(engine, adapter_args, *command):
        return [*verifier.split(), "recoverable", engine, *adapter_args, *command]

    def verify_reopened_grant(engine, adapter_args, environment):
        crash_before_reply(f"recoverable-{engine}", recoverable(engine, adapter_args, "prepare"), environment)
        # The recovery command checks the dispatch before replaying the lost reply.
        run(controller, [env, *environment, *recoverable(engine, adapter_args, "reopen")])

    with subtest("Recover a lost grant and contest its replacement on PostgreSQL"):
        verify_reopened_grant("postgres", [psql], postgres_environment)
        grant_query = "SELECT hydra_completion.record_grant_request"
        calls = [
            ([env, *postgres_environment, *recoverable("postgres", [psql], "contend", side)], grant_query)
            for side in ["left", "right"]
        ]
        replies = race_on_row(
            "recoverable-replace", 18446744073709551615, 18446744073709551615, calls,
            table="recoverable_requests",
        )
        assert replies == ["granted\n", "refused\n"], replies
        run(contender, [
            env, *postgres_environment, *recoverable("postgres", [psql], "finish", "left"),
        ])

    with subtest("Recover a lost grant and contest its replacement on SQLite"):
        args = ["${pkgs.sqlite}/bin/sqlite3", f"{directory}/recoverable.sqlite"]
        verify_reopened_grant("sqlite", args, [])
        reply = run(controller, recoverable("sqlite", args, "race"))
        assert reply in ("left\n", "right\n"), reply
        run(controller, recoverable("sqlite", args, "finish", reply.removesuffix("\n")))

    def check_dispatch_discovery(engine, adapter_args, environment, reader):
        command = [*verifier.split(), "discovery", engine, *adapter_args]
        crash_before_reply(f"discovery-{engine}", [*command, "prepare"], environment)
        run(reader, [env, *environment, *command, "reopen"])

    with subtest("Discover pending grants from a fresh PostgreSQL controller"):
        check_dispatch_discovery("postgres", [psql], discovery_environment, contender)

    with subtest("Discover pending grants from a fresh SQLite controller process"):
        check_dispatch_discovery("sqlite", ["${pkgs.sqlite}/bin/sqlite3", f"{directory}/discovery.sqlite"], [], controller)
  '';
}

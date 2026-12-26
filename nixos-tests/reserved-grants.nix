{
  system,
  nixpkgs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  postgresql = pkgs.postgresql;
  oneSlot = "hydra_reserved_one";
  twoSlots = "hydra_reserved_two";
  visibility = "hydra_reserved_visibility";
  databases = [
    oneSlot
    twoSlots
    visibility
  ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-reserved-grants";

  nodes.controller.virtualisation.memorySize = 2048;
  nodes.contender.virtualisation.memorySize = 2048;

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
        authentication = lib.mkForce ''
          local all all peer
          host ${oneSlot} ${oneSlot} samenet trust
          host ${twoSlots} ${twoSlots} samenet trust
          host ${visibility} ${visibility} samenet trust
        '';
      };
    };

  testScript = ''
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=30)
    directory = "/var/lib/hydra-reserved-grants"
    verifier = "${pkgs.lib.getExe leanPrograms.hydra-check-suite}"
    env = "${pkgs.coreutils}/bin/env"
    psql = "${postgresql}/bin/psql"
    single = ["PGHOST=database", "PGDATABASE=${oneSlot}", "PGUSER=${oneSlot}"]
    larger = ["PGHOST=database", "PGDATABASE=${twoSlots}", "PGUSER=${twoSlots}"]
    visibility = ["PGHOST=database", "PGDATABASE=${visibility}", "PGUSER=${visibility}"]
    postgres = [verifier, "reserved-grants", "postgres", psql]
    sqlite = [verifier, "reserved-grants", "sqlite", "${pkgs.sqlite}/bin/sqlite3"]

    database.wait_for_unit("postgresql-setup.service")
    database.wait_for_open_port(5432)
    for node in [controller, contender]:
        node.succeed(f"install -d {directory}")

    def launch(node, name, command, environment, output):
        node.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", f"--unit={name}.service", "--property=Type=exec",
            "--property=RuntimeMaxSec=75s", f"--property=StandardOutput=append:{output}",
            *(f"--setenv={setting}" for setting in environment), *command,
        ]))

    def kill_before_reply(node, name, command, environment):
        marker, gate, reply = [f"{directory}/{name}.{suffix}" for suffix in ("committed", "gate", "reply")]
        node.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", gate]))
        launch(node, name, [*command, marker, gate], environment, reply)
        node.wait_until_succeeds(f"test -s {marker}", timeout=timeout)
        node.succeed(f"systemctl is-active --quiet {name}.service")
        node.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service")
        node.wait_until_succeeds(
            f"systemctl is-failed --quiet {name}.service && "
            f'test "$(systemctl show --property=ExecMainStatus --value {name}.service)" = 9',
            timeout=timeout,
        )
        node.succeed(f"test ! -s {reply}")

    def sql(environment):
        return [env, *environment, psql, "--no-psqlrc", "--no-password", "--quiet", "--no-align",
                "--tuples-only", "--set", "ON_ERROR_STOP=1"]

    def wait_for_sql(statement, environment=single):
        command = shlex.join([*sql(environment), "--command", statement])
        controller.wait_until_succeeds(f'test "$({command})" = 1', timeout=timeout)

    def hold_transaction(name, environment, statement):
        release = f"{directory}/{name}.release"
        controller.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", release]))
        wait = (
            f"{{ printf '%s\n' {shlex.quote(statement)}; ${pkgs.coreutils}/bin/cat {release}; "
            f"printf '%s\n' 'COMMIT;'; }} | {shlex.join([*sql(environment), '--file', '-'])}"
        )
        launch(controller, name, ["${pkgs.bash}/bin/bash", "-c", wait],
               [f"PGAPPNAME={name}"], f"{directory}/{name}.log")
        wait_for_sql("SELECT count(*) FROM pg_stat_activity "
                     f"WHERE application_name = '{name}' AND state = 'idle in transaction'", environment)
        return release

    def verify_postgres_receipt_visibility():
        controller.succeed(shlex.join([env, *visibility, *postgres, "seed"]), timeout=timeout)
        install_gate = """
          CREATE FUNCTION hydra_reserved_completion.fixture_pause_slot_grant() RETURNS trigger
          LANGUAGE plpgsql AS $fixture$
          BEGIN
            IF NOT NEW.held OR NOT EXISTS (
              SELECT 1 FROM hydra_reserved_completion.recoverable_grants AS receipt
              WHERE (receipt.request_id, receipt.generation, receipt.operation) =
                (NEW.request_id, NEW.generation, NEW.operation)
                AND receipt.assignment = 0
            ) THEN
              RAISE EXCEPTION 'visibility gate requires a newly inserted grant and hold';
            END IF;
            PERFORM pg_advisory_xact_lock(913, 482);
            RETURN NEW;
          END;
          $fixture$;
          CREATE TRIGGER fixture_pause_slot_grant AFTER INSERT ON hydra_reserved_completion.slot_grants
          FOR EACH ROW EXECUTE FUNCTION hydra_reserved_completion.fixture_pause_slot_grant();
        """
        controller.succeed(shlex.join([*sql(visibility), "--command", install_gate]), timeout=timeout)

        reader = "reserved-visibility-reader"
        writer = "reserved-visibility-writer"
        ready, lookup, snapshot = [f"{directory}/{reader}.{suffix}" for suffix in ("ready", "gate", "reply")]
        contender.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", lookup]))
        launch(contender, reader, [*postgres, "observe-uncommitted", ready, lookup],
               [*visibility, "PGOPTIONS=-c statement_timeout=5000 -c lock_timeout=5000"], snapshot)
        contender.wait_until_succeeds(f"test -s {ready}", timeout=timeout)

        ready, submit, reply = [f"{directory}/{writer}.{suffix}" for suffix in ("ready", "gate", "reply")]
        controller.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", submit]))
        launch(controller, writer, [*postgres, "contend", "left", ready, submit],
               [*visibility, f"PGAPPNAME={writer}"], reply)
        controller.wait_until_succeeds(f"test -s {ready}", timeout=timeout)
        release = hold_transaction("reserved-commit-gate", visibility,
                                   "BEGIN; SELECT pg_advisory_xact_lock(913, 482);")
        controller.succeed(f"printf 'continue\n' > {submit}", timeout=timeout)
        blocked_writer = ("SELECT count(*) FROM pg_stat_activity "
                          f"WHERE application_name = '{writer}' AND wait_event = 'advisory' "
                          "AND query LIKE '%SELECT hydra_reserved_completion.reserve_slot_grant%'")
        # The trigger waits only after the actual grant transaction has inserted both rows.
        wait_for_sql(blocked_writer, visibility)
        contender.succeed(f"printf 'continue\n' > {lookup}", timeout=timeout)
        contender.wait_until_succeeds(f'test "$(cat {snapshot})" = absent', timeout=timeout)
        wait_for_sql(blocked_writer, visibility)
        controller.succeed(f"test ! -s {reply}")
        controller.succeed(f"printf '\n' > {release}", timeout=timeout)
        controller.wait_until_succeeds(f'test "$(cat {reply})" = granted', timeout=timeout)
        contender.succeed(shlex.join([env, *visibility, *postgres, "observe-committed", "left"]),
                          timeout=timeout)

    def race_postgres():
        controller.succeed(shlex.join([env, *single, *postgres, "seed"]), timeout=timeout)
        actors = []
        for name, node in [("left", controller), ("right", contender)]:
            marker, gate, reply = [f"{directory}/{name}.{suffix}" for suffix in ("ready", "gate", "reply")]
            app = f"reserved-contender-{name}"
            node.succeed(shlex.join(["${pkgs.coreutils}/bin/mkfifo", gate]))
            launch(node, app, [*postgres, "contend", name, marker, gate], [*single, f"PGAPPNAME={app}"], reply)
            node.wait_until_succeeds(f"test -s {marker}", timeout=timeout)
            actors.append((node, app, gate, reply))

        release = hold_transaction("reserved-pool-lock", single,
                                   "BEGIN; SELECT 1 FROM hydra_reserved_completion.slot_pool "
                                   "WHERE singleton FOR UPDATE;")
        # Both independent controller guests have finished opening the pool and wait on its row lock.
        for node, app, gate, _ in actors:
            node.succeed(f"printf 'continue\n' > {gate}", timeout=timeout)
            wait_for_sql("SELECT count(*) FROM pg_stat_activity "
                         f"WHERE application_name = '{app}' AND wait_event_type = 'Lock' "
                         "AND query LIKE '%SELECT hydra_reserved_completion.reserve_slot_grant%'")
        controller.succeed(f"printf '\n' > {release}", timeout=timeout)
        replies = []
        for node, _, _, reply in actors:
            node.wait_until_succeeds(f"test -s {reply}", timeout=timeout)
            replies.append(node.succeed(f"cat {reply}").strip())
        assert sorted(replies) == ["granted", "refused"], replies
        return ["left", "right"][replies.index("granted")]

    def settle_and_retry(command, environment, winner, reader, name):
        controller.succeed(shlex.join([env, *environment, *command, "settle-winner", winner]), timeout=timeout)
        kill_before_reply(controller, name, [*command, "lose-retry", winner], environment)
        reader.succeed(shlex.join([env, *environment, *command, "recover-retry", winner]), timeout=timeout)

    with subtest("Read absent until the inserted PostgreSQL receipt and hold commit"):
        verify_postgres_receipt_visibility()

    with subtest("Coordinate one PostgreSQL slot across controller guests and recover a lost grant"):
        winner = race_postgres()
        settle_and_retry(postgres, single, winner, contender, "postgres-retry")

    with subtest("Coordinate one SQLite slot across independent connections and recover a lost grant"):
        command = [*sqlite, f"{directory}/one.sqlite"]
        controller.succeed(shlex.join([*command, "seed"]), timeout=timeout)
        winner = controller.succeed(shlex.join([*command, "race"]), timeout=timeout).strip()
        settle_and_retry(command, [], winner, controller, "sqlite-retry")

    with subtest("Reopen settled pending authority across PostgreSQL controller guests"):
        controller.succeed(shlex.join([env, *larger, *postgres, "takeover"]), timeout=timeout)
        contender.succeed(shlex.join([env, *larger, *postgres, "reopen-settled"]), timeout=timeout)

    with subtest("Reopen settled pending authority from a new SQLite controller process"):
        command = [*sqlite, f"{directory}/two.sqlite"]
        controller.succeed(shlex.join([*command, "takeover"]), timeout=timeout)
        controller.succeed(shlex.join([*command, "reopen-settled"]), timeout=timeout)
  '';
}

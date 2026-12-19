"""Exercise a Lean promotion coordinator against isolated PostgreSQL clusters."""

import json
import os
import sqlite3
import subprocess
import sys
import tempfile
import time
from contextlib import closing
from pathlib import Path


ROLE = "hydra_fixture_writer"
HBA_FENCE = f"local all {ROLE} reject\n"
OLD = "primary"
NEW = "replica"


def pg(spec, tool, *args, check=True):
    return subprocess.run(
        [str(Path(spec["pg"]) / tool), *map(str, args)],
        check=check, text=True, capture_output=True, timeout=25,
    )


def psql_args(spec, writer, role):
    return [
        "--no-psqlrc", "--no-password", "--quiet", "--tuples-only", "--no-align",
        "--set=ON_ERROR_STOP=1", "--dbname=postgres", "--username", role,
        "--host", Path(spec["root"]) / f"{writer}-socket", "--port=5432",
    ]


def sql(spec, writer, statement, role="postgres", check=True):
    return pg(spec, "psql", *psql_args(spec, writer, role), "--command", statement, check=check)


def query(spec, writer, statement):
    return sql(spec, writer, statement).stdout.strip()


def wait_for(description, condition):
    deadline = time.monotonic() + 20
    while time.monotonic() < deadline:
        if condition():
            return
        time.sleep(0.05)
    raise AssertionError(f"timed out waiting for {description}")


def lsn(value):
    high, low = value.split("/")
    return (int(high, 16) << 32) | int(low, 16)


def activation_count(spec):
    with closing(sqlite3.connect(Path(spec["root"]) / "physical.sqlite")) as db:
        return db.execute("SELECT activations FROM fixture").fetchone()[0]


def install_fence(spec):
    data = Path(spec["root"]) / OLD
    hba = data / "pg_hba.conf"
    rules = hba.read_text()
    if not rules.startswith(HBA_FENCE):
        with tempfile.NamedTemporaryFile("w", dir=data, prefix="fixture-hba-", delete=False) as stage:
            stage.write(HBA_FENCE)
            stage.write(rules)
            stage.flush()
            os.fsync(stage.fileno())
        os.replace(stage.name, hba)
    fd = os.open(data, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

    assert query(spec, OLD, "SELECT pg_reload_conf()") == "t"

    def fresh_client_rejected():
        rejected = sql(spec, OLD, "SELECT 1", ROLE, check=False)
        return rejected.returncode != 0 and "pg_hba.conf rejects connection" in rejected.stderr

    wait_for("fresh old-writer sessions to be fenced", fresh_client_rejected)
    assert query(spec, OLD, f"""
        SELECT COALESCE(bool_and(pg_terminate_backend(pid, 5000)), true)
          FROM pg_stat_activity WHERE usename = '{ROLE}'
    """) == "t"
    assert query(spec, OLD, f"SELECT count(*) FROM pg_stat_activity WHERE usename = '{ROLE}'") == "0"
    # The fixture controls every write. This watermark covers the additional
    # acknowledgement allowed before closing the old role's admission.
    return spec["fence_position"]


def activate(spec):
    with closing(sqlite3.connect(Path(spec["root"]) / "physical.sqlite")) as db, db:
        db.execute("BEGIN IMMEDIATE")
        if query(spec, NEW, "SELECT pg_is_in_recovery()") == "t":
            assert query(spec, NEW, "SELECT pg_promote(true, 10)") == "t"
            assert query(spec, NEW, "SELECT pg_is_in_recovery()") == "f"
            db.execute("UPDATE fixture SET activations = activations + 1")
            # The state changed while the caller lost the role confirmation.
            return "uncertain"
        assert db.execute("SELECT activations FROM fixture").fetchone() == (1,)
        return lsn(query(spec, NEW, "SELECT pg_last_wal_replay_lsn()"))


def callback(action, spec_path, request):
    spec = json.loads(Path(spec_path).read_text())
    assert json.loads(request) == {
        "scope": "fixture", "operation": "postgres-failover",
        "expected": {"writer": OLD, "epoch": 0}, "candidate": {"writer": NEW, "epoch": 1},
        "watermark": {"lineage": spec["lineage"], "offset": spec["position"]},
    }
    if action == "fence":
        print(install_fence(spec))
    elif action == "replay":
        role = "standby" if query(spec, NEW, "SELECT pg_is_in_recovery()") == "t" else "writer"
        if role == "writer":
            assert activation_count(spec) == 1
        print(f"{role} {lsn(query(spec, NEW, 'SELECT pg_last_wal_replay_lsn()'))}")
    elif action == "activate":
        print(activate(spec))
    else:
        raise ValueError(f"unsupported fixture action: {action}")


def setup_server(spec, name):
    root = Path(spec["root"])
    socket_dir = root / f"{name}-socket"
    socket_dir.mkdir(exist_ok=True)
    data = root / name
    with (data / "postgresql.conf").open("a") as config:
        config.write(f"\nlisten_addresses = ''\nunix_socket_directories = '{socket_dir}'\n")
        config.write("port = 5432\n")
    pg(spec, "pg_ctl", "-D", data, "-w", "-t", "15", "-l", root / f"{name}.log", "start")


def setup_primary(spec):
    primary = Path(spec["root"]) / OLD
    pg(spec, "initdb", "--no-locale", "--encoding=UTF8", "--auth=trust", "--username=postgres", "-D", primary)
    setup_server(spec, OLD)
    sql(spec, OLD, f"""
        CREATE ROLE {ROLE} LOGIN;
        CREATE ROLE hydra_fixture_replicator LOGIN REPLICATION;
        CREATE TABLE events (event text PRIMARY KEY);
        GRANT SELECT, INSERT ON events TO {ROLE}
    """)


def start_replica(spec, name, application):
    root = Path(spec["root"])
    standby = root / name
    pg(spec, "pg_basebackup", "--pgdata", standby, "--wal-method=stream", "--checkpoint=fast",
       "--write-recovery-conf", "--no-password", "--dbname",
       f"host='{root / f'{OLD}-socket'}' port=5432 user=hydra_fixture_replicator "
       f"application_name={application} connect_timeout=5")
    with (standby / "postgresql.conf").open("a") as config:
        config.write("\nrecovery_target_timeline = 'current'\n")
    setup_server(spec, name)


def setup_standby(spec):
    start_replica(spec, NEW, "fixture_standby")
    sql(spec, OLD, "ALTER SYSTEM SET synchronous_standby_names TO 'FIRST 1 (fixture_standby)'")
    assert query(spec, OLD, "SELECT pg_reload_conf()") == "t"
    wait_for("synchronous standby", lambda: query(spec, OLD, """
        SELECT EXISTS (SELECT 1 FROM pg_stat_replication
         WHERE application_name = 'fixture_standby' AND state = 'streaming' AND sync_state = 'sync')
    """) == "t")


def stop_servers(spec):
    root = Path(spec["root"])
    for cluster in (root / "sibling", root / NEW, root / OLD):
        if (cluster / "postmaster.pid").exists():
            pg(spec, "pg_ctl", "-D", cluster, "-w", "-t", "12", "-m", "immediate", "stop")


def restart_server(spec, writer):
    root = Path(spec["root"])
    pg(spec, "pg_ctl", "-D", root / writer, "-w", "-t", "15", "-m", "fast",
       "-l", root / f"{writer}.log", "restart")


def print_logs(root):
    for logfile in root.glob("*.log"):
        print(f"{logfile.name}:\n{logfile.read_text()[-6000:]}", file=sys.stderr)


def run_fixture(lean, driver, pg_bin, sqlite, root):
    spec = {"pg": str(Path(pg_bin).resolve()), "sqlite": str(Path(sqlite).resolve()), "root": str(root)}
    primary = root / OLD
    stale = None
    try:
        setup_primary(spec)
        setup_standby(spec)

        sql(spec, OLD, "INSERT INTO events VALUES ('protected')", ROLE)
        cutoff = query(spec, OLD, "SELECT pg_current_wal_flush_lsn()")
        wait_for("reservation WAL applied", lambda: query(spec, NEW,
            f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t")

        spec = {**spec, "position": lsn(cutoff), "lineage": query(spec, OLD,
            "SELECT system_identifier FROM pg_control_system()"), "fence_position": lsn(cutoff)}
        assert query(spec, NEW, "SELECT system_identifier FROM pg_control_system()") == spec["lineage"]
        spec_path = root / "fixture.json"
        spec_path.write_text(json.dumps(spec))
        with closing(sqlite3.connect(root / "physical.sqlite")) as db, db:
            db.execute("CREATE TABLE fixture (activations INTEGER)")
            db.execute("INSERT INTO fixture VALUES (0)")

        def drive(expectation):
            subprocess.run(
                [lean, "-DwarningAsError=true", "--run", driver, sys.executable,
                 str(Path(__file__).resolve()), str(spec_path), expectation],
                check=True, timeout=35,
            )

        drive("reserve")
        sql(spec, NEW, "SELECT pg_wal_replay_pause()")
        wait_for("paused replay", lambda: query(spec, NEW, "SELECT pg_get_wal_replay_pause_state()") == "paused")
        sql(spec, OLD, "INSERT INTO events VALUES ('late-protected')", ROLE)
        cutoff = query(spec, OLD, "SELECT pg_current_wal_flush_lsn()")
        spec["fence_position"] = lsn(cutoff)
        assert spec["fence_position"] > spec["position"]
        spec_path.write_text(json.dumps(spec))
        wait_for("final protected WAL received", lambda: query(spec, NEW,
            f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}'::pg_lsn") == "t")
        assert query(spec, NEW, f"SELECT pg_last_wal_replay_lsn() < '{cutoff}'::pg_lsn") == "t"
        assert query(spec, NEW, "SELECT string_agg(event, ',') FROM events") == "protected"

        stale = subprocess.Popen(
            [str(Path(spec["pg"]) / "psql"), *map(str, psql_args(spec, OLD, ROLE))],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        stale.stdin.write("BEGIN;\nSELECT 1;\n")
        stale.stdin.flush()
        wait_for("already-open old-writer session", lambda: query(spec, OLD,
            f"SELECT count(*) FROM pg_stat_activity WHERE usename = '{ROLE}' AND state = 'idle in transaction'") == "1")

        drive("replay-behind")
        assert activation_count(spec) == 0
        stale.communicate("INSERT INTO events VALUES ('stale-session');\nCOMMIT;\n", timeout=5)
        assert stale.returncode != 0
        assert query(spec, OLD, "SELECT count(*) FROM events") == "2"

        sql(spec, NEW, "SELECT pg_wal_replay_resume()")
        wait_for("protected WAL applied", lambda: query(spec, NEW,
            f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t")
        drive("activation-uncertain")
        assert activation_count(spec) == 1
        assert query(spec, NEW, "SELECT pg_is_in_recovery()") == "f"
        drive("install-uncertain")
        drive("replay-receipt")
        assert activation_count(spec) == 1

        pg(spec, "pg_ctl", "-D", primary, "-w", "-t", "15", "-m", "fast", "-l", root / f"{OLD}.log", "restart")
        assert query(spec, OLD, "SELECT pg_is_in_recovery()") == "f"
        for statement in ("SELECT count(*) FROM events", "INSERT INTO events VALUES ('stale')"):
            denied = sql(spec, OLD, statement, ROLE, check=False)
            assert denied.returncode != 0 and "pg_hba.conf rejects connection" in denied.stderr
        for writer in (OLD, NEW):
            assert query(spec, writer, "SELECT string_agg(event, ',' ORDER BY event) FROM events") == "late-protected,protected"
        sql(spec, NEW, "INSERT INTO events VALUES ('new-writer')", ROLE)
        assert query(spec, NEW, "SELECT count(*) FROM events") == "3"
    except BaseException:
        print_logs(root)
        raise
    finally:
        if stale is not None and stale.poll() is None:
            stale.terminate()
            stale.wait(timeout=5)
        stop_servers(spec)


def run_cooperative(lean, driver, pg_bin, sqlite, root):
    spec = {"pg": str(Path(pg_bin).resolve()), "root": str(root)}
    client = fence = cached = blocker = activation = staged = None
    management = root / "admin-socket"
    try:
        setup_primary(spec)
        management.symlink_to(f"{OLD}-socket", target_is_directory=True)
        cluster = query(spec, OLD, "SELECT system_identifier FROM pg_control_system()")
        (root / "services.conf").write_text("".join(
            f"[{writer}]\nhost={root / (writer + '-socket')}\ndbname=postgres\nport=5432\nuser=postgres\n"
            for writer in (OLD, NEW)
        ))
        environment = os.environ | {
            "PGHOST": str(root / "wrong-pg-host"),
            "PGSERVICEFILE": str(root / "wrong-service-file"),
        }

        def command(phase):
            return [lean, "-DwarningAsError=true", "--run", driver, phase,
                    str(Path(pg_bin) / "psql"), sqlite, str(root), cluster]

        def drive(phase):
            subprocess.run(command(phase), check=True, timeout=35, env=environment)

        drive("provision")
        sql(spec, OLD, f"""
            ALTER TABLE hydra_authority_gate.routes DROP COLUMN activated_cutoff;
            GRANT USAGE ON SCHEMA hydra_authority_gate TO {ROLE};
            GRANT EXECUTE ON FUNCTION hydra_authority_gate.admit(text, text, numeric) TO {ROLE}
        """)
        start_replica(spec, "sibling", "fixture_sibling")
        setup_standby(spec)
        reader = root / "reader-socket"
        reader.symlink_to(f"{NEW}-socket", target_is_directory=True)
        drive("legacy")
        cached = subprocess.Popen(command("cached"), env=environment, stdin=subprocess.PIPE, text=True)
        # Hold the standby at pending before the resolver loses its answer.
        wait_for("pending read", lambda: (root / "pending-cut").is_file())
        decision = "SELECT state FROM hydra_completion.requests WHERE request_id=19 AND generation=1"
        guarded = "SELECT state FROM hydra_completion.authorized_requests WHERE request_id=19 AND generation=1"
        assert query(spec, NEW, guarded) == "pending"
        wait_for("pending on standby", lambda: query(spec, NEW, decision) == "pending")
        sql(spec, NEW, "SELECT pg_wal_replay_pause()")
        wait_for("paused at pending", lambda: query(
            spec, NEW, "SELECT pg_get_wal_replay_pause_state()") == "paused")
        cached.stdin.write("paused\n")
        cached.stdin.flush()
        bound = root / "read-cut"
        wait_for("insert position after successful read", lambda: bound.is_file() and bound.read_text())
        required = int(bound.read_text())
        assert query(spec, OLD, decision) == "succeeded"
        assert query(spec, OLD, guarded) == "cancelled"
        wait_for("received terminal read cut", lambda: lsn(query(
            spec, NEW, "SELECT pg_last_wal_receive_lsn()")) >= required)
        assert lsn(query(spec, NEW, "SELECT pg_last_wal_replay_lsn()")) < required
        assert query(spec, NEW, decision) == "pending"
        assert query(spec, NEW, guarded) == "pending"
        cached.stdin.write("received\n")
        cached.stdin.flush()
        wait_for("read withheld", lambda: (root / "withheld").is_file())
        wait_for("sibling applied the same bound", lambda: lsn(query(
            spec, "sibling", "SELECT pg_last_wal_replay_lsn()")) >= required)
        assert query(spec, "sibling", decision) == "succeeded"
        reader.unlink()
        reader.symlink_to("sibling-socket", target_is_directory=True)
        cached.stdin.write("sibling\n")
        cached.stdin.flush()
        wait_for("sibling rejected", lambda: (root / "sibling-refused").is_file())
        reader.unlink()
        reader.symlink_to(f"{NEW}-socket", target_is_directory=True)
        cached.stdin.write("restored\n")
        cached.stdin.flush()
        wait_for("still paused", lambda: (root / "still-paused").is_file())
        assert query(spec, NEW, decision) == "pending"
        pg(spec, "pg_ctl", "-D", root / "sibling", "-w", "-t", "12", "-m", "fast", "stop")
        sql(spec, NEW, "SELECT pg_wal_replay_resume()")
        wait_for("applied terminal read cut", lambda: lsn(query(
            spec, NEW, "SELECT pg_last_wal_replay_lsn()")) >= required)
        assert query(spec, NEW, decision) == "succeeded"
        assert query(spec, NEW, guarded) == "cancelled"
        cached.stdin.write("applied\n")
        cached.stdin.flush()
        wait_for("the live client to cache the old route", lambda: (root / "routed-ready").is_file())
        # Loss of the management connection alone leaves the active old
        # database alive and supplies no evidence for redirecting clients.
        management.unlink()
        drive("unreachable")
        cached.stdin.write("withdrawn\n")
        cached.stdin.flush()
        assert query(spec, OLD, "SELECT pg_is_in_recovery()") == "f"
        assert query(spec, NEW, "SELECT pg_is_in_recovery()") == "t"
        management.symlink_to(f"{OLD}-socket", target_is_directory=True)
        sql(spec, NEW, "SELECT pg_wal_replay_pause()")
        wait_for("paused replay", lambda: query(spec, NEW, "SELECT pg_get_wal_replay_pause_state()") == "paused")
        client = subprocess.Popen(
            [str(Path(pg_bin) / "psql"), *map(str, psql_args(spec, OLD, ROLE))],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        guard = "SELECT hydra_authority_gate.admit('fixture', 'primary', 0);"
        client.stdin.write(f"BEGIN ISOLATION LEVEL READ COMMITTED;\n{guard}\n"
                           "INSERT INTO public.events VALUES ('before-fence');\n")
        client.stdin.flush()
        wait_for("an old transaction holding admission", lambda: query(spec, OLD, f"""
            SELECT EXISTS (SELECT 1 FROM pg_stat_activity
             WHERE usename = '{ROLE}' AND state = 'idle in transaction' AND query LIKE 'INSERT%')
        """) == "t")
        fence = subprocess.Popen(command("behind"), env=environment)
        wait_for("the gate close waiting at the admitted transaction", lambda: query(spec, OLD, """
            SELECT EXISTS (SELECT 1 FROM pg_stat_activity WHERE wait_event_type = 'Lock'
             AND query LIKE 'UPDATE hydra_authority_gate.routes SET accepting = false%')
        """) == "t")
        client.stdin.write("COMMIT;\n")
        client.stdin.flush()
        assert fence.wait(timeout=30) == 0
        _, error = client.communicate(f"BEGIN;\n{guard}\nSELECT count(*) FROM public.events;\nCOMMIT;\n", timeout=5)
        assert client.returncode != 0 and "Hydra writer incarnation is closed or stale" in error

        cutoff = query(spec, OLD, "SELECT cutoff::text FROM hydra_authority_gate.routes WHERE scope = 'fixture'")
        wait_for("closed gate WAL received", lambda: query(spec, NEW,
            f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}'::pg_lsn") == "t")
        assert query(spec, NEW, f"SELECT pg_last_wal_replay_lsn() < '{cutoff}'::pg_lsn") == "t"
        management.unlink()
        drive("unreachable")
        # Stop exactly at the sampled offset. The earlier close is visible,
        # while the second transaction that records the cutoff still awaits replay.
        configuration = root / NEW / "postgresql.conf"
        streaming = configuration.read_text()
        configuration.write_text(streaming + f"\nrecovery_target_lsn = '{cutoff}'\n")
        restart_server(spec, NEW)
        wait_for("paused at the cutoff before its record", lambda: query(spec, NEW,
            "SELECT pg_get_wal_replay_pause_state()") == "paused")
        assert query(spec, NEW, f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t"
        assert query(spec, NEW, """
            SELECT fenced_by IS NOT NULL AND cutoff IS NULL
              FROM hydra_authority_gate.routes WHERE scope = 'fixture'
        """) == "t"
        management.symlink_to(f"{OLD}-socket", target_is_directory=True)
        drive("applied-before-record")
        assert query(spec, NEW, "SELECT pg_is_in_recovery()") == "t"
        management.unlink()
        configuration.write_text(streaming)
        restart_server(spec, NEW)
        wait_for("exact closed gate and cutoff applied", lambda: query(spec, NEW,
            "SELECT cutoff::text FROM hydra_authority_gate.routes WHERE scope = 'fixture'") == cutoff)
        drive("wrong-cut")

        # A read lock on the hot standby survives promotion and forces the
        # candidate staging transaction to wait after the physical role switch.
        blocker = subprocess.Popen(
            [str(Path(pg_bin) / "psql"), *map(str, psql_args(spec, NEW, "postgres"))],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        blocker.stdin.write("BEGIN;\nLOCK TABLE hydra_authority_gate.routes IN ACCESS SHARE MODE;\n")
        blocker.stdin.flush()
        wait_for("a candidate table lock", lambda: query(spec, NEW, """
            SELECT EXISTS (SELECT 1 FROM pg_stat_activity
              WHERE state = 'idle in transaction' AND query LIKE 'LOCK TABLE hydra_authority_gate.routes%')
        """) == "t")
        activation = subprocess.Popen(command("staged"), env=environment)
        staging_lock = """
            FROM pg_locks WHERE relation = 'hydra_authority_gate.routes'::regclass
              AND mode = 'AccessExclusiveLock' AND NOT granted
        """
        wait_for("the physical writer waiting to stage its route", lambda: query(spec, NEW,
            f"SELECT EXISTS (SELECT 1 {staging_lock})") == "t")
        assert query(spec, NEW, "SELECT pg_is_in_recovery()") == "f"
        activation.kill()
        activation.wait(timeout=5)
        assert query(spec, NEW, f"SELECT pg_terminate_backend(pid, 5000) {staging_lock}") == "t"
        _, error = blocker.communicate("ROLLBACK;\n", timeout=5)
        assert blocker.returncode == 0, error
        restart_server(spec, NEW)
        assert query(spec, NEW, """
            SELECT fenced_by IS NOT NULL AND activated_by IS NULL
              FROM hydra_authority_gate.routes WHERE scope = 'fixture'
        """) == "t"

        staged = subprocess.Popen(command("staged"), env=environment)
        marker = root / "staged-cutoff"
        wait_for("candidate staged before route publication",
                 lambda: marker.is_file() and marker.read_text() == str(lsn(cutoff)))
        assert staged.poll() is None
        staged.kill()
        staged.wait(timeout=5)
        assert query(spec, NEW, "SELECT pg_is_in_recovery()") == "f"
        restart_server(spec, NEW)
        drive("published")
        restart_server(spec, NEW)
        drive("released")
        cached.stdin.write("released\n")
        cached.stdin.flush()
        wait_for("cached calls rejected by the old writer", lambda: (root / "cached-fenced").is_file())
        restart_server(spec, NEW)
        drive("reopened")
        assert query(spec, NEW, guarded) == "cancelled"
        assert query(spec, OLD, "SELECT cutoff::text FROM hydra_authority_gate.routes WHERE scope = 'fixture'") == cutoff

        restart_server(spec, OLD)
        assert query(spec, OLD, "SELECT pg_is_in_recovery()") == "f"
        cached.communicate("restarted\n", timeout=10)
        assert cached.returncode == 0
        for statement in ("SELECT count(*) FROM public.events", "INSERT INTO public.events VALUES ('stale')"):
            stale = sql(spec, OLD, f"BEGIN; {guard} {statement}; COMMIT", ROLE, check=False)
            assert stale.returncode != 0 and "Hydra writer incarnation is closed or stale" in stale.stderr
    except BaseException:
        print_logs(root)
        raise
    finally:
        for process in (client, fence, cached, blocker, activation, staged):
            if process is not None and process.poll() is None:
                process.terminate()
                process.wait(timeout=5)
        stop_servers(spec)


def routed_publication(data, lean, driver, psql, config, root, nix_bin):
    receiver = f"local?root={root / 'receiver'}&store=/nix/store"
    nix_store = str(Path(nix_bin) / "nix-store")
    subprocess.run([nix_store, "--store", receiver, "--init"], check=True, timeout=10)
    gateway = root / "gateway.json"
    gateway.write_text(json.dumps({
        "tools": {"iets": "/iets", "nix": str(Path(nix_bin) / "nix"), "nixStore": nix_store,
                  "store": "local", "storeDir": "/nix/store"},
        "jobsets": [{"project": "fixture", "name": "build", "source": "current", "evaluationArgs": [],
                     "selections": [{"name": ["job"], "output": "out"}]}],
        "remote": {
            "headlessReconciliation": True,
            "registry": {"backend": "postgres", "executable": psql, "postgresRoute": json.loads(config.read_text())},
            "evaluator": {"authority": "journal", "host": "127.0.0.1", "port": 1, "iets": "/iets"},
            "profiles": [{"project": "fixture", "jobset": "build", "profile": "source"}],
            "evaluationAdmission": {"pool": "evaluation", "slots": 1},
            "reservations": {"pool": "realization", "slots": 1},
            "realizationWorker": {
                "name": "worker", "host": "127.0.0.1", "port": 2,
                "dynamicScope": {"key": "dynamic", "originStore": "local", "targetStore": "local",
                                 "systems": ["x86_64-linux"]},
                "publication": {"sourceStore": "local", "destination": "receiver", "store": receiver,
                                "rootDirectory": str(root / "roots"), "authority": 81},
            },
        },
    }))

    def drive(phase):
        return subprocess.check_output([lean, "-DwarningAsError=true", "--run", driver,
                                        "--routed-publication", phase, gateway], text=True, timeout=35).strip()

    def observe(phase):
        receipt = drive(phase)
        assert receipt and receipt == query(data, OLD, "SELECT invocation FROM hydra_jobset_run_registry.runs")
        policy = query(data, OLD, "SELECT convert_from(binding, 'UTF8') FROM hydra_reserved_evidenced.publication_policy")
        assert json.loads(policy) == json.loads(gateway.read_text())["remote"]["realizationWorker"]["publication"]
        assert (root / "roots").is_dir()
        for schema in ("hydra_reserved_evaluation", "hydra_reserved_evidenced"):
            assert query(data, OLD, f"SELECT count(*) FROM {schema}.slot_grants") == "0"
        return receipt

    drive("controller")
    original = observe("register")
    restart_server(data, OLD)
    assert observe("replay") == original


def run_route_authority(lean, driver, promoter, pg_bin, sqlite, root, nix_bin=None):
    data = {"pg": str(Path(pg_bin).resolve()), "root": str(root)}
    ledger_root = root / "ledger"
    ledger_root.mkdir()
    ledger = data | {"root": str(ledger_root)}
    try:
        setup_primary(data)
        setup_primary(ledger)
        cluster = query(data, OLD, "SELECT system_identifier FROM pg_control_system()")
        setup_standby(ledger)
        route_cluster = query(ledger, OLD, "SELECT system_identifier FROM pg_control_system()")
        services = root / "services.conf"
        sockets = {"old": root / f"{OLD}-socket", "next": root / f"{NEW}-socket"}
        route_hosts = ",".join(str(ledger_root / f"{name}-socket") for name in (OLD, NEW))
        services.write_text("".join(f"[{name}]\nhost={path}\ndbname=postgres\nport=5432\nuser=postgres\n"
                                    for name, path in sockets.items()) +
                            f"[route]\nhost={route_hosts}\ntarget_session_attrs=read-write\n"
                            "dbname=postgres\nport=5432\nuser=postgres\n")
        scope = "independent-route-authority"
        external = {"service": "route", "serviceFile": str(services), "database": "postgres",
                    "systemId": int(route_cluster), "dataSystemId": int(cluster)}
        config = root / "route-config.json"
        config.write_text(json.dumps({"scope": scope, "postgres": external, "writers": [
            {"writer": name, "service": name, "serviceFile": str(services)} for name in ("old", "next")
        ]}))
        plan = root / "promotion.json"
        plan.write_text(json.dumps({"request": {
            "scope": scope, "operation": "exact-handoff",
            "expected": {"writer": "old", "epoch": 0}, "candidate": {"writer": "next", "epoch": 1},
            "watermark": {"lineage": f"postgres:{cluster}", "offset": 0},
        }, "old": f"host='{sockets['old']}' dbname=postgres port=5432 user=postgres",
            "candidate": f"host='{sockets['next']}' dbname=postgres port=5432 user=postgres",
            "systemId": int(cluster), "sourceTimeline": 1, "routeAuthority": external}))
        psql = str(Path(pg_bin) / "psql")

        def drive(phase):
            subprocess.run([lean, "-DwarningAsError=true", "--run", driver, phase,
                            psql, str(root), str(config), cluster],
                           check=True, timeout=35)

        def promote_cli(operation, *extra, check=True):
            return subprocess.run([promoter, psql, sqlite, operation, *map(str, extra), str(plan)],
                                  check=check, capture_output=True, text=True, timeout=35)

        stale_file = root / "invalid-route.sqlite"
        refused = promote_cli("provision", stale_file, check=False)
        assert refused.returncode != 0 and "provide either" in refused.stderr
        assert not stale_file.exists()
        promote_cli("provision")
        if nix_bin is not None:
            routed_publication(data, lean, driver, psql, config, root, nix_bin)
            return
        # Recreate a single-scope legacy installation while the fixture
        # exclusively controls the still-active route, before any client work.
        sql(data, OLD, "DROP INDEX hydra_authority_gate.dedicated_scope")
        drive("prepare")
        setup_standby(data)
        sql(data, NEW, "SELECT pg_wal_replay_pause()")
        wait_for("paused data standby", lambda: query(data, NEW,
            "SELECT pg_get_wal_replay_pause_state()") == "paused")
        drive("enroll")
        counts = """SELECT concat((SELECT count(*) FROM hydra_jobset_run_registry.runs), ':',
                    (SELECT count(*) FROM hydra_realization_registration.bindings))"""
        epoch = "SELECT concat(writer, ':', epoch) FROM hydra_authority_gate.routes WHERE accepting"
        assert query(data, OLD, epoch) == "old:0"
        assert query(data, OLD, counts) == "1:1"
        assert query(data, NEW, counts) == "0:0"
        drive("fence")
        assert query(data, OLD, """
            SELECT scope FROM hydra_authority_gate.routes
            WHERE to_regclass('hydra_authority_gate.dedicated_scope') IS NOT NULL
              AND NOT accepting
        """) == scope
        sql(data, NEW, "SELECT pg_wal_replay_resume()")
        wait_for("the durable cutoff on the data candidate", lambda: query(data, NEW,
            "SELECT COALESCE(bool_and(cutoff IS NOT NULL), false) FROM hydra_authority_gate.routes") == "t")
        pg(data, "pg_ctl", "-D", root / OLD, "-w", "-t", "15", "-m", "fast", "stop")
        assert sql(data, OLD, "SELECT 1", check=False).returncode != 0
        assert query(ledger, OLD, "SELECT 1") == "1"
        sql(ledger, NEW, "SELECT pg_wal_replay_pause()")
        wait_for("paused route standby", lambda: query(ledger, NEW,
            "SELECT pg_get_wal_replay_pause_state()") == "paused")
        drive("publish")
        # Only this fixture writes the route and controls both postmasters.
        # Quiesce at the published prefix, then wait for positive shutdown.
        # libpq's host selection supplies neither exclusion nor durability.
        receipt_sql = "SELECT convert_from(receipt, 'UTF8') FROM hydra_promotion_route.operations"
        original = query(ledger, OLD, receipt_sql)
        cutoff = query(ledger, OLD, "SELECT pg_current_wal_flush_lsn()")
        wait_for("route publication in standby WAL", lambda: query(ledger, NEW,
            f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}'::pg_lsn") == "t")
        pg(ledger, "pg_ctl", "-D", ledger_root / OLD, "-w", "-t", "15", "-m", "immediate", "stop")
        assert sql(ledger, OLD, "SELECT 1", check=False).returncode != 0

        # The pinned direct standby can take over only after applying the cut.
        promote_route = f"""
            SELECT CASE WHEN pg_is_in_recovery()
                AND (SELECT system_identifier FROM pg_control_system()) = {route_cluster}
                AND (SELECT timeline_id FROM pg_control_checkpoint()) = 1
                AND current_setting('recovery_target_timeline') = 'current'
                AND pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn
              THEN pg_promote(true, 10) ELSE false END
        """
        assert query(ledger, NEW, promote_route) == "f"
        assert query(ledger, NEW, "SELECT pg_is_in_recovery()") == "t"
        sql(ledger, NEW, "SELECT pg_wal_replay_resume()")
        wait_for("route publication replay", lambda: query(ledger, NEW,
            f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t")
        standby = promote_cli("promote", check=False)
        assert standby.returncode != 0 and "session is read-only" in standby.stderr

        assert query(ledger, NEW, promote_route) == "t"
        assert query(ledger, NEW, receipt_sql) == original

        drive("before-release")
        assert (root / "published-receipt").read_text() == original
        published = json.loads(original)
        # Discard the first command's response. Observe actual writer
        # admission through a fresh client before retrying the command.
        subprocess.run([promoter, psql, sqlite, "promote", str(plan)],
                       check=True, stdout=subprocess.DEVNULL, timeout=35)
        assert query(data, NEW, epoch) == "next:1"
        drive("recover")
        assert json.loads(promote_cli("promote").stdout) == published
        assert json.loads(promote_cli("promote").stdout) == published

        # Inject a different writable cluster at the retired address. Even
        # with a valid successor available the identity mismatch must surface.
        injected = ledger_root / f"{OLD}-socket" / ".s.PGSQL.5432"
        injected.symlink_to(sockets["next"] / injected.name)
        try:
            wrong = promote_cli("promote", check=False)
            assert wrong.returncode != 0 and "unexpected PostgreSQL system identifier" in wrong.stderr
        finally:
            injected.unlink()

        pg(data, "pg_ctl", "-D", root / OLD, "-w", "-t", "15", "-l", root / f"{OLD}.log", "start")
        # The later trigger is visible only at the successor. Reopening
        # the old endpoint must not let the routed registry serve its copy.
        assert query(data, OLD, counts) == "1:1"
        assert query(data, NEW, counts) == "2:1"
        drive("stale")
        drive("withdraw-again")
        # The historical receipt is independent of present writer admission.
        assert json.loads(promote_cli("promote").stdout) == published
        drive("historical")
    except BaseException:
        print_logs(root)
        print_logs(ledger_root)
        raise
    finally:
        stop_servers(data)
        stop_servers(ledger)


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "callback":
        callback(*sys.argv[2:])
    elif len(sys.argv) == 6 and sys.argv[1] == "cooperative":
        with tempfile.TemporaryDirectory(prefix="pgg-", dir=os.environ["TMPDIR"]) as work:
            run_cooperative(*sys.argv[2:], Path(work).resolve())
        print("PostgreSQL gate, standby identity on retry, applied cutoff recovery, and stale managed reads on the live old writer passed")
    elif len(sys.argv) == 8 and sys.argv[1] == "routed-publication":
        with tempfile.TemporaryDirectory(prefix="pgp-", dir=os.environ["TMPDIR"]) as work:
            run_route_authority(*sys.argv[2:7], Path(work).resolve(), sys.argv[7])
        print("Routed headless registration and retained publication policy replay passed")
    elif len(sys.argv) == 7 and sys.argv[1] == "route-authority":
        with tempfile.TemporaryDirectory(prefix="pgr-", dir=os.environ["TMPDIR"]) as work:
            run_route_authority(*sys.argv[2:], Path(work).resolve())
        print("Independent PostgreSQL route authority and fenced data writer promotion passed")
    elif len(sys.argv) == 5:
        with tempfile.TemporaryDirectory(prefix="pgf-", dir=os.environ["TMPDIR"]) as work:
            run_fixture(*sys.argv[1:], Path(work).resolve())
        print("PostgreSQL replay, old-writer fence, and exact route replay passed")
    else:
        raise SystemExit(f"usage: {sys.argv[0]} LEAN DRIVER POSTGRES_BIN SQLITE3")

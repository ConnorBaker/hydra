"""Private static PostgreSQL pair with off-writer acknowledgement and process control."""

import importlib.util
import json
import os
import sqlite3
import subprocess
import sys
import tempfile
from contextlib import closing
from pathlib import Path

sys.dont_write_bytecode = True


def load_promotion_fixture(path):
    module_spec = importlib.util.spec_from_file_location("promotion_fixture", path)
    fixture = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(fixture)
    return fixture


def root(spec):
    value = Path(spec["root"]).resolve()
    assert value.is_relative_to(Path(os.environ["TMPDIR"]).resolve())
    return value


def database(spec, name):
    connection = sqlite3.connect(root(spec) / f"{name}.sqlite")
    connection.execute("PRAGMA synchronous = EXTRA")
    return connection


def request_key(request):
    return json.dumps(request, sort_keys=True, separators=(",", ":"))


def authorize(spec, snapshot, cutoff):
    with closing(database(spec, "acknowledgements")) as database_, database_:
        result = database_.execute(
            "UPDATE admission SET watermark = ?, snapshot = ? WHERE closed_by IS NULL AND watermark <= ?",
            (cutoff, snapshot, cutoff),
        )
        return result.rowcount == 1


def close_acknowledgements(spec, key):
    with closing(database(spec, "acknowledgements")) as database_, database_:
        database_.execute("BEGIN IMMEDIATE")
        database_.execute("UPDATE admission SET closed_by = ? WHERE closed_by IS NULL", (key,))
        at_cut = database_.execute("SELECT watermark FROM admission WHERE closed_by = ?", (key,)).fetchone()
        assert at_cut is not None
    return at_cut[0]


def retained_acknowledgement(spec, key):
    with closing(database(spec, "acknowledgements")) as database_:
        return database_.execute(
            "SELECT watermark, snapshot FROM admission WHERE closed_by = ?", (key,)
        ).fetchone()


def postmaster(spec, *args, check=True):
    return pg.pg(spec, "pg_ctl", "-D", root(spec) / pg.OLD, *args, check=check)


def stopped(spec):
    observed = postmaster(spec, "status", check=False)
    return observed.returncode == 3 and not (root(spec) / pg.OLD / "postmaster.pid").exists()


def exclude(spec, key, cutoff):
    acknowledged = retained_acknowledgement(spec, key)
    assert acknowledged is not None and acknowledged[0] == cutoff
    with closing(database(spec, "supervisor")) as database_:
        with database_:
            database_.execute("BEGIN IMMEDIATE")
            enabled, held, pid, system_id = database_.execute(
                "SELECT enabled, held_by, pid, system_id FROM control"
            ).fetchone()
            if not enabled:
                return False
            assert held is None or held == key
            assert system_id == spec["system_id"]
            database_.execute("UPDATE control SET held_by = ? WHERE held_by IS NULL", (key,))
        # The restart hold commits before stopping. A cooperating launcher
        # checks the same durable row, including on a fresh process.
        with database_:
            database_.execute("BEGIN IMMEDIATE")
            if not stopped(spec):
                running = (root(spec) / pg.OLD / "postmaster.pid").read_text().splitlines()[0]
                assert int(running) == pid
                postmaster(spec, "-w", "-t", "15", "-m", "fast", "stop")
            assert stopped(spec)
            database_.execute("UPDATE control SET excluded = 1 WHERE held_by = ?", (key,))
    return True


def restart(spec):
    with closing(database(spec, "supervisor")) as database_, database_:
        database_.execute("BEGIN IMMEDIATE")
        held, = database_.execute("SELECT held_by FROM control").fetchone()
        if held is not None:
            assert stopped(spec)
            return "blocked"
        postmaster(spec, "-w", "-t", "15", "-l", root(spec) / f"{pg.OLD}.log", "start")
        return "started"


def inventory(spec, writer):
    return json.loads(pg.query(spec, writer, """
        SELECT json_agg(datname ORDER BY datname COLLATE "C")
          FROM pg_database WHERE NOT datistemplate
    """))


def switch_key(spec):
    # One physical handoff owns all these databases. The supervisor
    # retains this binding independently of subsequent callback input.
    return request_key({
        "databases": spec["databases"],
        "source": spec["system_id"],
        "timeline": spec["source_timeline"],
        "candidate": spec["candidate"],
        "request": spec["request"],
    })


def observe(spec, writer):
    # The fixture controls all writers while collecting the two observations.
    names = inventory(spec, writer)
    assert names == spec["databases"] == ["postgres", "sibling"]
    observed = {"inventory": names, "events": pg.sql(spec, writer,
        "SELECT string_agg(event, ',' ORDER BY event) FROM events", pg.ROLE).stdout.strip()}
    for name in names:
        args = pg.psql_args(spec, writer, pg.ROLE)
        args[args.index("--dbname=postgres")] = "--dbname=" + name
        observed[name] = pg.pg(spec, "psql", *args, "--command", """
            SET search_path = hydra_reserved_launch_completion;
            SELECT request_id, generation, state, winning_operation, operation, claimant,
                   expected IS NULL, convert_from(descriptor, 'UTF8'), assignment, held
              FROM recoverable_requests JOIN recoverable_grants USING (request_id, generation)
              JOIN slot_grants USING (request_id, generation, operation)
        """).stdout.strip()
        assert observed[name] == f"7|2|pending|10|10|9|t|{name}|0|t", observed
    assert observed["events"] == "late,protected"
    return json.dumps(observed, sort_keys=True)


def candidate_replay(spec):
    _, saved = retained_acknowledgement(spec, request_key(spec["request"]))
    if spec["candidate"] != pg.NEW or inventory(spec, pg.NEW) != spec["databases"]:
        return None
    if spec["databases"] != json.loads(saved)["inventory"]:
        return None
    raw = pg.query(spec, pg.NEW, """
       SELECT system_identifier::text || '|' || pg_is_in_recovery()::text || '|' ||
         timeline_id::text || '|' || current_setting('recovery_target_timeline') || '|' ||
         COALESCE(pg_last_wal_replay_lsn()::text, '')
       FROM pg_control_system(), pg_control_checkpoint()
    """)
    system_id, recovery, timeline, target, applied = raw.split("|")
    source = str(spec["source_timeline"])
    if system_id != spec["system_id"] or recovery != "true" or timeline != source:
        return None
    if target not in (source, "current") or not applied:
        return None
    return pg.lsn(applied)


def activate(spec, key, required):
    with closing(database(spec, "supervisor")) as database_, database_:
        database_.execute("BEGIN IMMEDIATE")
        frozen, = database_.execute("SELECT binding FROM control").fetchone()
        if frozen != switch_key(spec) or key != request_key(spec["request"]):
            raise ValueError("activation differs from the retained writer inventory or candidate")
        assert database_.execute("SELECT held_by, excluded, activations FROM control").fetchone() == (key, 1, 0)
        assert stopped(spec)
        cutoff, saved = retained_acknowledgement(spec, key)
        if required < cutoff:
            raise ValueError("activation below the retained cutoff")
        observed = candidate_replay(spec)
        assert observed is not None and observed >= required
        assert observe(spec, pg.NEW) == saved
        assert pg.query(spec, pg.NEW, "SELECT pg_promote(true, 10)") == "t"
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "f"
        timeline = pg.query(spec, pg.NEW, "SELECT left(pg_walfile_name(pg_current_wal_insert_lsn()), 8)")
        assert int(timeline, 16) > spec["source_timeline"]
        history = pg.query(spec, pg.NEW, f"SELECT pg_read_file('pg_wal/{timeline}.history')")
        parent, fork, *_ = history.splitlines()[-1].split()
        assert int(parent) == spec["source_timeline"]
        flushed = pg.query(spec, pg.NEW, "SELECT pg_current_wal_flush_lsn()")
        recovered = min(pg.lsn(fork), pg.lsn(flushed))
        assert recovered >= required
        database_.execute("UPDATE control SET activations = activations + 1")
    return recovered


def read_spec(path):
    spec = json.loads(Path(path).read_text())
    root(spec)
    return spec


def callback(path, action, request, *extra):
    spec = read_spec(path)
    parsed = json.loads(request)
    assert parsed == spec["request"]
    key = request_key(parsed)
    if action == "ack-cut":
        return close_acknowledgements(spec, key)
    if action == "exclude":
        return "excluded" if exclude(spec, key, int(extra[0])) else "unknown"
    if action == "applied":
        offset = candidate_replay(spec)
        return offset if offset is not None else "unknown"
    if action == "activate":
        return activate(spec, key, int(extra[0]))
    raise ValueError(f"unsupported callback {action}")


def run(common, lean, driver, pg_bin, sqlite, work):
    spec = dict(root=str(work), pg=str(Path(pg_bin).resolve()), sqlite=str(Path(sqlite).resolve()))
    old_connection = None
    try:
        pg.setup_primary(spec)
        pg.sql(spec, pg.OLD, "CREATE DATABASE sibling")
        for name in ("postgres", "sibling"):
            pg.sql(spec, pg.OLD, f"GRANT CREATE ON DATABASE {name} TO {pg.ROLE}")
        denied = pg.sql(spec, pg.OLD, "CREATE DATABASE late", pg.ROLE, check=False)
        assert denied.returncode != 0 and "permission denied to create database" in denied.stderr
        pg.setup_standby(spec)
        spec["system_id"] = pg.query(spec, pg.OLD, "SELECT system_identifier FROM pg_control_system()")
        spec["source_timeline"] = int(pg.query(spec, pg.OLD, "SELECT timeline_id FROM pg_control_checkpoint()"))
        spec["lineage"] = f"postgres:{spec['system_id']}:{spec['source_timeline']}"
        pg.sql(spec, pg.OLD, "INSERT INTO events VALUES ('protected')", pg.ROLE)
        baseline = pg.query(spec, pg.OLD, "SELECT pg_current_wal_flush_lsn()")
        pg.wait_for("baseline applied", lambda: pg.query(spec, pg.NEW,
            f"SELECT pg_last_wal_replay_lsn() >= '{baseline}'::pg_lsn") == "t")
        spec["baseline"] = pg.lsn(baseline)
        spec["request"] = {
            "operation": "partition-promotion", "scope": "completion",
            "expected": {"writer": "primary", "epoch": 0}, "candidate": {"writer": "replica", "epoch": 1},
            "watermark": {"lineage": spec["lineage"], "offset": spec["baseline"]},
        }
        spec["databases"] = inventory(spec, pg.OLD)
        spec["candidate"] = pg.NEW
        spec_path = work / "fixture.json"
        spec_path.write_text(json.dumps(spec))
        old_pid = int((work / pg.OLD / "postmaster.pid").read_text().splitlines()[0])
        with closing(database(spec, "supervisor")) as database_, database_:
            database_.execute("""
                CREATE TABLE control (enabled INTEGER NOT NULL, held_by TEXT, pid INTEGER NOT NULL,
                     system_id TEXT NOT NULL, excluded INTEGER NOT NULL, activations INTEGER NOT NULL,
                     binding TEXT NOT NULL) STRICT
            """)
            database_.execute("INSERT INTO control VALUES (0, NULL, ?, ?, 0, 0, ?)",
                              (old_pid, spec["system_id"], switch_key(spec)))
        with closing(database(spec, "acknowledgements")) as database_, database_:
            database_.execute("""
                CREATE TABLE admission (closed_by TEXT, watermark INTEGER NOT NULL, snapshot TEXT NOT NULL) STRICT
            """)
            database_.execute("INSERT INTO admission VALUES (NULL, ?, 'protected')", (spec["baseline"],))

        def drive(phase, selected=spec_path):
            subprocess.run(
                [lean, "-DwarningAsError=true", "--run", driver, sys.executable,
                 str(Path(__file__).resolve()), common, str(selected), phase],
                env={**os.environ, "PGHOST": str(work / "replica-socket"), "PGPORT": "5432"},
                timeout=35, check=True,
            )

        drive("seed-grants")
        drive("provision")
        pg.sql(spec, pg.NEW, "SELECT pg_wal_replay_pause()")
        pg.wait_for("paused replay", lambda: pg.query(spec, pg.NEW,
            "SELECT pg_get_wal_replay_pause_state()") == "paused")
        # Its write response is discarded. The next real read is the first
        # authoritative reply exposing the new state.
        pg.sql(spec, pg.OLD, "INSERT INTO events VALUES ('late')", pg.ROLE)
        snapshot = observe(spec, pg.OLD)
        cutoff = pg.query(spec, pg.OLD, "SELECT pg_current_wal_flush_lsn()")
        pg.wait_for("cut flushed on the standby", lambda: pg.query(spec, pg.OLD, f"""
          SELECT flush_lsn >= '{cutoff}'::pg_lsn FROM pg_stat_replication
          WHERE application_name = 'fixture_standby' AND sync_state = 'sync'
        """) == "t")
        assert pg.lsn(cutoff) > spec["baseline"]
        assert authorize(spec, snapshot, pg.lsn(cutoff))
        assert pg.query(spec, pg.NEW, f"SELECT pg_last_wal_replay_lsn() < '{cutoff}'::pg_lsn") == "t"

        old_connection = subprocess.Popen(
            [str(Path(pg_bin) / "psql"), *map(str, pg.psql_args(spec, pg.OLD, pg.ROLE))],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        old_connection.stdin.write("BEGIN;\nINSERT INTO events VALUES ('uncommitted');\n")
        old_connection.stdin.flush()
        pg.wait_for("a cached old connection can still write", lambda: pg.query(spec, pg.OLD, f"""
           SELECT EXISTS (SELECT FROM pg_stat_activity
             WHERE usename = '{pg.ROLE}' AND state = 'idle in transaction' AND query LIKE 'INSERT%')
        """) == "t")
        socket = ".s.PGSQL.5432"
        alternate = work / "old-private"
        alternate.mkdir()
        (work / "primary-socket" / socket).rename(alternate / socket)
        assert pg.sql(spec, pg.OLD, "SELECT 1", check=False).returncode != 0
        explicit_socket = pg.psql_args(spec, pg.OLD, pg.ROLE)
        explicit_socket[explicit_socket.index("--host") + 1] = alternate
        assert pg.pg(spec, "psql", *explicit_socket, "--command", "SELECT 1").stdout.strip() == "1"
        drive("partitioned")
        assert not stopped(spec) and old_connection.poll() is None
        assert not authorize(spec, snapshot, pg.lsn(cutoff))
        print("missing SQL endpoint and closed acknowledgement register leave a live old writer unconfirmed", flush=True)

        with closing(database(spec, "supervisor")) as database_, database_:
            database_.execute("UPDATE control SET enabled = 1")
        drive("behind")
        assert stopped(spec)
        _, error = old_connection.communicate("COMMIT;\n", timeout=5)
        assert old_connection.returncode != 0 and error
        denied = subprocess.run([sys.executable, str(Path(__file__).resolve()), common, "restart", str(spec_path)],
                                text=True, capture_output=True, timeout=20, check=True)
        assert denied.stdout.strip() == "blocked" and stopped(spec)
        assert pg.query(spec, pg.NEW, f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}'::pg_lsn") == "t"
        assert pg.query(spec, pg.NEW, f"SELECT pg_last_wal_replay_lsn() < '{cutoff}'::pg_lsn") == "t"
        assert pg.query(spec, pg.NEW, "SELECT string_agg(event, ',' ORDER BY event) FROM events") == "protected"
        print("separate durable supervisor stopped the exact old process and blocked restart, receive-only WAL refused", flush=True)

        pg.sql(spec, pg.NEW, "SELECT pg_wal_replay_resume()")
        pg.wait_for("cut applied on standby", lambda: pg.query(spec, pg.NEW,
            f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t")
        wrong_lineage = work / "different-source-timeline.json"
        wrong_lineage.write_text(json.dumps({**spec, "source_timeline": spec["source_timeline"] + 1}))
        drive("wrong-lineage", wrong_lineage)
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
        print("candidate applied the data, but a mismatched pinned source timeline was refused", flush=True)
        # Change the plan after the real candidate has applied the cut.
        # Neither a jointly shortened declaration nor a changed physical
        # target may authorize promotion, even with a valid replay offset.
        applied = candidate_replay(spec)
        assert applied is not None and applied >= pg.lsn(cutoff)
        for change in ({"databases": ["postgres"]}, {"candidate": "other-replica"}):
            try:
                activate({**spec, **change}, request_key(spec["request"]), applied)
            except ValueError as error:
                assert "retained writer inventory or candidate" in str(error)
            else:
                raise AssertionError("changed switch reached physical activation")
            assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
            with closing(database(spec, "supervisor")) as database_:
                assert database_.execute("SELECT activations FROM control").fetchone() == (0,)
        try:
            activate(spec, request_key(spec["request"]), spec["baseline"])
        except ValueError as error:
            assert "below the retained cutoff" in str(error)
        else:
            raise AssertionError("weak cutoff authorized promotion")
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
        print("retained switch rejected omitted sibling, changed candidate and weak cutoff", flush=True)
        drive("publish-lost")
        drive("recover")
        receipt = json.loads((work / "first-receipt.json").read_text())
        assert receipt["fence"]["watermark"] == {"lineage": spec["lineage"], "offset": pg.lsn(cutoff)}
        expected = retained_acknowledgement(spec, request_key(spec["request"]))[1]
        assert observe(spec, pg.NEW) == expected
        assert pg.query(spec, pg.NEW, "SELECT count(*) FROM events WHERE event = 'uncommitted'") == "0"
        assert stopped(spec)
        with closing(database(spec, "supervisor")) as database_:
            assert database_.execute("SELECT activations FROM control").fetchone() == (1,)
        print("verified direct successor preserved the off-writer read and exact receipt after lost publication reply", flush=True)
        drive("compete")
        pg.restart_server(spec, pg.NEW)
        drive("cold")
        assert stopped(spec)
        print("successor retained both comparisons, launch ownership, capacity and sibling cancellation", flush=True)
        drive("late-scope")
    except BaseException:
        pg.print_logs(work)
        raise
    finally:
        if old_connection is not None and old_connection.poll() is None:
            old_connection.terminate()
            old_connection.wait(timeout=5)
        pg.stop_servers(spec)


if __name__ == "__main__":
    common = str(Path(sys.argv[1]).resolve())
    pg = load_promotion_fixture(common)
    if len(sys.argv) >= 3 and sys.argv[2] == "callback":
        print(callback(*sys.argv[3:]))
    elif len(sys.argv) == 4 and sys.argv[2] == "restart":
        print(restart(read_spec(sys.argv[3])))
    elif len(sys.argv) == 6:
        with tempfile.TemporaryDirectory(prefix="ppf-", dir=os.environ["TMPDIR"]) as scratch:
            run(common, *sys.argv[2:], Path(scratch).resolve())
    else:
        raise SystemExit(f"usage: {sys.argv[0]} COMMON_FIXTURE LEAN DRIVER POSTGRES_BIN SQLITE3")

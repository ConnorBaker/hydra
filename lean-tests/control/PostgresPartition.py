"""Private static PostgreSQL pair with off-writer acknowledgement and process control."""

import importlib.util
import json
import os
import select
import signal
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


def exclude(spec, key, cutoff, timeout):
    acknowledged = retained_acknowledgement(spec, key)
    assert acknowledged is not None and acknowledged[0] == cutoff
    with closing(database(spec, "supervisor")) as database_:
        with database_:
            database_.execute("BEGIN IMMEDIATE")
            enabled, held, pid, system_id = database_.execute(
                "SELECT enabled, held_by, pid, system_id FROM control"
            ).fetchone()
            if not enabled:
                return "unknown"
            assert held is None or held == key
            assert system_id == spec["system_id"]
            database_.execute("UPDATE control SET held_by = ? WHERE held_by IS NULL", (key,))
        # The restart hold commits before stopping. A cooperating launcher
        # checks the same durable row, including on a fresh process.
        with database_:
            database_.execute("BEGIN IMMEDIATE")
            held, binding = database_.execute("SELECT held_by, binding FROM control").fetchone()
            assert held == key
            writer = json.loads(binding)["request"]["expected"]
            if not stopped(spec):
                running = (root(spec) / pg.OLD / "postmaster.pid").read_text().splitlines()[0]
                assert int(running) == pid
                result = postmaster(spec, "-w", "-t", timeout, "-m", "fast", "stop", check=False)
                if result.returncode:
                    return json.dumps(dict(writer=writer, heldBy=json.loads(held), stopped=False))
            assert stopped(spec)
            database_.execute("UPDATE control SET excluded = 1 WHERE held_by = ?", (key,))
    return json.dumps(dict(writer=writer, heldBy=json.loads(held), stopped=True))


def restart(spec):
    with closing(database(spec, "supervisor")) as database_, database_:
        database_.execute("BEGIN IMMEDIATE")
        held, = database_.execute("SELECT held_by FROM control").fetchone()
        if held is not None:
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


def incarnation(spec, writer):
    # This private supervisor controls server directories and socket paths.
    # A sibling can share the cluster identifier and even the same fork LSN.
    return pg.query(spec, writer, """
        SELECT json_build_array(system_identifier::text, current_setting('data_directory'),
                                extract(epoch FROM pg_postmaster_start_time()))
          FROM pg_control_system()
    """)


def locked_switch(db, spec, key):
    db.execute("BEGIN IMMEDIATE")
    frozen, held, excluded, target, prepared, issued, confirmed = db.execute("""
        SELECT binding, held_by, excluded, target, prepared, issued, confirmed FROM control
    """).fetchone()
    if frozen != switch_key(spec) or key != request_key(spec["request"]):
        raise ValueError("activation differs from the retained writer inventory or candidate")
    assert held == key and excluded and stopped(spec)
    cutoff, saved = retained_acknowledgement(spec, key)
    if prepared is not None:
        prepared = json.loads(prepared)
        assert prepared["binding"] == frozen and prepared["target"] == target
        assert prepared["cutoff"] == cutoff and prepared["snapshot"] == saved
        assert prepared["required"] >= cutoff
    return frozen, target, cutoff, saved, prepared, issued, confirmed


def prepare(spec, key, required):
    with closing(database(spec, "supervisor")) as db, db:
        frozen, target, cutoff, saved, prepared, issued, confirmed = locked_switch(db, spec, key)
        if target != spec["target"]:
            raise ValueError("activation differs from the retained writer inventory or candidate")
        if required < cutoff:
            raise ValueError("activation below the retained cutoff")
        assert prepared is None and not issued and confirmed is None
        assert incarnation(spec, pg.NEW) == target
        observed = candidate_replay(spec)
        assert observed is not None and observed >= required
        assert observe(spec, pg.NEW) == saved
        record = dict(binding=frozen, target=target, cutoff=cutoff, snapshot=saved, required=required)
        db.execute("UPDATE control SET prepared = ?", (request_key(record),))


def advance(spec, key, required, generation=None):
    # A new claim advances the generation. Only its current holder can
    # consume it. Both decisions use the same durable supervisor lock.
    with closing(database(spec, "supervisor")) as db, db:
        _, target, _, saved, prepared, issued, confirmed = locked_switch(db, spec, key)
        if target != spec["target"] or issued or prepared is None or required != prepared["required"]:
            return None
        current, = db.execute("SELECT generation FROM control").fetchone()
        if generation is not None and (generation == 0 or generation != current):
            return None
        assert confirmed is None and incarnation(spec, pg.NEW) == target
        assert candidate_replay(spec) >= required and observe(spec, pg.NEW) == saved
        if generation is None:
            db.execute("UPDATE control SET generation = generation + 1")
            return current + 1
        db.execute("UPDATE control SET issued = 1")
        return generation


def issue(spec, key, required, generation, *, interrupt=None):
    if not generation or advance(spec, key, required, generation) is None:
        return False
    # Consumption commits before the command. Even a live standby cannot
    # justify another dispatch from here onward.
    if interrupt == "consume-interrupt":
        os._exit(74)
    if interrupt == "issue-interrupt":
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
        assert advance(spec, key, required) is None
        assert advance(spec, key, required, generation) is None
    assert pg.query(spec, pg.NEW, "SELECT pg_promote(true, 10)") == "t"
    return True


def successor(spec, endpoint):
    if pg.query(spec, endpoint, "SELECT pg_is_in_recovery()") != "f":
        return None
    timeline = pg.query(spec, endpoint, "SELECT left(pg_walfile_name(pg_current_wal_insert_lsn()), 8)")
    if int(timeline, 16) != spec["source_timeline"] + 1:
        return None
    history = pg.query(spec, endpoint, f"SELECT pg_read_file('pg_wal/{timeline}.history')")
    parent, fork, *_ = history.splitlines()[-1].split()
    if int(parent) != spec["source_timeline"]:
        return None
    flushed = pg.query(spec, endpoint, "SELECT pg_current_wal_flush_lsn()")
    return min(pg.lsn(fork), pg.lsn(flushed))


def confirm(spec, key, required, endpoint):
    with closing(database(spec, "supervisor")) as db, db:
        _, target, cutoff, saved, prepared, issued, confirmed = locked_switch(db, spec, key)
        if prepared is None or required != prepared["required"] or not issued:
            return "unknown"
        covered = successor(spec, endpoint)
        if covered is None or covered < required:
            return "unknown"
        actual = incarnation(spec, endpoint)
        if actual != target or observe(spec, endpoint) != saved:
            return "unknown"
        request = json.loads(key)
        result = request_key(dict(actual=actual, cutoff=cutoff, replayed=required,
                                  writer=dict(request=request, role="writer", applied=dict(
                                      lineage=request["watermark"]["lineage"], offset=covered))))
        if confirmed is None:
            db.execute("UPDATE control SET confirmed = ?, activations = activations + 1", (result,))
        else:
            assert result == confirmed
        return result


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
        return exclude(spec, key, int(extra[0]), extra[1])
    if action == "applied":
        with closing(database(spec, "supervisor")) as db, db:
            if db.execute("SELECT prepared IS NOT NULL FROM control").fetchone()[0]:
                return locked_switch(db, spec, key)[4]["required"]
        offset = candidate_replay(spec)
        return offset if offset is not None else "unknown"
    if action == "prepare-interrupt":
        prepare(spec, key, int(extra[0]))
        os._exit(71)
    if action == "inventory":
        with closing(database(spec, "supervisor")) as db, db:
            binding, target, cutoff, _, prepared, issued, _ = locked_switch(db, spec, key)
            assert prepared is not None and not issued and prepared["required"] == int(extra[0])
            return request_key({
                "retained": json.loads(binding)["databases"], "observed": inventory(spec, pg.NEW),
                "pinned": target, "actual": incarnation(spec, pg.NEW),
                "cutoff": cutoff, "required": prepared["required"],
            })
    if action == "claim-wait":
        required = int(extra[0])
        generation = advance(spec, key, required)
        print(generation, flush=True)
        assert input() == "resume"
        return "sent" if issue(spec, key, required, generation) else "stale"
    if action == "confirm":
        return confirm(spec, key, int(extra[0]), pg.NEW)
    if action in ("activate", "claim-interrupt", "consume-interrupt", "issue-interrupt"):
        required = int(extra[0])
        with closing(database(spec, "supervisor")) as db, db:
            prepared = locked_switch(db, spec, key)[4]
        if prepared is None:
            prepare(spec, key, required)
        generation = advance(spec, key, required)
        # Record the actual claim attempt independently of the coordinator
        # result. A confirmation-only probe would also return "unknown".
        if action == "activate":
            with (root(spec) / "retries").open("a") as trace:
                print(json.dumps(generation), file=trace)
        if generation is not None:
            if action == "claim-interrupt":
                os._exit(73)
            sent = issue(spec, key, required, generation, interrupt=action)
            if sent and action == "issue-interrupt":
                os._exit(72)
        return confirm(spec, key, required, pg.NEW)
    raise ValueError(f"unsupported callback {action}")


def run(common, lean, driver, pg_bin, sqlite, work, *, before_send):
    spec = dict(root=str(work), pg=str(Path(pg_bin).resolve()), sqlite=str(Path(sqlite).resolve()))
    old_connection = None
    try:
        pg.setup_primary(spec)
        pg.sql(spec, pg.OLD, "CREATE DATABASE sibling")
        for name in ("postgres", "sibling"):
            pg.sql(spec, pg.OLD, f"GRANT CREATE ON DATABASE {name} TO {pg.ROLE}")
        denied = pg.sql(spec, pg.OLD, "CREATE DATABASE late", pg.ROLE, check=False)
        assert denied.returncode != 0 and "permission denied to create database" in denied.stderr
        # The base backups inherit statement logging. Count SQL commands at
        # the candidate separately from confirmations in the supervisor.
        with (work / pg.OLD / "postgresql.conf").open("a") as config:
            config.write("\nlog_statement = 'all'\n")
        pg.setup_standby(spec)
        # A second, isolated endpoint follows the same source. It never
        # receives an application route, even when reporting a writer role.
        pg.pg(spec, "pg_basebackup", "--pgdata", work / "cross", "--wal-method=stream",
              "--checkpoint=fast", "--write-recovery-conf", "--no-password", "--dbname",
              f"host='{work / 'primary-socket'}' port=5432 user=hydra_fixture_replicator "
              "application_name=cross connect_timeout=5")
        with (work / "cross" / "postgresql.conf").open("a") as config:
            config.write("\nrecovery_target_timeline = 'current'\n")
        pg.setup_server(spec, "cross")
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
        spec["target"] = incarnation(spec, pg.NEW)
        spec_path = work / "fixture.json"
        spec_path.write_text(json.dumps(spec))
        old_pid = int((work / pg.OLD / "postmaster.pid").read_text().splitlines()[0])
        with closing(database(spec, "supervisor")) as database_, database_:
            database_.execute("""
                CREATE TABLE control (enabled INTEGER NOT NULL, held_by TEXT, pid INTEGER NOT NULL,
                     system_id TEXT NOT NULL, excluded INTEGER NOT NULL, activations INTEGER NOT NULL,
                     binding TEXT NOT NULL, target TEXT NOT NULL, prepared TEXT,
                     generation INTEGER NOT NULL DEFAULT 0,
                     issued INTEGER NOT NULL DEFAULT 0, confirmed TEXT) STRICT
            """)
            database_.execute("""
                INSERT INTO control (enabled, pid, system_id, excluded, activations, binding, target)
                VALUES (0, ?, ?, 0, 0, ?, ?)
            """, (old_pid, spec["system_id"], switch_key(spec), spec["target"]))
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

        pg.wait_for("isolated sibling applied protected cut", lambda: pg.query(spec, "cross",
            f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t")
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
        def restart_denied():
            denied = subprocess.run([sys.executable, str(Path(__file__).resolve()), common, "restart", str(spec_path)],
                                    text=True, capture_output=True, timeout=20, check=True)
            assert denied.stdout.strip() == "blocked"

        # Freeze only the pinned postmaster. Its fast shutdown signal stays
        # pending, but the transaction's backend can still execute statements.
        assert int((work / pg.OLD / "postmaster.pid").read_text().splitlines()[0]) == old_pid
        os.kill(old_pid, signal.SIGSTOP)
        try:
            drive("held")
            with closing(database(spec, "supervisor")) as db:
                assert db.execute("SELECT held_by, excluded FROM control").fetchone() == (
                    request_key(spec["request"]), 0)
            restart_denied()
            assert not stopped(spec)
            old_connection.stdin.write("INSERT INTO events VALUES ('held') RETURNING event;\n")
            old_connection.stdin.flush()
            assert select.select([old_connection.stdout], [], [], 5)[0]
            assert old_connection.stdout.readline().strip() == "held"
            print("restart blocked but cached transaction still wrote after stop timed out", flush=True)
        finally:
            os.kill(old_pid, signal.SIGCONT)
        pg.wait_for("pending shutdown completed after resuming postmaster", lambda: stopped(spec))
        drive("behind")
        assert stopped(spec)
        _, error = old_connection.communicate("COMMIT;\n", timeout=5)
        assert old_connection.returncode != 0 and error
        restart_denied()
        assert stopped(spec)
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
        other_target = incarnation(spec, "cross")
        for change in ({"databases": ["postgres"]}, {"candidate": "other-replica"}, {"target": other_target}):
            try:
                prepare({**spec, **change}, request_key(spec["request"]), applied)
            except ValueError as error:
                assert "retained writer inventory or candidate" in str(error)
            else:
                raise AssertionError("changed switch reached physical activation")
            assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
            with closing(database(spec, "supervisor")) as database_:
                assert database_.execute("SELECT activations FROM control").fetchone() == (0,)
        try:
            prepare(spec, request_key(spec["request"]), spec["baseline"])
        except ValueError as error:
            assert "below the retained cutoff" in str(error)
        else:
            raise AssertionError("weak cutoff authorized promotion")
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
        print("retained switch rejected omitted sibling, changed candidate and weak cutoff", flush=True)
        drive("prepare-interrupt")
        drive("unconfirmed")
        key = request_key(spec["request"])
        with closing(database(spec, "supervisor")) as db:
            prepared, issued, count = db.execute("SELECT prepared, issued, activations FROM control").fetchone()
        required = json.loads(prepared)["required"]
        assert required >= pg.lsn(cutoff) and (issued, count) == (0, 0)
        assert advance({**spec, "target": other_target}, key, required) is None
        assert not issue(spec, key, required, 0)
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
        print("interrupted preparation survived restart without issuing promotion", flush=True)
        # Keep one dispatcher alive across a takeover. Its stale attempt
        # must fail while the replacement is still unconsumed.
        with subprocess.Popen(
            [sys.executable, str(Path(__file__).resolve()), common, "callback", str(spec_path),
             "claim-wait", key, str(required)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
        ) as delayed:
            assert delayed.stdout.readline().strip() == "1"
            drive("claim-interrupt")
            reply, _ = delayed.communicate("resume\n", timeout=10)
            assert delayed.returncode == 0 and reply.strip() == "stale"
        with closing(database(spec, "supervisor")) as db:
            assert db.execute("SELECT generation, issued FROM control").fetchone() == (2, 0)
        assert not issue({**spec, "target": other_target}, key, required, 2)
        assert pg.query(spec, pg.NEW, "SELECT pg_is_in_recovery()") == "t"
        print("stale dispatcher refused before send, interrupted claim available for takeover", flush=True)
        def check_commands(expected):
            assert pg.query(spec, pg.NEW, "SHOW log_statement") == "all"
            recorded = (work / f"{pg.NEW}.log").read_text()
            assert "statement: SHOW log_statement" in recorded
            assert recorded.lower().count("pg_promote(") == expected

        if before_send:
            drive("consume-interrupt")
            for attempt in range(3):
                if attempt:
                    # Each retry opens the actual route store and drives
                    # activate, not just the read-only confirmation probe.
                    drive("retry-consumed")
                    assert (work / "retries").read_text().splitlines() == ["null"] * attempt
                with closing(database(spec, "supervisor")) as db:
                    assert db.execute("""
                        SELECT prepared, generation, issued, confirmed, activations FROM control
                    """).fetchall() == [(prepared, 3, 1, None, 0)]
                assert stopped(spec) and incarnation(spec, pg.NEW) == spec["target"]
                assert candidate_replay(spec) >= required and observe(spec, pg.NEW) == snapshot
                assert not issue(spec, key, required, 3)
                check_commands(0)
            print("consumed before send: two restarted senders left the route pending, no promotion SQL", flush=True)
            return

        drive("issue-interrupt")
        check_commands(1)
        assert successor(spec, pg.NEW) >= required
        assert not issue(spec, key, required, 3)
        assert advance(spec, key, required) is None
        assert pg.query(spec, "cross", "SELECT pg_promote(true, 10)") == "t"
        assert successor(spec, "cross") >= required
        assert observe(spec, "cross") == observe(spec, pg.NEW)
        assert incarnation(spec, "cross") != incarnation(spec, pg.NEW)
        assert confirm(spec, key, required, "cross") == "unknown"
        assert confirm(spec, key, required - 1, pg.NEW) == "unknown"
        with closing(database(spec, "supervisor")) as db:
            assert db.execute("SELECT prepared, generation, issued, confirmed, activations FROM control").fetchone() == (
                prepared, 3, 1, None, 0)
        print("active writer survived callback exit, crossed direct successor refused", flush=True)
        crossed = work / "different-incarnation.json"
        crossed.write_text(json.dumps({**spec, "target": incarnation(spec, "cross")}))
        drive("unconfirmed", crossed)
        drive("publish-lost")
        drive("recover")
        check_commands(1)
        receipt = json.loads((work / "first-receipt.json").read_text())
        assert receipt["replayed"]["applied"]["offset"] == required
        assert receipt["activated"]["applied"]["offset"] == successor(spec, pg.NEW)
        assert confirm(spec, key, required, pg.NEW) != "unknown"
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
        if (work / "cross" / "postmaster.pid").exists():
            pg.pg(spec, "pg_ctl", "-D", work / "cross", "-w", "-t", "12", "-m", "immediate", "stop")
        pg.stop_servers(spec)


if __name__ == "__main__":
    common = str(Path(sys.argv[1]).resolve())
    pg = load_promotion_fixture(common)
    if len(sys.argv) >= 3 and sys.argv[2] == "callback":
        print(callback(*sys.argv[3:]))
    elif len(sys.argv) == 4 and sys.argv[2] == "restart":
        print(restart(read_spec(sys.argv[3])))
    elif len(sys.argv) == 6 or sys.argv[6:] == ["--consumed-before-send"]:
        with tempfile.TemporaryDirectory(prefix="ppf-", dir=os.environ["TMPDIR"]) as scratch:
            run(common, *sys.argv[2:6], Path(scratch).resolve(), before_send=len(sys.argv) == 7)
    else:
        raise SystemExit(f"usage: {sys.argv[0]} COMMON_FIXTURE LEAN DRIVER POSTGRES_BIN SQLITE3 [--consumed-before-send]")

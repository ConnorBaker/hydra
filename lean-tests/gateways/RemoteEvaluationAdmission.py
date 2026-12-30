import contextlib
import errno
import json
import os
from pathlib import Path
import shutil
import signal
import socket
import sqlite3
import subprocess
import sys
import time

try:
    from hydra_fixture import free_ports, http_json, stop_process as stop, wait_for
except ModuleNotFoundError:
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
    from hydra_fixture import free_ports, http_json, stop_process as stop, wait_for


def release(gate):
    fd = os.open(gate, os.O_WRONLY | os.O_NONBLOCK)
    try:
        os.write(fd, b"release\n")
    finally:
        os.close(fd)


def unblock(gate):
    def ready():
        try:
            release(gate)
            return True
        except OSError as cause:
            if cause.errno == errno.ENXIO:
                return False
            raise

    await_observation(ready, f"producer gate {gate.name}")


def await_observation(check, label, timeout=14):
    return wait_for(check, label, timeout=timeout, interval=0.1, catch=())


def await_server(process, port):
    def listening():
        if process.poll() is not None:
            raise RuntimeError("fixture service exited before listening")
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.25):
                return True
        except OSError:
            return False

    await_observation(listening, "service listener")


def allocate_port():
    return free_ports(1)[0]


def gateway_scenario(gateway, work, evaluator_port, sqlite, producer, launches):
    config = work / "gateway.json"
    names = ["first", "second"]
    settings = {
        "tools": {"iets": str(producer), "nix": str(producer), "nixStore": str(producer),
                  "store": "daemon", "storeDir": "/nix/store"},
        "jobsets": [{"project": "demo", "name": name, "enabled": True, "source": name,
                     "evaluationArgs": [], "selections": [{"name": ["unselected"], "output": "out"}]}
                    for name in names],
        "remote": {"evaluator": {"authority": "fixture-evaluator-journal", "host": "127.0.0.1",
                                  "port": evaluator_port, "iets": str(producer)},
                   "profiles": [{"project": "demo", "jobset": name, "profile": name} for name in names],
                   "registry": {"backend": "sqlite", "database": str(work / "gateway.sqlite"),
                                "executable": sqlite},
                   "evaluationAdmission": {"pool": "shared", "slots": 1}},
    }
    config.write_text(json.dumps(settings))
    processes = []

    def launch(label):
        port = allocate_port()
        with (work / f"{label}.log").open("w") as log:
            process = subprocess.Popen([gateway, config, str(port)], stdout=log, stderr=subprocess.STDOUT)
        processes.append(process)
        await_server(process, port)
        return port, process

    def request(port, name, token=None):
        url = f"http://127.0.0.1:{port}/api/v1/jobsets/demo/{name}"
        payload = None if token is None else {"triggerId": token, "force": False}
        if payload is not None:
            url += "/trigger"
        return http_json(url, payload, timeout=4)

    def started():
        return [line.split()[0] for line in launches.read_text().splitlines()]

    def has_waiting(port):
        run = request(port, "second")["jobset"]["latest"]
        return run and "Waiting for an evaluator slot" in (run.get("message") or "")

    def held():
        return subprocess.check_output(
            [sqlite, "-readonly", "-cmd", ".timeout 2000", work / "gateway.sqlite",
             "SELECT request_id FROM hydra_scoped_reserved_evaluation_grants WHERE slot_held = 1"],
            timeout=3, text=True).splitlines()

    try:
        first, interrupted = launch("gateway-first")
        second, _ = launch("gateway-second")
        request(first, "first", "first-request")
        await_observation(lambda: "first" in started(), "first gated producer")
        request(second, "second", "second-request")
        await_observation(lambda: has_waiting(second), "second gateway observed reservation refusal")
        assert started() == ["ci-fixture", "first"], "the second gateway overbooked the evaluator"
        interrupted.kill()
        interrupted.wait(timeout=3)
        replacement, _ = launch("gateway-replacement")
        await_observation(lambda: has_waiting(replacement), "cold gateway observed the same charged slot")
        unblock(work / "first")
        await_observation(lambda: "second" in started(), "automatic admission after the first producer exited")
        assert started() == ["ci-fixture", "first", "second"], "controller recovery launched a producer twice"
        incompatible = work / "incompatible.json"
        settings["remote"]["evaluationAdmission"]["slots"] = 2
        incompatible.write_text(json.dumps(settings))
        wrong = subprocess.run([gateway, incompatible, str(allocate_port())], capture_output=True,
                               text=True, timeout=8)
        assert wrong.returncode != 0 and "cannot change its evaluator admission policy" in wrong.stderr, wrong
        unblock(work / "second")
        await_observation(lambda: not held(), "release of each exact producer hold")

        (work / "detach-first").touch()
        failed = request(replacement, "first", "failed-wrapper")
        await_observation((work / "descendant-started").exists, "detached fixture descendant")

        def recorded_failure():
            run = request(replacement, "first")["jobset"]["latest"]
            return run.get("id") == failed["runId"] and run["status"] == "failed" and (
                "Iets exited with code 79" in (run["evaluation"].get("message") or ""))

        await_observation(recorded_failure, "visible exactly attributed failure of the wrapper")
        request(second, "second", "queued-behind-failed-wrapper")
        await_observation(lambda: has_waiting(second), "slot remains charged after a detached wrapper fails")
        assert held() == [str(failed["runId"])], "terminal failure incorrectly settled the grant"
        assert not (work / "descendant-exited").exists(), "detached work exited before observing capacity"
        assert started() == ["ci-fixture", "first", "second", "first"], "capacity allowed a second producer"
        unblock(work / "detached")
        await_observation((work / "descendant-exited").exists, "cleanup of the detached fixture descendant")
    finally:
        for name in [*names, "detached"]:
            with contextlib.suppress(OSError):
                release(work / name)
        for process in processes:
            stop(process)

    print("two gateways share producer capacity and preserve a failed wrapper's charged hold")


def shard_scripts(work, sqlite):
    def script(name, program):
        target = work / name
        target.write_text(f"#!{sys.executable}\n" + program)
        target.chmod(0o700)
        return str(target)

    producer = script("gated-iets", f"""import fcntl, sys, time
from pathlib import Path
work = Path({str(work)!r})
chunk = sys.argv[sys.argv.index('--chunk') + 1]
with (work / 'launches').open('a+') as log:
    fcntl.flock(log, fcntl.LOCK_EX)
    log.seek(0)
    ordinal = len(log.readlines()) + 1
    print(chunk, file=log, flush=True)
deadline = time.monotonic() + 55
while not (work / f'release-{{ordinal}}').exists():
    if time.monotonic() >= deadline:
        raise SystemExit('producer gate did not open')
    time.sleep(0.05)
""")
    prefix = "web-shard.terminal.".encode().hex()
    paused_sqlite = script("sqlite-cut", f"""import os, sys, time
from pathlib import Path
work = Path({str(work)!r})
if (work / 'arm-cut').exists() and {prefix!r} in sys.argv[-1]:
    (work / 'before-child-settlement').touch()
    while (work / 'arm-cut').exists():
        time.sleep(0.05)
os.execv({sqlite!r}, [{sqlite!r}, *sys.argv[1:]])
""")
    return producer, paused_sqlite, prefix


def sharded_scenario(gateway, evaluator, work, sqlite):
    work.mkdir()
    source = "/nix/store/00000000000000000000000000000000-quota-input"
    context = "two gated producers"
    launches = work / "launches"
    database = work / "gateway.sqlite"
    armed = work / "arm-cut"
    cut = work / "before-child-settlement"
    producer, paused_sqlite, prefix = shard_scripts(work, sqlite)

    def read(sql):
        result = subprocess.run([sqlite, "-readonly", "-cmd", ".timeout 2000", database, sql], timeout=3,
                                capture_output=True, text=True)
        return result.stdout.strip() if result.returncode == 0 else None

    def physical_starts():
        return launches.read_text().splitlines() if launches.exists() else []

    workers = [{"authority": f"journal-{chunk}", "host": "127.0.0.1", "port": allocate_port(),
                "originStore": "daemon", "profile": f"chunk-{chunk}"} for chunk in range(2)]
    processes = []

    def launch(program, settings, address, label, port):
        config = work / f"{label}.json"
        config.write_text(json.dumps(settings))
        with (work / f"{label}.log").open("w") as log:
            process = subprocess.Popen([program, config, str(address)], stdout=log, stderr=subprocess.STDOUT,
                                       start_new_session=True)
        processes.append(process)
        await_server(process, port)
        return process

    names = ["one", "two"]
    plan = {"snapshot": source, "context": context, "iets": producer,
            "depth": 1, "parallelism": 2, "workers": workers}
    gateway_config = {
        "tools": {"iets": producer, "nix": producer, "nixStore": producer, "store": "daemon",
                  "storeDir": "/nix/store"},
        "jobsets": [{"project": "sharded", "name": name, "enabled": True, "source": source, "evaluationArgs": [],
                     "selections": [{"name": ["required"], "output": "out"}]} for name in names],
        "remote": {"shards": [{"project": "sharded", "jobset": name, "plan": plan} for name in names],
                   "evaluationAdmission": {"pool": "remote-producers", "slots": 1},
                   "registry": {"backend": "sqlite", "database": str(database), "executable": paused_sqlite}},
    }

    def request(name, token=None):
        url = f"http://127.0.0.1:{gateway_port}/api/v1/jobsets/sharded/{name}"
        payload = None if token is None else {"triggerId": token, "force": False}
        if payload is not None:
            url += "/trigger"
        return http_json(url, payload, timeout=4)

    try:
        for chunk, worker in enumerate(workers):
            profile = {
                "key": worker["profile"], "source": source,
                "evaluationArgs": ["--pure-eval", "--option", "allow-import-from-derivation", "false",
                                   "--max-jobs", "0", "--chunks", "2", "--chunk", str(chunk), "--chunk-depth", "1"],
                "bindingDescriptor": {"version": 2, "snapshot": list(source.encode()),
                                      "context": list(context.encode()), "authority": worker["authority"],
                                      "originStore": worker["originStore"], "chunk": chunk, "count": 2, "depth": 1},
            }
            launch(evaluator, {"iets": producer, "sqlite": sqlite, "profiles": [profile],
                   "journal": str(work / f"journal-{chunk}.sqlite")},
                   f"127.0.0.1:{worker['port']}", f"evaluator-{chunk}", worker["port"])
        gateway_port = allocate_port()
        original = launch(gateway, gateway_config, gateway_port, "original", gateway_port)
        first = request("one", "first")
        await_observation(lambda: len(physical_starts()) == 1, "first sharded producer")
        second = request("two", "second")
        assert first["runId"] != second["runId"], (first, second)
        requests = "hydra_scoped_reserved_evaluation_requests"
        grants = "hydra_scoped_reserved_evaluation_grants"
        await_observation(lambda: read(f"SELECT count(*) FROM {requests}") == "4",
                          "capacity competition across both retained jobsets")
        assert len(physical_starts()) == 1, "the one-slot pool overbooked a physical shard"
        armed.touch()
        (work / "release-1").touch()
        await_observation(cut.exists, "cut after shard hold release and before child settlement")
        invocation = first["runId"]
        child = 1 + int(physical_starts()[0])
        assert read(f"SELECT slot_held FROM {grants} WHERE request_id = '{invocation}' "
                    f"AND generation = '{child}'") == "0"
        assert read("SELECT count(*) FROM hydra_shard_receipts WHERE "
                    f"lower(hex(operation)) LIKE '{prefix}%'") == "0"
        os.killpg(original.pid, signal.SIGKILL)
        original.wait(timeout=3)
        armed.unlink()
        launch(gateway, gateway_config, gateway_port, "replacement", gateway_port)
        for ordinal in range(2, 5):
            await_observation(lambda: len(physical_starts()) >= ordinal, f"producer {ordinal} after restart")
            assert len(physical_starts()) == ordinal, "multiple gated producers consumed the same capacity"
            assert read(f"SELECT count(*) FROM {grants} WHERE slot_held = 1") == "1"
            (work / f"release-{ordinal}").touch()
        await_observation(lambda: all(request(name)["jobset"]["latest"]["evaluation"]["status"] == "failed"
                                      for name in names), "both parents account for their missing selected job")
        assert read(f"SELECT count(*) FROM {grants} WHERE slot_held = 1") == "0"
        assert sorted(physical_starts()) == ["0", "0", "1", "1"], "recovery relaunched one producer"
    finally:
        armed.unlink(missing_ok=True)
        for ordinal in range(1, 5):
            (work / f"release-{ordinal}").touch()
        for process in reversed(processes):
            stop(process)

    print("sharded evaluation quota, cross-jobset identities, and release-before-settlement recovery passed")


def queue_scenario(scheduler, phase, work, sqlite, port, launches, gate):
    ledger = work / "queue-ledger.sqlite"
    config = work / "queue.json"
    route = {"authority": "fixture-evaluator-journal", "claimant": "23", "host": "127.0.0.1", "port": port}
    settings = {
        "sqlite": sqlite, "ledger": str(ledger), "pool": "headless evaluations",
        "registrations": str(work / "queue-registrations.sqlite"), "evaluationScopes": ["headless"],
        "resourceLimits": [{"name": name, "maximum": 1} for name in ("unrouted", "producer", "realization")],
        "evaluators": [route], "evaluationBatch": 1, "interval": 10000,
    }

    def write_config():
        config.write_text(json.dumps(settings))

    def consume(error=None):
        result = subprocess.run([scheduler, "execute-evaluations", config, "--once"], capture_output=True,
                                text=True, timeout=15)
        if error is None:
            assert result.returncode == 0, result
        else:
            assert result.returncode != 0 and error in result.stderr, result

    def sql(statement):
        return subprocess.check_output([sqlite, "-bail", "-cmd", ".timeout 2000", ledger, statement],
                                       text=True, timeout=5).strip()

    requests = "hydra_resource_reserved_requests"
    grants = "hydra_resource_reserved_grants"
    states = (f"SELECT g.operation || ':' || r.state || ':' || g.slot_held FROM {grants} AS g "
              f"JOIN {requests} AS r USING (request_id, generation) ORDER BY g.operation;")
    missing_route = "the granted evaluator authority has no configured route"
    phase("queue-enroll")
    write_config()
    subprocess.run([scheduler, "reconcile", config, "--once"], check=True, timeout=15, capture_output=True)
    assert sql(states) == "31:pending:1\n32:pending:1\n33:pending:1"
    consume(missing_route)
    # Model an upgrade after visiting the unrouted hold. A reader resuming
    # the bare v1 anchor would skip directly to the runnable producer.
    cursors = "hydra_queue_window_cursor"

    def scope(version):
        roster = [[route["authority"], route["claimant"]]]
        key = json.dumps([f"held-evaluation-v{version}", roster], separators=(",", ":"))
        return f"X'{key.encode().hex()}'"

    def marker():
        raw = sql(f"SELECT revision, CAST(anchor AS TEXT) FROM {cursors} WHERE scope = {scope(2)}")
        revision, _, anchor = raw.partition("|")
        return (int(revision), json.loads(anchor)) if anchor else None

    blocked = (1, {"after": "1:0:31", "through": "2"})
    assert marker() == blocked
    sql(f"UPDATE {cursors} SET scope = {scope(1)}, anchor = CAST('1:0:31' AS BLOB) WHERE scope = {scope(2)}")
    consume(missing_route)
    assert marker() == blocked
    with (work / "queue-consumer.log").open("w") as log:
        active = subprocess.Popen([scheduler, "execute-evaluations", config], stdout=log, stderr=subprocess.STDOUT)
        try:
            await_observation(
                lambda: marker() == (2, {"after": "2:0:32", "through": "2"}),
                "headless evaluator advanced its bounded page",
            )
            phase("queue-observe")
        finally:
            stop(active)
    consume(missing_route)
    consume()
    assert sql(states) == "31:pending:1\n32:pending:1\n33:pending:1"
    unblock(gate)
    phase("queue-seal")
    consume(missing_route)
    consume()
    assert sql(states) == "31:pending:1\n32:pending:1\n33:pending:1", "a seal alone released capacity"
    route["trustDirectSuccess"] = True
    write_config()
    sql(f"CREATE TRIGGER fail_consumer_release BEFORE UPDATE OF slot_held ON {grants} WHEN NEW.operation = '32' "
        "BEGIN SELECT RAISE(ABORT, 'injected cut before named release'); END;")
    consume(missing_route)
    consume("injected cut before named release")
    assert sql(states) == "31:pending:1\n32:succeeded:1\n33:pending:1"
    sql("DROP TRIGGER fail_consumer_release;")
    consume(missing_route)
    consume()
    assert sql(states) == "31:pending:1\n32:succeeded:0\n33:pending:1"
    started = [line.split()[0] for line in launches.read_text().splitlines()]
    assert sql(f"SELECT revision, CAST(anchor AS TEXT) FROM {cursors} WHERE scope = {scope(1)}") == "1|1:0:31"
    assert started.count("queue-fixture") == 1, "headless replacement restarted an existing producer"
    print("headless evaluator consumes a bounded named grant, streams before exit, and recovers exact release")


STREAM_ATTEMPT = "FROM hydra_eval_attempts WHERE invocation = '57' AND number = '1'"


def producer_sealed(journal):
    # Only this observation can be retried. In particular, never reissue a
    # write on an unavailable reply from the fault-injecting CLI below.
    try:
        # The outer poll owns the wait. Never block a sample on the writer.
        with contextlib.closing(sqlite3.connect(journal.as_uri() + "?mode=ro", uri=True, timeout=0)) as db:
            (count, outcome), = db.execute(f"SELECT next_ordinal, outcome {STREAM_ATTEMPT}")
    except sqlite3.OperationalError as exc:
        if getattr(exc, "sqlite_errorcode", None) == sqlite3.SQLITE_BUSY:
            return False
        raise
    if outcome is None:
        return False
    if (count, outcome) != (484, b'"completed"'):
        raise AssertionError((count, outcome))
    return True


def await_producer_seal(journal):
    # The polling helper bounds the start of each sample, not its return.
    budget = 45
    deadline = time.monotonic() + budget

    def sealed():
        # Keep the same process deadline as the other SQLite probes. Use
        # the SQLite error code rather than parsing localized CLI text.
        result = subprocess.check_output([sys.executable, __file__, "--seal", journal], timeout=5)
        assert result in (b"waiting\n", b"sealed\n"), result
        if result != b"sealed\n":
            return False
        if time.monotonic() >= deadline:
            raise RuntimeError("fixture timed out: producer seal")
        return True

    await_observation(sealed, "producer seal", timeout=budget)


def report_scenario(scheduler, phase, root, sqlite, port, launches, gate):
    work = root / "headless-reports"
    work.mkdir()
    registrations = work / "registrations.sqlite"
    ledger = work / "ledger.sqlite"
    config = work / "queue.json"
    placement = {"id": "realizer", "worker": "builder", "operation": "42", "claimant": "24", "profile": "build",
                 "targetStore": "daemon", "demand": [{"name": "builder", "units": 1}]}
    settings = {
        "sqlite": sqlite, "ledger": str(ledger), "pool": "streamed evaluation", "registrations": str(registrations),
        "evaluationScopes": ["stream"], "registrationPageSize": 1, "resourceLimits": [
            {"name": "producer", "maximum": 1}, {"name": "builder", "maximum": 1},
            {"name": "other", "maximum": 3}],
        "realizationBatch": 1,
        "realizationWorkers": [{"claimant": "26", "host": "127.0.0.1", "port": 1}],
        "evaluators": [{"authority": "fixture-evaluator-journal", "claimant": "23",
                        "host": "127.0.0.1", "port": port, "trustDirectSuccess": True}],
        "evaluationBatch": 1, "interval": 30, "materialization": {
            "reportPage": 1, "selections": [
                {"authority": "fixture-evaluator-journal", "profile": "stream", "name": [name],
                 "output": "out", "originStore": "daemon", "storeDir": "/nix/store", "placements": [placement]}
                for name in ("ready", "middle", "late", "absent")]},
    }

    def once(command, error=None):
        result = subprocess.run([scheduler, command, config, "--once"], capture_output=True, text=True, timeout=15)
        if error:
            assert result.returncode != 0 and error in result.stderr, result
        else:
            assert result.returncode == 0, result
        return result.stderr

    def sql(database, statement):
        return subprocess.check_output([sqlite, "-bail", "-cmd", ".timeout 2000", database, statement],
                                       text=True, timeout=5).strip()

    # Drop the first committed registration reply before Lean can confirm
    # the receipt. Fail one cursor write before submission and another
    # after commit. Record replies separately from the durable inventory.
    wrapper = work / "lose-receipt"
    wrapper.write_text(f"""#!{sys.executable}
import os, subprocess, sys
from pathlib import Path
sqlite = {sqlite!r}
args = [sqlite, *sys.argv[1:]]
databases = ({str(registrations)!r}, {str(ledger)!r})
db = next((i for i, arg in enumerate(args) if arg in databases), None)
if db is None:
    os.execv(sqlite, args)
# Inspect all statements together but preserve separate arguments for SQLite -bail.
commands = args[db + 1:]
batch = b"" if commands else sys.stdin.buffer.read()
sql = "\\n".join(commands).encode() if commands else batch
lost = Path({str(work / "lost")!r})
# Substitute only the requested transaction after startup validation.
redirect = lost.parent / "redirect"
if redirect.exists() and redirect.read_bytes() in sql:
    assert args[db] == databases[0]
    args[db] = str(lost.parent / "alternate.sqlite")
before = Path({str(work / "before-append")!r})
after = Path({str(work / "after-append")!r})
append = lost.exists() and b"INSERT INTO hydra_queue_report_rows" in sql
if append and not before.exists():
    before.touch()
    sys.exit("cursor write not sent")
answer = subprocess.run(args, input=batch, stdout=subprocess.PIPE, check=True)
if b"INSERT INTO hydra_realization_intents" in sql and not lost.exists():
    lost.touch()
    sys.exit("lost registration reply")
if b"INSERT INTO hydra_realization_intents" in sql:
    with Path({str(work / "receipts")!r}).open("ab") as receipts:
        end = b"hydra-batch-finished\\n"
        assert answer.stdout.endswith(b"\\n" + end), answer.stdout
        receipts.write(answer.stdout.removesuffix(end))
if append and (lost.parent / "drop-cursor").exists() and not after.exists():
    after.touch()
    sys.exit("lost cursor reply")
sys.stdout.buffer.write(answer.stdout)
""")
    wrapper.chmod(0o700)
    journal = root / "reports.sqlite"
    frontier = "SELECT next_ordinal FROM hydra_queue_report_cursor;"
    marker = "SELECT report_count, CAST(outcome AS TEXT) FROM hydra_queue_report_cursor;"
    producer = STREAM_ATTEMPT
    rows = "SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents ORDER BY request_id;"
    checkpoints = "SELECT observation FROM hydra_queue_materialized_grants;"
    held = "SELECT slot_held FROM hydra_resource_reserved_grants WHERE operation = '41';"
    phase("stream-enroll")
    # Provision two queues for identical enrollments, before either source
    # has an evaluation or realization identity.
    alternate = work / "alternate.sqlite"
    shutil.copyfile(registrations, alternate)
    config.write_text(json.dumps(settings | {
        "registrations": str(alternate), "ledger": str(work / "alternate-ledger.sqlite")}))
    once("reconcile")
    config.write_text(json.dumps(settings))
    once("reconcile")
    once("execute-evaluations")
    await_observation(lambda: sql(journal, f"SELECT next_ordinal {producer}") == "3", "open producer prefix")
    if not sql(ledger, frontier):
        once("execute-evaluations")
    assert sql(ledger, frontier) == "1" and not sql(registrations, rows)
    # A policy that covers the wrong names must fail before registration.
    binding = sql(registrations, "SELECT hex(binding) FROM hydra_jobset_runs")
    changed = bytes.fromhex(binding).replace(b'"ready"', b'"other"').hex()
    sql(registrations, f"UPDATE hydra_jobset_runs SET binding = X'{changed}'")
    once("execute-evaluations", "does not match the retained evaluation selections")
    assert not sql(registrations, rows) and sql(ledger, frontier) == "1"
    sql(registrations, f"UPDATE hydra_jobset_runs SET binding = X'{binding}'")
    settings["sqlite"] = str(wrapper)
    config.write_text(json.dumps(settings))
    # Refuse wrong configurations at startup without provisioning a file.
    missing = work / "missing.sqlite"
    config.write_text(json.dumps(settings | {"registrations": str(missing)}))
    once("execute-evaluations", "missing.sqlite")
    assert not missing.exists()
    config.write_text(json.dumps(settings | {"registrations": str(alternate)}))
    once("execute-evaluations", "inconsistent named queue")
    config.write_text(json.dumps(settings))

    # Redirect a single read or write after a successful open. Also try a
    # missing identity and a different worker pin with both role IDs intact.
    redirect = work / "redirect"
    allocation = "SELECT next_request, exhausted FROM hydra_realization_range"
    original = sql(registrations, allocation)
    lookup = "FROM hydra_jobset_runs WHERE invocation"
    ensure = "INSERT INTO hydra_realization_intents"
    for statement, mutation in [
        (lookup, None), (ensure, None),
        (lookup, "DELETE FROM hydra_queue_registration_identity"),
        (ensure, "INSERT INTO hydra_queue_ledger_pin VALUES (1, randomblob(32))"),
    ]:
        if mutation:
            shutil.copyfile(registrations, alternate)
            sql(alternate, mutation)
        redirect.write_text(statement)
        once("execute-evaluations", "hydra_source_guard")
        redirect.unlink()
        assert sql(ledger, frontier) == "1"
        for database in (alternate, registrations):
            assert sql(database, allocation) == original and not sql(database, rows)
    once("execute-evaluations", "lost registration reply")
    assert sql(ledger, frontier) == "1", "advanced despite a lost registration reply"
    first = sql(registrations, rows)
    keys = "SELECT request_id FROM hydra_realization_intents ORDER BY request_id;"
    first_key = sql(registrations, keys)
    assert first and first_key, "registration did not commit before reply loss"
    # Even an exact replay on another authority must fail before the
    # consumer can treat the key as confirmed and submit a checkpoint.
    shutil.copyfile(registrations, alternate)
    sql(alternate, "UPDATE hydra_queue_registration_identity SET evaluation=randomblob(32)")
    redirect.write_text(ensure)
    once("execute-evaluations", "hydra_source_guard")
    redirect.unlink()
    assert not (work / "receipts").exists() and not (work / "before-append").exists()
    assert sql(ledger, frontier) == "1"
    error = once("execute-evaluations", "cursor write not sent")
    assert "matching report page retained" not in error, error
    assert sql(ledger, frontier) == "1", "advanced without submitting the cursor write"
    assert sql(registrations, rows) == first and sql(registrations, keys) == first_key
    receipts = work / "receipts"
    reply = f"registered:{first_key}"
    assert receipts.read_text().splitlines() == [reply]

    evidence = json.loads(first)
    citation = evidence["headlessReport"]
    assert (citation["authority"], citation["invocation"], citation["attempt"], citation["ordinal"]) == (
        "fixture-evaluator-journal", "57", "1", "1")
    assert citation["name"] == ["ready"] and citation["output"] == "out"
    offer = evidence["placements"][0]
    descriptor = json.loads(offer["descriptor"].removeprefix("hydra-realization:1:"))
    assert descriptor["derivationPath"] == citation["derivation"] and offer["demand"] == placement["demand"]
    assert sql(registrations, "SELECT invocation FROM hydra_realization_intents;") == "1"
    once("reconcile")
    assert sql(ledger, held) == "1"
    # Registration stores unsigned request IDs biased into SQLite's signed range.
    # Compare the complete issued proposal before and after replay of the report.
    grant = """SELECT json_array(request_id, generation, operation, claimant, expected, assignment,
                     slot_held, json(CAST(descriptor AS TEXT)))
               FROM hydra_resource_reserved_grants WHERE operation = '42';"""
    issued = sql(ledger, grant)
    assert json.loads(issued) == [
        str((1 << 63) + int(first_key)), "0", offer["operation"], offer["claimant"], None, "0", 1,
        {"work": offer["descriptor"], "demand": offer["demand"]},
    ]
    assert sql(ledger, frontier) == "1", "realization waited for the interrupted checkpoint"
    assert sql(ledger, checkpoints) == "", "the producer sealed before its realization grant"

    assert sql(journal, f"SELECT outcome IS NULL {producer}") == "1"
    unblock(gate)

    await_producer_seal(journal)
    # A wider retry can finish only the accepted row, without borrowing
    # the new producer marker or advancing over an unaccepted answer.
    settings["materialization"]["reportPage"] = 2
    config.write_text(json.dumps(settings))
    third = "invocation = '57' AND number = '1' AND ordinal = '2'"
    original = sql(journal, f"SELECT hex(report) FROM hydra_eval_reports WHERE {third}")
    conflict = bytes.fromhex(original).replace(b'"ready"', b'"noise"').hex()
    sql(journal, f"UPDATE hydra_eval_reports SET report = X'{conflict}' WHERE {third}")
    once("execute-evaluations")
    assert sql(ledger, held) == "0" and sql(ledger, frontier) == "2"
    assert sql(ledger, marker) == "|"
    assert not sql(ledger, "SELECT 1 FROM hydra_queue_report_pending")
    settings["materialization"]["reportPage"] = 1
    config.write_text(json.dumps(settings))
    once("execute-evaluations", "conflicting evaluator binding at ordinal 2")
    assert sql(ledger, frontier) == "2" and not sql(ledger, "SELECT 1 FROM hydra_queue_report_pending")
    sql(journal, f"UPDATE hydra_eval_reports SET report = X'{original}' WHERE {third}")
    assert receipts.read_text().splitlines() == [reply, reply]
    once("execute-evaluations")
    assert receipts.read_text().splitlines() == [reply, reply]
    assert sql(ledger, grant) == issued, "report replay changed the issued realization"
    assert sql(registrations, keys) == first_key
    assert sql(ledger, frontier) == "3" and sql(ledger, marker) == '484|"completed"'
    assert sql(registrations, rows) == first and sql(ledger, checkpoints) == ""
    original_marker = sql(journal, f"SELECT hex(outcome) {producer}")
    changed_marker = json.dumps({"commandFailed": {"exitCode": 2, "stderr": "late"}}).encode().hex()
    change = "UPDATE hydra_eval_attempts SET outcome = {} WHERE invocation = '57' AND number = '1'"
    sql(journal, change.format(f"X'{changed_marker}'"))
    once("execute-evaluations", "conflictingTerminal")
    assert sql(ledger, frontier) == "3" and sql(ledger, marker) == '484|"completed"'
    sql(journal, change.format("NULL"))
    (work / "drop-cursor").touch()
    settings["materialization"]["reportPage"] = 1
    config.write_text(json.dumps(settings))
    error = once("execute-evaluations", "lost cursor reply")
    assert error.count("matching report page retained") == 1, error
    assert "(matching report page retained at cursor 4)" in error, error
    assert sql(registrations, rows) == first and sql(registrations, keys) == first_key
    settings["sqlite"] = sqlite
    assert sql(ledger, marker) == '484|"completed"', "a snapshot without a seal erased the first terminal"
    assert sql(ledger, checkpoints) == "" and sql(ledger, frontier) == "4"
    # Record each committed page against its inventory round. This checks
    # the drain bound without timing the scheduler or assuming full slices.
    sql(ledger, """
        CREATE TABLE fixture_pages(revision INTEGER NOT NULL, next INTEGER NOT NULL);
        CREATE TRIGGER fixture_page AFTER UPDATE OF next_ordinal ON hydra_queue_report_cursor BEGIN
          INSERT INTO fixture_pages VALUES (
            (SELECT revision FROM hydra_queue_window_cursor
             WHERE CAST(scope AS TEXT) = '"headless-selected-reports-v2"'), NEW.next_ordinal);
        END;
    """)
    del settings["interval"], settings["materialization"]["reportPage"]
    config.write_text(json.dumps(settings))
    # The first round ends at operation 43 even after 44 arrives. The next
    # starts at 42 with 45 already held. Omitted routes expose visits while
    # keeping the same assignments charged throughout the report backlog.
    base = (1 << 63) + int(first_key)
    cursor = """SELECT json_array(revision, json(CAST(anchor AS TEXT)))
                FROM hydra_queue_window_cursor
                WHERE CAST(scope AS TEXT) = '["held-realization-v2",["26"]]';"""
    for turn, (offset, through) in enumerate(((0, 1), (1, 1), (0, 3)), 1):
        operation = 42 + turn
        phase(f"arrival-{operation}")
        arrived = ("SELECT request_id, generation, assignment, slot_held "
                   f"FROM hydra_resource_reserved_grants WHERE operation = '{operation}'")
        # One evaluation turn per realization turn, one registration per
        # page. The last registration ended the preceding round.
        for _ in range(2 * (turn + 1)):
            once("reconcile")
            if sql(ledger, arrived):
                break
        assert sql(ledger, arrived) == f"{base + turn}|0|0|1", sql(ledger, arrived)
        error = once("execute-realizations", "no route for this realization claimant")
        visits = [line for line in error.splitlines() if line.startswith("hydra-scheduler: held realization ")]
        key = f"{base + offset}:0:{42 + offset}"
        assert visits == [f"hydra-scheduler: held realization {key}: no route for this realization claimant"], error
        saved = json.loads(sql(ledger, cursor))
        assert saved == [turn, {"after": key, "through": str(base + through)}], saved
        assert sql(ledger, grant) == issued
        once("execute-evaluations")
        assert sql(ledger, frontier) == str(4 + 32 * turn)
        assert sql(ledger, checkpoints) == ""
        observed = sql(registrations, rows).splitlines()
        assert len(observed) == 1 + turn + (turn == 3), observed
    middle = observed[-1]
    cited = json.loads(middle)["headlessReport"]
    assert (cited["invocation"], cited["attempt"], cited["name"], cited["output"], cited["ordinal"]) == (
        "57", "1", ["middle"], "out", "99")
    process = subprocess.Popen([scheduler, "execute-evaluations", config], stderr=subprocess.PIPE, text=True)
    try:
        # Wait for the final worker to return and the grant window to
        # rotate. Another append against the completed frontier would fail.
        rotated = """SELECT revision > (SELECT max(revision) FROM fixture_pages)
                     FROM hydra_queue_window_cursor WHERE CAST(scope AS TEXT) = '"headless-selected-reports-v2"';"""
        await_observation(lambda: sql(ledger, checkpoints) == "484" and sql(ledger, rotated) == "1",
                          "complete retained report backlog", timeout=45)
    finally:
        stop(process)
    errors = process.stderr.read()
    assert not errors, errors
    sizes = [int(s) for s in sql(ledger, "SELECT count(*) FROM fixture_pages GROUP BY revision").splitlines()]
    assert sum(sizes) == 15 and 1 < max(sizes) <= 8, sizes
    assert sql(ledger, frontier) == "484" and sql(ledger, marker) == '484|"completed"'
    frontiers = sql(ledger, "SELECT next FROM fixture_pages ORDER BY rowid")
    assert list(map(int, frontiers.splitlines())) == list(range(36, 485, 32)), frontiers
    sql(journal, change.format(f"X'{original_marker}'"))
    retained = sql(ledger, "SELECT ordinal, hex(report) FROM hydra_queue_report_rows ORDER BY CAST(ordinal AS INTEGER)")
    assert retained == sql(journal, "SELECT ordinal, hex(report) FROM hydra_eval_reports "
                                   "WHERE invocation = '57' AND number = '1' ORDER BY ordinal")
    once("execute-evaluations")
    early, *arrivals, replayed, late = sql(registrations, rows).splitlines()
    assert [json.loads(row)["placements"][0]["operation"] for row in arrivals] == ["43", "44", "45"]
    assert replayed == middle
    holds = """SELECT operation, assignment, slot_held FROM hydra_resource_reserved_grants
               WHERE claimant IN ('24', '25') ORDER BY operation"""
    assert sql(ledger, holds).splitlines() == [f"{n}|0|1" for n in range(42, 46)]
    assert sql(ledger, grant) == issued
    assert early == first, "cold replay changed the original intent evidence"
    assert sql(registrations, keys).splitlines()[0] == first_key
    cited = json.loads(late)["headlessReport"]
    assert (cited["invocation"], cited["attempt"], cited["name"], cited["output"], cited["ordinal"]) == (
        "57", "1", ["late"], "out", "483")
    assert [line.split()[0] for line in launches.read_text().splitlines()].count("stream-fixture") == 1
    settings["materialization"]["selections"][0]["placements"][0]["targetStore"] = "local"
    config.write_text(json.dumps(settings))
    once("execute-evaluations", "different report selection policy")
    print("lost registration reply recovered before evaluator exit, held visits 42/43/42 "
          "under three arrivals and selected reports 99 and 483 recovered after release")


def main(lean, test, evaluator, sqlite, bash, location, gateway=None, scheduler=None):
    work = Path(location).resolve(strict=True)
    gate = work / "ci-fixture"
    named_gate = work / "named-fixture"
    queue_gate = work / "queue-fixture"
    stream_gate = work / "stream-fixture"
    launches = work / "launches"
    for name in ("ci-fixture", "named-fixture", "queue-fixture", "stream-fixture", "first", "second", "detached"):
        os.mkfifo(work / name)
    producer = work / "producer"
    producer.write_text(
        f"#!{bash}\n"
        'source=${!#}\n'
        'if [[ $source == detached ]]; then\n'
        '  exec 3<> "$HYDRA_FIXTURE_GATES/detached"\n'
        '  : > "$HYDRA_FIXTURE_GATES/descendant-started"\n'
        '  IFS= read -r -t 45 _ <&3\n'
        '  : > "$HYDRA_FIXTURE_GATES/descendant-exited"\n'
        '  exit 0\n'
        'fi\n'
        'printf "%s %s\\n" "$source" "$$" >> "$HYDRA_FIXTURE_LAUNCHES"\n'
        'if [[ $source == stream-fixture ]]; then\n'
        '  printf "%s\\n" \'{"attrPath":["noise"],"drvPath":"/nix/store/fixture-noise.drv","outputs":{"out":null}}\'\n'
        '  printf "%s\\n" \'{"attrPath":["ready"],"drvPath":"/nix/store/fixture-ready.drv","outputs":{"out":null}}\'\n'
        '  printf "%s\\n" \'{"drvPath":"/nix/store/fixture-ready.drv","attrPath":["ready"],"outputs":{"out":null}}\'\n'
        'else\n'
        '  printf "%s\\n" \'{"attrPath":["ready"],"drvPath":"ready.drv","outputs":{"out":null}}\'\n'
        'fi\n'
        'if [[ $source == first && -e "$HYDRA_FIXTURE_GATES/detach-first" ]]; then\n'
        '  "$0" detached </dev/null >/dev/null 2>&1 &\n'
        '  exit 79\n'
        'fi\n'
        'exec 3<> "$HYDRA_FIXTURE_GATES/$source"\n'
        'IFS= read -r -t 45 _ <&3\n'
        'if [[ $source == stream-fixture ]]; then\n'
        '  for ((n=0; n<480; n++)); do\n'
        '  if ((n == 96)); then\n'
        '  printf "%s\\n" \'{"attrPath":["middle"],"drvPath":"/nix/store/fixture-middle.drv","outputs":{"out":null}}\'\n'
        '  else\n'
        '  printf "%s\\n" \'{"attrPath":["noise"],"drvPath":"/nix/store/fixture-noise.drv","outputs":{"out":null}}\'\n'
        '  fi\n'
        '  done\n'
        '  printf "%s\\n" \'{"attrPath":["late"],"drvPath":"/nix/store/fixture-late.drv","outputs":{"out":null}}\'\n'
        'fi\n'
    )
    producer.chmod(0o700)
    config = work / "evaluator.json"
    config.write_text(json.dumps({
        "sqlite": sqlite,
        "iets": str(producer),
        "journal": str(work / "reports.sqlite"),
        "profiles": [{"key": "pinned", "source": "ci-fixture"},
                     {"key": "named", "source": "named-fixture"},
                     {"key": "queue", "source": "queue-fixture"},
                     {"key": "stream", "source": "stream-fixture"},
                     {"key": "first", "source": "first"}, {"key": "second", "source": "second"}],
    }))
    port = allocate_port()
    env = os.environ | {"HYDRA_FIXTURE_GATES": str(work), "HYDRA_FIXTURE_LAUNCHES": str(launches)}
    with (work / "evaluator.log").open("w") as log:
        process = subprocess.Popen([evaluator, config, f"127.0.0.1:{port}"], stdout=log,
                                   stderr=subprocess.STDOUT, env=env)

        def phase(name):
            subprocess.run([lean, "-DwarningAsError=true", "--run", test, name, sqlite,
                            str(work), str(port), str(producer)], check=True, timeout=30)

        try:
            await_server(process, port)
            phase("start")
            phase("reopen")
            unblock(gate)
            phase("settle")
            phase("replace")
            assert len(launches.read_text().splitlines()) == 1, "Start ran the producer more than once"
            if gateway is not None:
                gateway_scenario(gateway, work, port, sqlite, producer, launches)
                sharded_scenario(gateway, evaluator, work / "sharded", sqlite)
            phase("named-start")
            phase("named-reopen")
            unblock(named_gate)
            phase("named-settle")
            started = [line.split()[0] for line in launches.read_text().splitlines()]
            assert started.count("named-fixture") == 1, "named capacity recovery started a second producer"
            if scheduler is not None:
                queue_scenario(scheduler, phase, work, sqlite, port, launches, queue_gate)
                report_scenario(scheduler, phase, work, sqlite, port, launches, stream_gate)
        finally:
            for producer_gate in (gate, named_gate, queue_gate, stream_gate):
                with contextlib.suppress(OSError):
                    release(producer_gate)
            stop(process)

    print("scalar and named remote evaluation grants, report delivery, quiescence, and exact recovery passed")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--seal":
        print("sealed" if producer_sealed(Path(sys.argv[2])) else "waiting")
    else:
        main(*sys.argv[1:])

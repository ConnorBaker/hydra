"""Run the rendered headless registration path against a private PostgreSQL socket."""

import json
import os
import runpy
import shutil
import signal
import socket
import subprocess
import sys
import time
from contextlib import ExitStack, contextmanager
from http.client import HTTPConnection
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory


def run(*args):
    return subprocess.check_output(args, timeout=20, text=True).strip()


def free_port():
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        return probe.getsockname()[1]


@contextmanager
def serve(args, work, port=None, *, crash_on_exit=False):
    with NamedTemporaryFile(dir=work) as output, subprocess.Popen(args, cwd=work, stderr=output) as process:
        log = Path(output.name)
        try:
            for _ in range(100):
                if process.poll() is not None:
                    raise RuntimeError(log.read_text())
                if port is None:
                    if "Hydra reconciliation started" in log.read_text():
                        break
                    time.sleep(0.1)
                    continue
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=1):
                        break
                except OSError:
                    time.sleep(0.1)
            else:
                raise TimeoutError(log.read_text())
            yield
            if process.poll() is not None:
                raise RuntimeError(f"{args[0]} exited early: {log.read_text()}")
            if crash_on_exit:
                process.kill()
                assert process.wait(timeout=5) == -signal.SIGKILL
        finally:
            process.terminate()
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()


@contextmanager
def ingress(work, locations):
    # The health checker stays up across both gateway lifetimes. Both nginx
    # processes use the role's locations. Neither hop retries a POST.
    with ExitStack() as stack:
        probes = [stack.enter_context(socket.socket()) for _ in range(5)]
        for probe in probes:
            probe.bind(("127.0.0.1", 0))
        public, front_a, front_b, a, b = [s.getsockname()[1] for s in probes]

    def front(port, gateway, *, crash=False):
        directory = work / f"nginx-{port}"
        directory.mkdir()
        nginx = directory / "nginx.conf"
        nginx.write_text(f"""
            daemon off;
            master_process off;
            pid nginx.pid;
            events {{}}
            http {{
                log_format route '$request_method $status $server_port $upstream_addr';
                access_log {work}/routes.log route;
                proxy_next_upstream off;
                server {{
                    listen 127.0.0.1:{port};
                    add_header X-Test-Front {port} always;
                    {locations.replace('@gateway@', str(gateway))}
                }}
            }}
        """)
        return serve(["nginx", "-p", directory, "-e", "stderr", "-c", nginx], directory,
                     port, crash_on_exit=crash)

    proxy = work / "haproxy.conf"
    proxy.write_text(f"""
        listen private
            bind 127.0.0.1:{public}
            mode http
            timeout client 10s
            timeout server 10s
            timeout connect 1s
            retries 0
            option httpchk
            http-check send meth GET uri /api/v1/jobsets ver HTTP/1.1 hdr Host localhost
            http-check expect status 200
            default-server check inter 500ms fall 1 rise 1 init-state fully-down
            server first 127.0.0.1:{front_a}
            server second 127.0.0.1:{front_b} backup
    """.strip() + "\n")
    with ExitStack() as selected, front(front_b, b), serve(["haproxy", "-db", "-f", proxy], work, public):
        selected.enter_context(front(front_a, a, crash=True))
        yield public, a, b, front_a, front_b, selected.close


def probe(port, path="/api/v1/jobsets"):
    client = HTTPConnection("127.0.0.1", port, timeout=8)
    try:
        client.request("GET", path)
        response = client.getresponse()
        return response.status, response.getheader("X-Test-Front")
    finally:
        client.close()


def status(port, path="/api/v1/jobsets"):
    return probe(port, path)[0]


def trigger(port, token, *, force=False, discard_after=None):
    client = HTTPConnection("127.0.0.1", port, timeout=8)
    try:
        client.request("POST", "/api/v1/jobsets/demo/hello/trigger",
                       json.dumps({"force": force, "triggerId": token}),
                       {"Content-Type": "application/json"})
        if discard_after:
            discard_after()
            return
        response = client.getresponse()
        assert response.status == (409 if force else 202), response.read()
        result = json.load(response)
        if force:
            assert result["code"] == "trigger_conflict"
        else:
            assert result["accepted"] is True and result["durable"] is True
            assert type(result["runId"]) is int and result["runId"] > 0
            assert type(result["replayed"]) is bool
        return result
    finally:
        client.close()


def check(binary, profile, work, evaluator_binary, worker_socket, pair, locations):
    gateway = profile["gateway"]
    remote = gateway["remote"]
    registry = remote["registry"]
    worker = profile["worker"]
    assert worker["ledger"] == registry | remote["reservations"] | {"durableLaunches": True}
    assert worker["profiles"] == remote["realizationWorker"]["profiles"]
    assert profile["evaluator"]["profiles"] == [
        {k: gateway["jobsets"][0][k] for k in ("source", "evaluationArgs")}
        | {"key": remote["profiles"][0]["profile"]}
    ]
    assert remote["headlessReconciliation"] and registry["backend"] == "postgres"
    assert "sslmode=verify-full" in profile["serviceFile"].splitlines()
    assert "target_session_attrs=read-write" in profile["serviceFile"].splitlines()

    # Keep both RPC targets private. The reserved worker socket never listens.
    for role in ("evaluator", "realizationWorker"):
        remote[role]["host"] = "127.0.0.1"
    service = registry["postgres"]["service"]
    assert profile["serviceFile"].splitlines()[0] == f"[{service}]"
    service_file = work / "pg_service.conf"
    service_file.write_text(f"[{service}]\nhost={work}/writer\ntarget_session_attrs=read-write\nuser=postgres\ndbname=postgres\n")
    registry["postgres"]["serviceFile"] = str(service_file)
    registry["executable"] = shutil.which("psql")
    # Reuse the execution profile and a deterministic Iets-compatible report.
    evaluator = profile["evaluator"]
    producer = work / "producer"
    launches = work / "launches"
    target, = worker["profiles"]
    report = {"attrPath": ["greeting"], "drvPath": target["derivationPath"],
              "outputs": {"out": target["outputPath"]}}
    producer.write_text(
        f"#!{sys.executable}\n"
        f"with open({str(launches)!r}, 'a') as out: print(1, file=out)\n"
        f"print({json.dumps(report)!r}, flush=True)\n"
        "import os, time\n"
        "deadline = time.monotonic() + 60\n"
        f"while not os.path.exists({str(work / 'release')!r}):\n"
        "    if time.monotonic() >= deadline: raise TimeoutError('producer gate')\n"
        "    time.sleep(0.05)\n"
    )
    producer.chmod(0o700)
    evaluator["iets"] = gateway["tools"]["iets"] = remote["evaluator"]["iets"] = str(producer)
    evaluator["sqlite"] = shutil.which("sqlite3")
    evaluator["journal"] = str(work / "reports.sqlite")
    evaluator_config = work / "evaluator.json"
    evaluator_config.write_text(json.dumps(evaluator))
    worker_socket.bind(("127.0.0.1", 0))
    remote["realizationWorker"]["port"] = worker_socket.getsockname()[1]
    port = free_port()
    with serve([evaluator_binary, evaluator_config, f"127.0.0.1:{port}"], work, port), \
            ingress(work, locations) as endpoints:
        remote["evaluator"]["port"] = port
        try:
            reconcile(binary, gateway, launches, work, pair, endpoints)
        finally:
            (work / "release").touch()


class WriterPair:
    """The test owns both postmasters and every application client."""

    def __init__(self, work, fixture):
        self.fixture = runpy.run_path(fixture)
        pg_ctl = shutil.which("pg_ctl")
        if pg_ctl is None:
            raise FileNotFoundError("pg_ctl")
        self.spec = {"root": work, "pg": Path(pg_ctl).parent}
        self.old, self.new = self.fixture["OLD"], self.fixture["NEW"]
        self.writer = work / "writer"

    def start(self):
        self.fixture["setup_primary"](self.spec)
        self.writer.symlink_to(f"{self.old}-socket")

    def stop(self):
        self.fixture["stop_servers"](self.spec)

    def pause_standby(self):
        self.fixture["setup_standby"](self.spec)
        query = self.fixture["query"]
        query(self.spec, self.new, "SELECT pg_wal_replay_pause()")
        self.fixture["wait_for"]("paused replay", lambda: query(
            self.spec, self.new, "SELECT pg_get_wal_replay_pause_state()") == "paused")

    def handoff(self):
        # All Hydra database clients have stopped. The fixture exclusively
        # controls admission, PostgreSQL lifecycle and this direct standby.
        def old(statement):
            return self.fixture["query"](self.spec, self.old, statement)

        def new(statement):
            return self.fixture["query"](self.spec, self.new, statement)

        assert old("SELECT count(*) FROM pg_stat_activity WHERE backend_type = 'client backend' "
                   "AND pid <> pg_backend_pid()") == "0"
        record = "SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r"
        original = old(record)
        assert original
        identity = old("SELECT system_identifier FROM pg_control_system()")
        cutoff = old("SELECT pg_current_wal_flush_lsn()")
        self.fixture["wait_for"]("received trigger", lambda: new(
            f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}'::pg_lsn") == "t")
        assert new(record) == ""

        primary = self.spec["root"] / self.old
        stopped = False
        applied = f"""SELECT pg_is_in_recovery()
            AND (SELECT system_identifier FROM pg_control_system()) = {identity}
            AND (SELECT timeline_id FROM pg_control_checkpoint()) = 1
            AND current_setting('recovery_target_timeline') = 'current'
            AND pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn"""

        def promote():
            # The supervisor never restarts this incarnation. A failed SQL
            # probe alone would supply no evidence of exclusion.
            if not stopped or self.fixture["pg"](self.spec, "pg_ctl", "-D", primary, "status",
                                                 check=False).returncode != 3:
                return "unfenced"
            if new(applied) != "t" or new(record) != original:
                return "missing-prefix"
            assert new("SELECT pg_promote(true, 10)") == "t"
            return "promoted"

        assert promote() == "unfenced"
        self.fixture["pg"](self.spec, "pg_ctl", "-D", primary, "-w", "-t", "15",
                           "-m", "immediate", "stop")
        stopped = True
        assert new(f"SELECT pg_last_wal_replay_lsn() < '{cutoff}'::pg_lsn") == "t"
        assert promote() == "missing-prefix"
        assert new("SELECT pg_is_in_recovery()") == "t"
        new("SELECT pg_wal_replay_resume()")
        self.fixture["wait_for"]("applied trigger", lambda: new(applied) == "t")
        assert promote() == "promoted"
        assert new("SELECT pg_is_in_recovery()") == "f"
        assert new("SHOW transaction_read_only") == "off"
        assert new(record) == original
        successor = self.writer.with_name("successor")
        successor.symlink_to(f"{self.new}-socket")
        successor.replace(self.writer)
        return original


def interrupt_poller(binary, config, work, sql, wait_for, public, replay, row, target):
    """Crash the only poller after both grants, before the evaluator seals its report."""
    schemas = ("hydra_reserved_evaluation", "hydra_reserved_launch_completion")
    relations = ["hydra_jobset_run_registry.runs", "hydra_realization_registration.bindings"]
    relations.extend(f"{schema}.{table}" for schema in schemas
                     for table in ("recoverable_requests", "recoverable_grants", "slot_grants"))
    # Scalar subqueries reject a second registration or grant.
    columns = ", ".join(f"(SELECT row_to_json(r) FROM {table} r)" for table in relations)

    def history():
        return json.loads(sql(f"SELECT json_build_array({columns}, "
                              "(SELECT count(*) FROM hydra_reserved_launch_completion.launches))"))

    def journal():
        entry, = json.loads(run("sqlite3", "-readonly", "-json", "-cmd", ".timeout 5000",
                                work / "reports.sqlite", """
            SELECT invocation, number, ordinal, next_ordinal, hex(source) AS source, hex(report) AS report,
                   CAST(outcome AS TEXT) AS outcome, (SELECT count(*) FROM hydra_eval_prelaunch) AS prelaunch
            FROM hydra_eval_attempts LEFT JOIN hydra_eval_reports USING (invocation, number)
        """))
        return entry

    def blob(value):
        assert value.startswith("\\x")
        return bytes.fromhex(value[2:])

    def pending(request_id, request, grant, slot):
        assert all(r["request_id"] == request_id and r["generation"] == 0 for r in (request, grant, slot))
        assert request["state"] == "pending" and slot["held"]
        assert request["winning_operation"] == grant["operation"] == slot["operation"] == 0
        assert grant["assignment"] == grant["claimant"] == 0 and grant["expected"] is None

    with serve([binary, "--reconcile", config], work, crash_on_exit=True):
        wait_for("a charged build before the evaluator seal", lambda: sql(
            "SELECT 1 FROM hydra_reserved_launch_completion.slot_grants WHERE held") == "1")
        held = history()
        registered, intent, evaluation, producer_grant, slot, build, grant, build_slot, launches = held
        assert registered == row and launches == 0
        invocation = row["invocation"]
        assert intent["invocation"] == invocation and int(intent["attempt"]) == int(intent["ordinal"]) == 0
        pending(invocation, evaluation, producer_grant, slot)
        pending(intent["request_id"], build, grant, build_slot)
        producer = json.loads(blob(row["binding"]))["producer"]
        source = bytes(producer["journalSource"])
        assert json.loads(blob(producer_grant["descriptor"])) == dict(
            invocation=str(invocation), attempt="0", authority=producer["authority"],
            profile=producer["profile"], operation=producer["operation"], profileBinding=source.decode())
        opened = journal()
        assert int(opened["invocation"]) == invocation and int(opened["number"]) == int(opened["ordinal"]) == 0
        assert opened["next_ordinal"] == "1" and opened["outcome"] is None and opened["prelaunch"] == 0
        assert bytes.fromhex(opened["source"]) == b"\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + source
        job = json.loads(bytes.fromhex(opened["report"]))
        assert job["attrPath"] == json.loads(blob(intent["name"])) == ["greeting"]
        assert job["drvPath"] == target["derivationPath"] and job["outputs"]["out"] == target["outputPath"]
        assert blob(intent["selection"]).decode() == target["outputName"] == "out"
        assert json.loads(blob(intent["evidence"])) == {
            "derivationPath": job["drvPath"], "outputs": [["out", job["outputs"]["out"]]],
        }
        descriptor = blob(grant["descriptor"]).decode()
        assert descriptor.startswith("hydra-realization:1:")
        assert json.loads(descriptor.removeprefix("hydra-realization:1:")) == {
            **{key: value for key, value in target.items() if key != "key"},
            "profile": target["key"], "storeDir": "/nix/store",
        }

    assert history() == held and journal() == opened
    assert trigger(public, "lost") == replay
    assert history() == held and journal() == opened
    (work / "release").touch()
    sealed = opened | {"outcome": '"completed"'}
    wait_for("the evaluator to seal the original report without a poller", lambda: journal() == sealed)
    assert history() == held

    def recovered():
        assert history() == [row, intent, evaluation | {"state": "succeeded"}, producer_grant,
                             slot | {"held": False}, build, grant, build_slot, 0]
        assert journal() == sealed
        print("Recovered the sealed report after poller loss with the same pending, unconsumed build grant.")

    return recovered


def lose_ingress(endpoints, wait_for, sql, posts, settled, previous, held):
    """Crash only the active nginx process after the fourth commit."""
    public, first, replacement, front_a, front_b, lose_front = endpoints
    records = "SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r ORDER BY invocation"
    identity = """SELECT system_identifier, pg_postmaster_start_time(), current_setting('data_directory')
                  FROM pg_control_system()
                  WHERE NOT pg_is_in_recovery() AND NOT current_setting('transaction_read_only')::bool"""
    writer = sql(identity)
    assert writer

    # Both gateways must stay healthy. A generic 200 could still come from the backup.
    assert status(first) == status(replacement) == 200
    assert probe(front_a) == (200, str(front_a)) and probe(front_b) == (200, str(front_b))
    wait_for("HAProxy serving the primary front", lambda: probe(public) == (200, str(front_a)))
    before = posts()
    trigger(public, "front-loss", discard_after=lambda: wait_for("discarded POST", lambda: posts() != before))
    accepted = before + [f"POST 202 {front_a} 127.0.0.1:{first}"]
    assert posts() == accepted
    committed = sql(records)
    row, = (r for r in map(json.loads, committed.splitlines())
            if bytes.fromhex(r["trigger_id"][2:]) == b"front-loss")
    fourth = str(row["invocation"])
    assert fourth not in previous

    start = time.monotonic()
    lose_front()
    try:
        probe(front_a)
    except ConnectionRefusedError:
        pass
    else:
        raise AssertionError("the killed nginx still answered")

    def using_backup():
        try:
            return probe(public) == (200, str(front_b))
        except (ConnectionError, TimeoutError):
            return False

    wait_for("HAProxy serving the surviving front", using_backup)
    replay = trigger(public, "front-loss")
    assert replay["replayed"] and str(replay["runId"]) == fourth
    elapsed = time.monotonic() - start
    assert sql(records) == committed
    assert settled(previous + [fourth]) == held
    fresh = trigger(public, "after-front-loss")
    fifth = str(fresh["runId"])
    assert not fresh["replayed"] and fifth not in previous + [fourth]
    assert settled(previous + [fourth, fifth]) == held
    evaluated = time.monotonic() - start
    added, = set(sql(records).splitlines()) - set(committed.splitlines())
    new = json.loads(added)
    assert str(new["invocation"]) == fifth and bytes.fromhex(new["trigger_id"][2:]) == b"after-front-loss"
    assert posts() == accepted + [f"POST 202 {front_b} 127.0.0.1:{replacement}"] * 2
    assert status(first) == status(replacement) == 200
    assert probe(front_b) == probe(public) == (200, str(front_b))
    assert sql(identity) == writer
    print(f"Replayed run {fourth} through {public} {elapsed:.3f}s after losing nginx {front_a}. "
          f"Fresh run {fifth} submitted through {front_b} and evaluated in {evaluated:.3f}s from loss.")


def reconcile(binary, gateway, launches, work, pair, endpoints):
    config = work / "gateway.json"
    config.write_text(json.dumps(gateway))

    def sql(statement):
        return run("psql", "-XAtw", "-h", work / "writer", "-U", "postgres", "-c", statement)

    # Ensure the very same profile opens in the listener-free controller.
    with serve([binary, "--reconcile", config], work):
        assert sql("SELECT count(*) FROM hydra_jobset_run_registry.runs") == "0"

    runs = "SELECT invocation FROM hydra_jobset_run_registry.runs"
    record = "SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r"
    public, first, replacement, front_a, front_b, _ = endpoints
    wait_for = pair.fixture["wait_for"]

    def posts():
        return [line for line in (work / "routes.log").read_text().splitlines()
                if line.startswith("POST ")]

    with serve([binary, config, str(first)], work, first):
        wait_for("healthy first gateway", lambda: status(public) == 200)
        assert status(public, "/") == 404
        pair.pause_standby()
        # Hold the socket until nginx records completion, then close unread.
        trigger(public, "lost", discard_after=lambda: wait_for("original POST", posts))
        assert posts() == [f"POST 202 {front_a} 127.0.0.1:{first}"]
        committed = sql(record)
        row = json.loads(committed)
        assert bytes.fromhex(row["trigger_id"][2:]) == b"lost"
        original = str(row["invocation"])

    down = time.monotonic()
    wait_for("no healthy gateway", lambda: status(public) == 503)
    handoff = pair.handoff()
    assert handoff == committed
    assert sql(record) == committed

    def settled(expected):
        # Account for every invocation in each history, including extra grants.
        goal = sorted(expected)
        deadline = time.monotonic() + 30
        while True:
            released = sql("SELECT request_id FROM hydra_reserved_evaluation.slot_grants "
                           "WHERE NOT held").splitlines()
            bindings = sql("SELECT invocation FROM hydra_realization_registration.bindings").splitlines()
            grant = sql("SELECT row_to_json(g) FROM hydra_reserved_launch_completion.slot_grants g")
            if sorted(released) == sorted(bindings) == goal and grant:
                break
            if time.monotonic() >= deadline:
                raise TimeoutError((goal, released, bindings, grant))
            time.sleep(0.15)
        assert sorted(sql(runs).splitlines()) == goal
        assert sql("SELECT count(*) FROM hydra_reserved_evaluation.slot_grants WHERE held") == "0"
        succeeded = sql("SELECT request_id FROM hydra_reserved_evaluation.recoverable_requests "
                        "WHERE state = 'succeeded'").splitlines()
        assert sorted(succeeded) == goal
        reports = run("sqlite3", "-readonly", "-cmd", ".timeout 5000", work / "reports.sqlite",
                      "SELECT invocation FROM hydra_eval_reports").splitlines()
        assert sorted(reports) == goal, reports
        assert launches.read_text().splitlines() == ["1"] * len(goal)
        assert sql("SELECT count(*) FROM hydra_reserved_launch_completion.launches") == "0"
        held = json.loads(grant)  # Also rejects multiple grant rows.
        assert held["held"]
        assert str(held["request_id"]) == sql("SELECT request_id FROM hydra_realization_registration.bindings "
                                              f"WHERE invocation = {original}")
        return held

    assert status(public) == 503
    with serve([binary, config, str(replacement)], work, replacement):
        wait_for("healthy replacement", lambda: status(public) == 200)
        replay = trigger(public, "lost")
        assert replay["replayed"] is True and str(replay["runId"]) == original
        print(f"Replayed run {original} through {public} ({first} to {replacement}) "
              f"{time.monotonic() - down:.3f}s after stopping the first gateway")
        trigger(public, "lost", force=True)
        assert sql(record) == committed
        assert sql("SELECT count(*) FROM hydra_reserved_evaluation.slot_grants") == "0"
        assert not launches.exists()

        # No wake-up follows either the original commit or the later evaluator seal.
        recovered = interrupt_poller(binary, config, work, sql, wait_for, public, replay, row,
                                     gateway["remote"]["realizationWorker"]["profiles"][0])
        with ExitStack() as first_controller, ExitStack() as duplicate:
            first_controller.enter_context(serve([binary, "--reconcile", config], work))
            held = settled([original])
            recovered()

            # Duplicate activation starts a second poller for the same inventory.
            duplicate.enter_context(serve([binary, "--reconcile", config], work))
            fresh = trigger(public, "fresh")
            assert not fresh["replayed"]
            second = str(fresh["runId"])
            assert second != original
            assert settled([original, second]) == held

            first_controller.close()
            later = trigger(public, "after-stop")
            third = str(later["runId"])
            assert not later["replayed"] and third not in (original, second)
            assert settled([original, second, third]) == held
        assert settled([original, second, third]) == held

        assert posts() == [f"POST 202 {front_a} 127.0.0.1:{first}"] + [
            f"POST {code} {front_b} 127.0.0.1:{replacement}" for code in (202, 409, 202, 202, 202)
        ], posts()

        with serve([binary, config, str(first)], work, first), serve([binary, "--reconcile", config], work):
            lose_ingress(endpoints, wait_for, sql, posts, settled, [original, second, third], held)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    _, gateway, evaluator_binary, fixture, rendered, locations = sys.argv
    for key in list(os.environ):
        if key.startswith("PG"):
            del os.environ[key]
    bundle = Path(rendered)
    profile = {role: json.loads((bundle / f"{role}.json").read_text())
               for role in ("gateway", "evaluator", "worker")}
    profile["serviceFile"] = (bundle / "pg_service.conf").read_text()
    with TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        if not str(work).isascii() or any(c not in "/-._" and not c.isalnum() for c in str(work)):
            raise ValueError("choose a simple absolute temporary directory")
        pair = WriterPair(work, fixture)
        try:
            pair.start()
            with socket.socket() as worker:
                check(Path(gateway).resolve(), profile, work, Path(evaluator_binary).resolve(), worker, pair,
                      Path(locations).read_text())
        finally:
            pair.stop()
    print("Replayed a lost trigger after writer handoff, checked five evaluations and preserved one grant.")

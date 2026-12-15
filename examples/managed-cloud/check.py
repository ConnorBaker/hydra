"""Run the rendered headless registration path against a private PostgreSQL socket."""

from contextlib import contextmanager, ExitStack
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import runpy
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


def run(*args):
    return subprocess.check_output(args, timeout=20, text=True).strip()


@contextmanager
def serve(binary, config, work, *, reconcile=False, evaluator=False):
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    endpoint = f"127.0.0.1:{port}" if evaluator else str(port)
    args = [binary, "--reconcile", config] if reconcile else [binary, config, endpoint]
    log = work / f"{port}.log"
    with log.open("w") as output, subprocess.Popen(args, cwd=work, stderr=output) as process:
        try:
            for _ in range(100):
                if process.poll() is not None:
                    raise RuntimeError(log.read_text())
                if reconcile:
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
            yield port
            if process.poll() is not None:
                raise RuntimeError(f"{binary} exited early: {log.read_text()}")
        finally:
            process.terminate()
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()


def trigger(port, token, discard=False):
    client = HTTPConnection("127.0.0.1", port, timeout=8)
    try:
        client.request("POST", "/api/v1/jobsets/demo/hello/trigger",
                       json.dumps({"force": False, "triggerId": token}),
                       {"Content-Type": "application/json"})
        if not discard:
            response = client.getresponse()
            assert response.status in (200, 202), response.read()
            return json.load(response)
    finally:
        client.close()


def check(binary, profile, work, evaluator_binary, worker_socket, pair):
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
        f"print({json.dumps(report)!r})\n"
    )
    producer.chmod(0o700)
    evaluator["iets"] = gateway["tools"]["iets"] = remote["evaluator"]["iets"] = str(producer)
    evaluator["sqlite"] = shutil.which("sqlite3")
    evaluator["journal"] = str(work / "reports.sqlite")
    evaluator_config = work / "evaluator.json"
    evaluator_config.write_text(json.dumps(evaluator))
    worker_socket.bind(("127.0.0.1", 0))
    remote["realizationWorker"]["port"] = worker_socket.getsockname()[1]
    with serve(evaluator_binary, evaluator_config, work, evaluator=True) as port:
        remote["evaluator"]["port"] = port
        reconcile(binary, gateway, launches, work, pair)


class WriterPair:
    """The test owns both postmasters and every application client."""

    def __init__(self, work, fixture):
        self.fixture = runpy.run_path(fixture)
        self.spec = {"root": work, "pg": Path(shutil.which("pg_ctl")).parent}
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


def reconcile(binary, gateway, launches, work, pair):
    config = work / "gateway.json"
    config.write_text(json.dumps(gateway))

    def sql(statement):
        return run("psql", "-XAtw", "-h", work / "writer", "-U", "postgres", "-c", statement)

    # Ensure the very same profile opens in the listener-free controller.
    with serve(binary, config, work, reconcile=True):
        assert sql("SELECT count(*) FROM hydra_jobset_run_registry.runs") == "0"

    runs = "SELECT invocation FROM hydra_jobset_run_registry.runs"
    with serve(binary, config, work) as first:
        pair.pause_standby()
        trigger(first, "lost", discard=True)
        for _ in range(80):
            original = sql(runs)
            if original:
                break
            time.sleep(0.1)
        assert original.isdecimal(), original

    committed = pair.handoff()
    assert sql("SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r") == committed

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

    with serve(binary, config, work) as replacement:
        replay = trigger(replacement, "lost")
        assert replay["replayed"] and str(replay["runId"]) == original
        assert sql("SELECT count(*) FROM hydra_reserved_evaluation.slot_grants") == "0"
        assert not launches.exists()

        # No hint follows the commit. Ordinary controller startup rediscovers it.
        with ExitStack() as first_controller, ExitStack() as duplicate:
            first_controller.enter_context(serve(binary, config, work, reconcile=True))
            held = settled([original])

            # Duplicate activation starts a second poller for the same inventory.
            duplicate.enter_context(serve(binary, config, work, reconcile=True))
            fresh = trigger(replacement, "fresh")
            assert fresh["durable"] and not fresh["replayed"]
            second = str(fresh["runId"])
            assert second != original
            assert settled([original, second]) == held

            first_controller.close()
            later = trigger(replacement, "after-stop")
            third = str(later["runId"])
            assert later["durable"] and not later["replayed"] and third not in (original, second)
            assert settled([original, second, third]) == held
        assert settled([original, second, third]) == held


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    _, gateway, evaluator_binary, fixture, rendered = sys.argv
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
                check(Path(gateway).resolve(), profile, work, Path(evaluator_binary).resolve(), worker, pair)
        finally:
            pair.stop()
    print("Replayed a lost trigger after writer handoff, recovered three evaluations and preserved one grant.")
